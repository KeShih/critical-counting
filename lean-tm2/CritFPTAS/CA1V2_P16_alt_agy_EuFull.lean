import CritFPTAS.CA1V2_P16_alt_agy_EuMix
import CritFPTAS.CA1V2_P16_alt_agy_ShiftedN15

/-!
# CA-1 v2, P16 (`altAgy`). Enlarged `euFull` Units Incorporating Shifted `hiSq`

Builds on `EuMix` and `ShiftedN15` to construct the enlarged `Predict.Units` `euFull`, mixing
two shifted `hiSq` budgets into `euStatic` while preserving `Predict.Paid` at `D0.u7`'s EXACT
constants `(cU₀, CU₀)` (zero change to `D0.u7` or `D0.b26`, zero dependence on Revision 1):

1. **Shifted `(N15)` `SCStops.Sys` (`shSys`)** at slope
   `M_sh hd = max (D0.stopSlope hd) (⌈4 * Cg_sh hd / κ_sh hd⌉₊ + 1)` and rate
   `κ₁_sh hd = κ_sh hd / 8`, using `D8.first` (= `firstAux` starting at `Ng L₀.M (D4.firstLevel L₀) g`)
   and `obs i g = (rp.F.T i).S.filter (·.length ≤ g + pad)` on non-short rows `rp.short i = false`.
2. **Exponential-moment bounds via `EuMix.dsc_span_exp_moment` (`shUnit_exp_moment`)**:
   - `stopHiUnit` (`CB = 0`, `pad = 0`, `maxM = x.t`): covers all directional `.stop` / `.u4E`
     gaps `1 ≤ g ≤ x.t + 1`.
   - `termHiUnit` (`CB = 3`, `pad = L₀.block.Dc`, `maxM = x.t + 2 * |V| + 4`): covers all
     terminal `.phys`/`.aux`/`.mat` / `.u2hi` levels.
3. **Mixed `euFull` and `scoreEFull`**:
   - `euFull_nonneg` and `euFull_paid` (under the pure `d`-only hypothesis
     `hδ : D0.markLoss hd ≤ ShiftedN15.δcapSh hd`).
   - `scoreE_le_four_scoreEFull`: every `P16K.scoreE` bound transfers to `scoreEFull` up to `4`.
   - `stop_hiSq_le_scoreEFull` and `term_hiSq_le_scoreEFull`: pointwise domination of the
     `e^{κ₁_sh r} Lsc²` high-level sums for `r ≥ Ng M_sh (D4.firstLevel L₀) g`.
   - `aux_dlo_sq_sum_le_scoreE`: deterministic `SCStops.u3_low` domination of the low-depth
     `F_i < Ng L₀.M (D4.firstLevel L₀) (gOf 3 m)` indicator sum by `C * P16K.scoreE`.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.altAgy

open Finset MeasureTheory AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words Predict P16 ConcreteD
open CritFPTAS.CA1V2J.P16.altAgy.W2
open CritFPTAS.CA1V2J.P16.altAgy.ShiftedN15

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

/-! ## 1. Pure `(d, ε, h)`-only shifted constants -/

section ShiftedConsts

variable {d : ℕ} (hd : 2 ≤ d)

/-- Shifted slope `M_sh hd ≥ D0.stopSlope hd` satisfying `4 * Cg_sh hd ≤ M_sh hd * κ_sh hd`. -/
def M_sh : ℕ :=
  max (D0.stopSlope hd) (⌈4 * Cg_sh hd / κ_sh hd⌉₊ + 1)

lemma stopSlope_le_M_sh : D0.stopSlope hd ≤ M_sh hd := le_max_left _ _

lemma one_le_M_sh : 1 ≤ M_sh hd :=
  (show 1 ≤ 4 by decide).trans ((D0.stopSlope_ge hd).trans (stopSlope_le_M_sh hd))

lemma four_Cg_le_M_sh_κ (hδ : D0.markLoss hd ≤ δcapSh hd) :
    4 * Cg_sh hd ≤ (M_sh hd : ℝ) * κ_sh hd := by
  have hκ := κ_sh_pos hd hδ
  have hceil : 4 * Cg_sh hd / κ_sh hd ≤ (M_sh hd : ℝ) := by
    have h1 : ⌈4 * Cg_sh hd / κ_sh hd⌉₊ ≤ M_sh hd :=
      (Nat.le_succ _).trans (le_max_right _ _)
    exact (Nat.le_ceil _).trans (Nat.cast_le.mpr h1)
  exact (div_le_iff₀ hκ).mp hceil

/-- Shifted `hiSq` exponential rate `κ₁_sh hd = κ_sh hd / 8`. -/
def κ₁_sh : ℝ := κ_sh hd / 8

/-- Auxiliary inner rate `κ_sh_in hd = κ_sh hd / 32` (`2 * κ_sh_in < κ₁_sh < κ_sh / 4`). -/
def κ_sh_in : ℝ := κ_sh hd / 32

lemma κ₁_sh_pos (hδ : D0.markLoss hd ≤ δcapSh hd) : 0 < κ₁_sh hd :=
  div_pos (κ_sh_pos hd hδ) (by norm_num)

lemma κ_sh_in_pos (hδ : D0.markLoss hd ≤ δcapSh hd) : 0 < κ_sh_in hd :=
  div_pos (κ_sh_pos hd hδ) (by norm_num)

lemma two_κ_in_lt_κ₁ (hδ : D0.markLoss hd ≤ δcapSh hd) : 2 * κ_sh_in hd < κ₁_sh hd := by
  unfold κ_sh_in κ₁_sh; linarith [κ_sh_pos hd hδ]

lemma κ₁_lt_κ_div_four (hδ : D0.markLoss hd ≤ δcapSh hd) : κ₁_sh hd < κ_sh hd / 4 := by
  unfold κ₁_sh; linarith [κ_sh_pos hd hδ]

/-- Auxiliary `β_sh` so `D0.upperB hd ε * M_sh hd < β_sh hd ε`. -/
def β_sh (ε : ℝ) : ℝ := D0.upperB hd ε * (M_sh hd : ℝ) + 1

lemma upperB_nonneg (ε : ℝ) (_h : 0 < ε) : 0 ≤ D0.upperB hd ε := by
  have hl : 0 < Real.log d := Real.log_pos (by exact_mod_cast (by omega : 1 < d))
  unfold D0.upperB
  positivity

lemma β_sh_nonneg (ε : ℝ) (h : 0 < ε) : 0 ≤ β_sh hd ε := by
  unfold β_sh
  have := upperB_nonneg hd ε h
  positivity

lemma upperB_mul_M_sh_lt_β_sh (ε : ℝ) : D0.upperB hd ε * (M_sh hd : ℝ) < β_sh hd ε := by
  unfold β_sh; linarith

/-- Shifted base level `Nst_sh hd ε`, equal to `D4.firstLevel (plan hd Q ε h)`. -/
def Nst_sh (ε : ℝ) : ℕ :=
  D0.firstTest hd + (D0.sitePrice d (D0.small hd ε) + (D0.layout hd ε).Bbuf + 4)

lemma firstLevel_plan_eq {m : ℕ} (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) :
    D4.firstLevel (plan hd Q ε h) = Nst_sh hd ε := by
  unfold D4.firstLevel Nst_sh plan
  rw [dif_pos hd]

/-- Observation cardinality prefactor `Cobs_sh hd pad`. -/
def Cobs_sh (pad : ℕ) : ℝ := 2 * Real.exp (Cg_sh hd * pad)

lemma Cobs_sh_nonneg (pad : ℕ) : 0 ≤ Cobs_sh hd pad := by
  unfold Cobs_sh; positivity

/-- Shifted `(N15)` prefactor with padding `pad`. -/
def C15_sh (pad : ℕ) : ℝ := C_sh hd * Real.exp (Cg_sh hd * pad)

lemma C15_sh_nonneg (pad : ℕ) : 0 ≤ C15_sh hd pad :=
  mul_nonneg (C_sh_nonneg hd) (Real.exp_pos _).le

/-- Exponential-moment witness `(cU, CU)` produced by `dsc_span_exp_moment` for any `(CB, pad)`,
independent of `maxM`, `Q`, `p`, `x`, `w`. -/
theorem shMomSpec (ε : ℝ) (h : 0 < ε) (hδ : D0.markLoss hd ≤ δcapSh hd) (CB pad : ℕ) :
    ∃ cU CU : ℝ, 0 < cU ∧ 0 ≤ CU ∧ ∀ {Ω ι Λ Y Ex P K : Type}
      [Fintype Ω] [Fintype ι] [Fintype Λ] [Fintype Ex] [Nonempty Ex]
      [Fintype K] [DecidableEq K]
      (μ : Ω → ℝ) (X : SCStops.Sys Ω ι Λ Y Ex P K) (Z : ℝ),
      SCStops.IsProb μ → 0 ≤ Z → X.OffCount (D0.padding hd ε) → X.TUnit →
      X.ObsCard (Cobs_sh hd pad) (Cg_sh hd) →
      (∀ k, X.FCount (univ.filter fun i => X.win i = k) (D0.upperB hd ε) (D0.count5 hd ε).choose Z) →
      (∀ k, X.N15Iface (M_sh hd) (Nst_sh hd ε) (univ.filter fun i => X.win i = k) X.obs μ
        (C15_sh hd pad) (Cg_sh hd) (κ_sh hd) Z) →
      ∑ σ, μ σ * Real.exp (cU * ∑ i, Real.exp (-(D0.small hd ε * (X.spanK (X.win i) : ℝ))) *
          X.dsc CB (M_sh hd) (Nst_sh hd ε) (β_sh hd ε) (κ_sh_in hd) (κ₁_sh hd) i σ ^ 2) ≤
        Real.exp (CU * Z) :=
  dsc_span_exp_moment d CB (M_sh hd) (Nst_sh hd ε) (D0.padding hd ε)
    (β_sh hd ε) (κ_sh_in hd) (κ₁_sh hd) (Cobs_sh hd pad) (Cg_sh hd)
    (D0.upperB hd ε) (D0.count5 hd ε).choose (C15_sh hd pad) (κ_sh hd) (D0.small hd ε)
    (one_le_M_sh hd) (β_sh_nonneg hd ε h) (κ_sh_in_pos hd hδ)
    (two_κ_in_lt_κ₁ hd hδ) (κ₁_lt_κ_div_four hd hδ) (Cg_sh_nonneg hd)
    (four_Cg_le_M_sh_κ hd hδ) (Cobs_sh_nonneg hd pad) (upperB_mul_M_sh_lt_β_sh hd ε)
    (D0.count5 hd ε).choose_spec.1 (C15_sh_nonneg hd pad) (D0.small_pos hd h)

def cSh (ε : ℝ) (h : 0 < ε) (hδ : D0.markLoss hd ≤ δcapSh hd) (CB pad : ℕ) : ℝ :=
  (shMomSpec hd ε h hδ CB pad).choose

def CSh (ε : ℝ) (h : 0 < ε) (hδ : D0.markLoss hd ≤ δcapSh hd) (CB pad : ℕ) : ℝ :=
  (shMomSpec hd ε h hδ CB pad).choose_spec.choose

lemma cSh_pos (ε : ℝ) (h : 0 < ε) (hδ : D0.markLoss hd ≤ δcapSh hd) (CB pad : ℕ) :
    0 < cSh hd ε h hδ CB pad :=
  (shMomSpec hd ε h hδ CB pad).choose_spec.choose_spec.1

lemma CSh_nonneg (ε : ℝ) (h : 0 < ε) (hδ : D0.markLoss hd ≤ δcapSh hd) (CB pad : ℕ) :
    0 ≤ CSh hd ε h hδ CB pad :=
  (shMomSpec hd ε h hδ CB pad).choose_spec.choose_spec.2.1

end ShiftedConsts

/-! ## 2. Concrete shifted `SCStops.Sys` on `D6.auxiliary` and exponential moments -/

section ShiftedSys

variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d)

local notation "L₀" => (plan hd Q ε h)
local notation "K₀" => (D6.Grid L₀ p x)
local notation "X₀" => (D6.hidden x L₀ p)

open Classical in
/-- Concrete shifted `SCStops.Sys` on `D6.auxiliary x w L₀ s`, parameterized by `(pad, maxM)`.
Uses `Λ := auxSrc.ι × Fin (maxM + 1)` with `m := Prod.snd.val` so every `k ≤ maxM` belongs to
`sizes` whenever `auxSrc.ι` is nonempty, uses `firstAux` starting at `Ng L₀.M (D4.firstLevel L₀) g`
(matching `D8.first` verbatim), and clears `obs := ∅` on short window rows `rp.short i = true`. -/
def shSys (pad maxM : ℕ) (w : Word d x.t) (s : D6.Status x) :
    SCStops.Sys (Finset x.V × Finset x.V) (auxSrc hd Q ε h x w s).ι
      ((auxSrc hd Q ε h x w s).ι × Fin (maxM + 1))
      ((auxSrc hd Q ε h x w s).ι × SCLevels.Wd d)
      Unit (Fin (x.t + 1)) (AuxKey x.t) :=
  let rp := D6.auxiliary x w L₀ s
  let base := auxRawSys hd Q ε h x w s
  { R := base.R
    H := base.H
    F := base.F
    ell := fun i g σ =>
      firstAux hd x w L₀ s (SCStops.Ng (L₀).M (D4.firstLevel L₀) g) (g + pad) i.1 (bv σ.2)
    obs := fun i g =>
      if rp.short i.1 then ∅
      else (((rp.F.T i.1).S).filter (fun y => y.length ≤ g + pad)).image (fun y => (i, y))
    t := base.t
    slot := Prod.fst
    m := fun a => a.2.val
    A := fun _ _ _ => 0
    Φ := fun _ _ _ => 0
    gaps := fun _ => ∅
    U := fun _ _ _ _ _ => 0
    Ψ := fun _ _ _ _ _ => 0
    J := fun _ _ => ∅
    tr := base.tr
    ellR := base.ellR
    mW := base.mW
    short := base.short
    scal := base.scal
    bstar := fun _ => 0
    extra := fun _ => 0
    piv := base.piv
    win := base.win
    spanK := base.spanK }

private lemma shSrc_pos_le (ht : 1 ≤ x.t) (w : Word d x.t) (hw : (x.P.bareRun w).isSome)
    (s : D6.Status x) (i : (auxSrc hd Q ε h x w s).ι) :
    (auxSrc hd Q ε h x w s).rows.pos i ≤ x.t :=
  ((P15.certified_rows hd x ht w hw L₀ s (D0.cap hd ε)).1 i.1 i.2).pos_le

open Classical in
private lemma shSrc_mult (w : Word d x.t) (s : D6.Status x)
    (k : AuxKey x.t) (j : ℕ) :
    ((univ.filter fun i : (auxSrc hd Q ε h x w s).ι =>
      (auxSrc hd Q ε h x w s).win i = k).filter
        fun i => (auxSrc hd Q ε h x w s).rows.pos i = j).card ≤ D0.copies d := by
  let rp := D6.auxiliary x w L₀ s
  let S := (univ.filter fun i : (auxSrc hd Q ε h x w s).ι =>
    (auxSrc hd Q ε h x w s).win i = k).filter
      fun i => (auxSrc hd Q ε h x w s).rows.pos i = j
  let T := ((rowsL rp).filter (fun i => i.len = k.1.1.val ∧ i.off = k.1.2.val)).filter
    fun i => rp.F.pos i = j
  have hsub : S.card ≤ T.card := by
    refine card_le_card_of_injOn (fun i => i.1) (fun i hi => ?_)
      (fun a _ b _ he => Subtype.ext he)
    obtain ⟨hw', hp'⟩ := mem_filter.mp hi
    have hwin : (auxSrc hd Q ε h x w s).win i = k := (mem_filter.mp hw').2
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨i.2,
      congrArg (fun z : AuxKey x.t => z.1.1.val) hwin,
      congrArg (fun z : AuxKey x.t => z.1.2.val) hwin⟩, hp'⟩
  have hm := P15.multiplicity x w s L₀ k.1.1.val k.1.2.val j
  have hsum : (T.card : ℝ) = ∑ i ∈ (rowsL rp).filter (fun i => i.len = k.1.1.val ∧ i.off = k.1.2.val),
      Probe3LEVELS.ind (rp.F.pos i = j) := by
    rw [show T = ((rowsL rp).filter (fun i => i.len = k.1.1.val ∧ i.off = k.1.2.val)).filter
        (fun i => rp.F.pos i = j) from rfl, card_eq_sum_ones, Nat.cast_sum, sum_filter]
    refine sum_congr rfl fun i _ => ?_
    by_cases hpos : rp.F.pos i = j <;> simp [Probe3LEVELS.ind, hpos]
  have hreal : (S.card : ℝ) ≤ (D0.copies d : ℝ) :=
    (Nat.cast_le.mpr hsub).trans (hsum ▸ hm)
  exact_mod_cast hreal

open Classical in
private lemma shSys_offCount (pad maxM : ℕ) (w : Word d x.t) (s : D6.Status x) :
    (shSys hd Q ε h x pad maxM w s).OffCount (D0.padding hd ε) := by
  intro n
  let f : AuxKey x.t → ℕ := fun k => k.1.2.val
  let S : Finset (AuxKey x.t) := univ.filter fun k => k.1.1.val = n
  have hsub : S.image f ⊆ range (n + 1) := by
    intro y hy
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hy
    have h1 : k.1.1.val = n := (mem_filter.mp hk).2
    have h2 : k.1.2.val < k.1.1.val + 1 := k.2
    exact mem_range.mpr (by dsimp only [f]; omega)
  have hinj : Set.InjOn f (S : Set (AuxKey x.t)) := by
    intro a ha b hb he
    have ha1 : a.1.1.val = n := (mem_filter.mp ha).2
    have hb1 : b.1.1.val = n := (mem_filter.mp hb).2
    exact Subtype.ext (Prod.ext (Fin.ext (ha1.trans hb1.symm)) (Fin.ext he))
  have h1 : S.card = (S.image f).card := (card_image_of_injOn hinj).symm
  have h2 : (S.image f).card ≤ n + 1 := (card_le_card hsub).trans (by rw [card_range])
  have h3 : n + 1 ≤ n + D0.padding hd ε := by unfold D0.padding; omega
  exact (h1.trans_le h2).trans h3

private lemma shSys_obsCard (pad maxM : ℕ) (w : Word d x.t) (s : D6.Status x) :
    (shSys hd Q ε h x pad maxM w s).ObsCard (Cobs_sh hd pad) (Cg_sh hd) := by
  classical
  intro i g
  set rp := D6.auxiliary x w L₀ s
  dsimp only [shSys]
  split_ifs with hsh
  · rw [card_empty, Nat.cast_zero]
    exact mul_nonneg (Cobs_sh_nonneg hd pad) (Real.exp_pos _).le
  · have himg : ((((rp.F.T i.1).S).filter (fun y => y.length ≤ g + pad)).image (fun y => (i, y))).card ≤
        (wordsLe d (g + pad)).card := by
      refine card_image_le.trans (card_le_card fun y hy => ?_)
      exact (mem_wordsLe_iff d (g + pad) y).mpr (mem_filter.mp hy).2
    have hcard : ((wordsLe d (g + pad)).card : ℝ) ≤ 2 * ((d : ℝ) + 1) ^ (g + pad) := by
      exact_mod_cast card_wordsLe_le (by omega : 1 ≤ d) (g + pad)
    have hpow : ((d : ℝ) + 1) ^ (g + pad) = Real.exp (Real.log ((d : ℝ) + 1) * ((g + pad : ℕ) : ℝ)) :=
      P19S.pow_exp ((d : ℝ) + 1) (by positivity) (g + pad)
    have hlog_le : Real.log ((d : ℝ) + 1) ≤ Cg_sh hd := by
      have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
      have h1 : 0 ≤ Real.log d := Real.log_nonneg hd1
      have h1' : 0 ≤ Real.log ((d : ℝ) + 1) := Real.log_nonneg (by linarith)
      have h2 : 0 ≤ Real.log ((d : ℝ) + 2) := Real.log_nonneg (by linarith)
      unfold Cg_sh; linarith
    have hexp_le : Real.exp (Real.log ((d : ℝ) + 1) * ((g + pad : ℕ) : ℝ)) ≤
        Real.exp (Cg_sh hd * pad) * Real.exp (Cg_sh hd * g) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      push_cast
      nlinarith [Nat.cast_nonneg (α := ℝ) g, Nat.cast_nonneg (α := ℝ) pad]
    calc (((((rp.F.T i.1).S).filter (fun y => y.length ≤ g + pad)).image (fun y => (i, y))).card : ℝ)
        ≤ ((wordsLe d (g + pad)).card : ℝ) := Nat.cast_le.mpr himg
      _ ≤ 2 * ((d : ℝ) + 1) ^ (g + pad) := hcard
      _ = 2 * Real.exp (Real.log ((d : ℝ) + 1) * ((g + pad : ℕ) : ℝ)) := by rw [hpow]
      _ ≤ 2 * (Real.exp (Cg_sh hd * pad) * Real.exp (Cg_sh hd * g)) := by gcongr
      _ = Cobs_sh hd pad * Real.exp (Cg_sh hd * g) := by unfold Cobs_sh; ring

private lemma shSys_Ay_eq (pad maxM : ℕ) (w : Word d x.t) (s : D6.Status x)
    (i : (auxSrc hd Q ε h x w s).ι) (g r : ℕ) (y : SCLevels.Wd d)
    (q : Finset x.V × Finset x.V) :
    let rp := D6.auxiliary x w L₀ s
    (shSys hd Q ε h x pad maxM w s).Ay i g (i, y) r q =
      SCLevels.rowA x.P.GS (bbOf x.P w) (L₀).Cm { rp.F with y := fun _ => y } r
        (firstAux hd x w L₀ s (SCStops.Ng (L₀).M (D4.firstLevel L₀) g) (g + pad)) i.1 (bv q.2) := by
  dsimp only
  unfold SCStops.Sys.Ay SCStops.Sys.dt SCLevels.rowA Probe3LEVELS.Aval Probe3LEVELS.Dlev
    SCLevels.rowS
  congr 1
  exact (SCLevels.chg3_sum x.P.GS d _ _ _ _ r (bv q.2)).symm

private lemma shSys_Ey_eq (pad maxM : ℕ) (w : Word d x.t) (s : D6.Status x)
    (i : (auxSrc hd Q ε h x w s).ι) (r : ℕ) (y : SCLevels.Wd d)
    (q : Finset x.V × Finset x.V) :
    let rp := D6.auxiliary x w L₀ s
    (shSys hd Q ε h x pad maxM w s).Ey i (i, y) r q =
      SCLevels.rowE x.P.GS (bbOf x.P w) x.t (L₀).Cm (L₀).Cp { rp.F with y := fun _ => y } r
        i.1 (bv q.2) := by
  dsimp only
  unfold SCStops.Sys.Ey SCStops.Sys.dt SCLevels.rowE Probe3LEVELS.Eval Probe3LEVELS.Dlev
    SCLevels.rowS
  congr 1
  exact (SCLevels.chg3_sum x.P.GS d _ _ _ _ r (bv q.2)).symm

/-- Concrete shifted `dsc²` unit on `D6.auxiliary` for `(CB, pad, maxM)`. -/
def shUnit (CB pad maxM : ℕ) : Predict.Units hd Q ε h p x := fun w _ q =>
  let s := D6.statusOf x X₀ q.1.1
  let X := shSys hd Q ε h x pad maxM w s
  ∑ i : (auxSrc hd Q ε h x w s).ι,
    Real.exp (-(D0.small hd ε * (X.spanK (X.win i) : ℝ))) *
      X.dsc CB (M_sh hd) (Nst_sh hd ε) (β_sh hd ε) (κ_sh_in hd) (κ₁_sh hd) i (q.2.1, q.2.2) ^ 2

theorem shUnit_nonneg (CB pad maxM : ℕ) :
    Predict.Nonneg hd Q ε h p x (shUnit hd Q ε h p x CB pad maxM) := fun _ _ _ =>
  sum_nonneg fun _ _ => mul_nonneg (Real.exp_pos _).le (sq_nonneg _)

private lemma shSys_fcount (ht : 1 ≤ x.t) (pad maxM : ℕ)
    (w : Word d x.t) (hw : (x.P.bareRun w).isSome) (s : D6.Status x) (k : AuxKey x.t) :
    (shSys hd Q ε h x pad maxM w s).FCount
      (univ.filter fun i => (shSys hd Q ε h x pad maxM w s).win i = k)
      (D0.upperB hd ε) (D0.count5 hd ε).choose (Probe2A5.zWord x.P (D0.path hd ε) w) := by
  classical
  have hf := (D0.count5 hd ε).choose_spec.2 x.P w hw (L₀).Cm (D0.stops hd ε h).M (D0.stops hd ε h).Nst
    (auxSrc hd Q ε h x w s) (univ.filter fun i => (auxSrc hd Q ε h x w s).win i = k)
    (D0.path hd ε) (D0.upperB hd ε) (D0.path_N5 hd ε) le_rfl
    (fun i _ => shSrc_pos_le hd Q ε h x ht w hw s i)
    (fun j => shSrc_mult hd Q ε h x w s k j)
  intro r
  refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) (hf r)
  intro i hi
  obtain ⟨hi,hF⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2⟩, hF⟩

private lemma shSys_n15 (hδ : D0.markLoss hd ≤ δcapSh hd) (ht : 1 ≤ x.t)
    (pad maxM : ℕ) (hpad : pad ≤ (plan hd Q ε h).block.Dc)
    (w : Word d x.t) (hw : (x.P.bareRun w).isSome)
    (τ : SCB26.PhiEnv K₀ (X₀).toV2) (k : AuxKey x.t) :
    let s := D6.readStatus x L₀ p τ
    let X := shSys hd Q ε h x pad maxM w s
    X.N15Iface (M_sh hd) (Nst_sh hd ε) (univ.filter fun i => X.win i = k)
      X.obs (SCB26.jointLaw2 K₀ (D7.PS x) (X₀).toV2 τ)
      (C15_sh hd pad) (Cg_sh hd) (κ_sh hd) (Probe2A5.zWord x.P (D0.path hd ε) w) := by
  classical
  dsimp only
  intro g r _ hr ν hν
  let s := D6.readStatus x L₀ p τ
  let rp := D6.auxiliary x w L₀ s
  let X := shSys hd Q ε h x pad maxM w s
  let n := k.1.1.val
  let o := k.1.2.val
  have hstart_le : 4 * (1 + (g + pad)) + D0.firstTest hd ≤
      SCStops.Ng (L₀).M (D4.firstLevel L₀) g :=
    four_mul_reach_le_Ng hd Q ε h hpad
  have hNg_le : SCStops.Ng (L₀).M (D4.firstLevel L₀) g ≤ r := by
    have h1 : SCStops.Ng (L₀).M (D4.firstLevel L₀) g ≤ SCStops.Ng (M_sh hd) (Nst_sh hd ε) g := by
      rw [firstLevel_plan_eq hd Q ε h]
      unfold SCStops.Ng
      exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (stopSlope_le_M_sh hd)) _
    exact h1.trans hr
  have hsh := shifted_n15_jointLaw2 hd Q ε h p x hδ ht w hw τ n o (g + pad)
    (SCStops.Ng (L₀).M (D4.firstLevel L₀) g) r hstart_le hNg_le
    (fun i => ((rp.F.T i).S).filter (fun y => y.length ≤ g + pad))
    (fun i _ y hy => mem_filter.mp hy) ν hν
  dsimp only at hsh
  have hinner_eq : ∀ q : Finset x.V × Finset x.V,
      ∑ i ∈ univ.filter (fun i : (auxSrc hd Q ε h x w s).ι => X.win i = k),
        ∑ y' ∈ X.obs i g, (X.Ay i g y' r q ^ 2 + |X.Ey i y' r q|) =
      ∑ i ∈ SCLevelsN1518.winLongRows rp n o, ∑ y ∈ ((rp.F.T i).S).filter (fun y => y.length ≤ g + pad),
        (SCLevels.rowA x.P.GS (bbOf x.P w) (L₀).Cm { rp.F with y := fun _ => y } r
            (firstAux hd x w L₀ s (SCStops.Ng (L₀).M (D4.firstLevel L₀) g) (g + pad)) i (bv q.2) ^ 2 +
          |SCLevels.rowE x.P.GS (bbOf x.P w) x.t (L₀).Cm (L₀).Cp { rp.F with y := fun _ => y } r i (bv q.2)|) := by
    intro q
    have hdrop : ∑ i ∈ univ.filter (fun i : (auxSrc hd Q ε h x w s).ι => X.win i = k),
          ∑ y' ∈ X.obs i g, (X.Ay i g y' r q ^ 2 + |X.Ey i y' r q|) =
        ∑ i ∈ (univ.filter (fun i : (auxSrc hd Q ε h x w s).ι => X.win i = k)).filter
            (fun i => rp.short i.1 = false),
          ∑ y' ∈ X.obs i g, (X.Ay i g y' r q ^ 2 + |X.Ey i y' r q|) := by
      rw [← sum_filter_add_sum_filter_not _ (fun i : (auxSrc hd Q ε h x w s).ι => rp.short i.1 = false)]
      have hz : ∑ i ∈ (univ.filter (fun i : (auxSrc hd Q ε h x w s).ι => X.win i = k)).filter
            (fun i => ¬ rp.short i.1 = false),
          ∑ y' ∈ X.obs i g, (X.Ay i g y' r q ^ 2 + |X.Ey i y' r q|) = 0 := by
        refine sum_eq_zero fun i hi => ?_
        have hsh_t : rp.short i.1 = true := Bool.eq_true_of_not_eq_false (mem_filter.mp hi).2
        have hobs0 : X.obs i g = ∅ := by change (if rp.short i.1 then ∅ else _) = ∅; rw [if_pos hsh_t]
        rw [hobs0, sum_empty]
      rw [hz, add_zero]
    rw [hdrop]
    refine sum_bij (fun i _ => i.1) (fun i hi => ?_) (fun _ _ _ _ he => Subtype.ext he)
      (fun i hi => ?_) (fun i hi => ?_)
    · obtain ⟨hw', hsh_f⟩ := mem_filter.mp hi
      have hwin := (mem_filter.mp hw').2
      exact mem_filter.mpr ⟨i.2,
        congrArg (fun z : AuxKey x.t => z.1.1.val) hwin,
        congrArg (fun z : AuxKey x.t => z.1.2.val) hwin, hsh_f⟩
    · obtain ⟨hiL, hlen, hoff, hsh_f⟩ := mem_filter.mp hi
      refine ⟨⟨i, hiL⟩, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩, hsh_f⟩, rfl⟩
      exact Subtype.ext (Prod.ext (Fin.ext hlen) (Fin.ext hoff))
    · have hsh_f : rp.short i.1 = false := (mem_filter.mp hi).2
      have hobs : X.obs i g = (((rp.F.T i.1).S).filter (fun y => y.length ≤ g + pad)).image
          (fun y => (i, y)) := by change (if rp.short i.1 then ∅ else _) = _; rw [if_neg (by simp [hsh_f])]
      rw [hobs, Finset.sum_image (fun _ _ _ _ he => (Prod.mk.inj he).2)]
      refine sum_congr rfl fun y _ => ?_
      rw [shSys_Ay_eq hd Q ε h x pad maxM w s i g r y q,
        shSys_Ey_eq hd Q ε h x pad maxM w s i r y q]
  refine le_trans (le_of_eq (sum_congr rfl (fun q _ => congrArg (ν q * ·) (hinner_eq q)))) ?_
  refine hsh.trans (le_of_eq ?_)
  have hexp : C_sh hd * Real.exp (Cg_sh hd * ((g + pad : ℕ) : ℝ)) =
      C15_sh hd pad * Real.exp (Cg_sh hd * (g : ℝ)) := by
    unfold C15_sh
    rw [Nat.cast_add, mul_add, Real.exp_add]; ring
  rw [hexp]

/-- **Exponential-moment bound for `shUnit CB pad maxM`** at `(cSh, CSh)` via
`EuMix.dsc_span_exp_moment` + `ShiftedN15.shifted_n15_jointLaw2`. -/
theorem shUnit_exp_moment (hδ : D0.markLoss hd ≤ δcapSh hd)
    (ht : 1 ≤ x.t) (CB pad maxM : ℕ) (hpad : pad ≤ (plan hd Q ε h).block.Dc)
    (w : Word d x.t) (hw : (x.P.bareRun w).isSome)
    (τ : SCB26.PhiEnv K₀ (X₀).toV2) (a : D7.Cover L₀ p x) :
    ∑ q, SCB26.jointLaw2 K₀ (D7.PS x) (X₀).toV2 τ q *
        Real.exp (cSh hd ε h hδ CB pad *
          Predict.pay hd Q ε h p x (shUnit hd Q ε h p x CB pad maxM) w q τ a) ≤
      Real.exp (CSh hd ε h hδ CB pad *
        (Probe2A5.zWord x.P (D0.path hd ε) w + Probe2A5.biasBare x.P w)) := by
  let s := D6.readStatus x L₀ p τ
  let X := shSys hd Q ε h x pad maxM w s
  let μ := SCB26.jointLaw2 K₀ (D7.PS x) (X₀).toV2 τ
  let Z := Probe2A5.zWord x.P (D0.path hd ε) w
  let Yb := Probe2A5.biasBare x.P w
  have hμ : SCStops.IsProb μ := (SCB26.N.jointLaw2_facts hd x.V K₀ (D7.PS x) (X₀).toV2 τ).1
  have hZ : 0 ≤ Z := Score.z_nonneg hd ε x w
  have hYb : 0 ≤ Yb := Probe2A5.biasBare_nonneg x.P w
  have hT : X.TUnit := fun y r σ => SCLevels.fcCut_mem x.P.GS hd _ _ _
  have hmain := (shMomSpec hd ε h hδ CB pad).choose_spec.choose_spec.2.2 μ X Z hμ hZ
    (shSys_offCount hd Q ε h x pad maxM w s) hT (shSys_obsCard hd Q ε h x pad maxM w s)
    (shSys_fcount hd Q ε h x ht pad maxM w hw s)
    (shSys_n15 hd Q ε h p x hδ ht pad maxM hpad w hw τ)
  have hZle : Real.exp (CSh hd ε h hδ CB pad * Z) ≤ Real.exp (CSh hd ε h hδ CB pad * (Z + Yb)) :=
    Real.exp_le_exp.mpr (by nlinarith only [CSh_nonneg hd ε h hδ CB pad, hYb])
  exact hmain.trans hZle

/-! ## 3. Enlarged `euFull` (`Predict.Paid` at exact `D0.u7` constants) and pointwise `hiSq` bounds -/

/-- Directional `.stop` / `.u4E` shifted `hiSq` unit (`CB = 0`, `pad = 0`, `maxM = x.t`). -/
def stopHiUnit : Predict.Units hd Q ε h p x :=
  shUnit hd Q ε h p x 0 0 x.t

/-- Terminal `.phys`/`.aux`/`.mat` / `.u2hi` shifted `hiSq` unit (`CB = 3`, `pad = Dc`). -/
def termHiUnit : Predict.Units hd Q ε h p x :=
  shUnit hd Q ε h p x 3 (D0.layout hd ε).Dc (x.t + 2 * Fintype.card x.V + 4)

/-- Intermediate mix: `euStatic` + `stopHiUnit`. -/
def euMid (hδ : D0.markLoss hd ≤ δcapSh hd) : Predict.Units hd Q ε h p x :=
  mixUnits hd ε h Q p x (cSh hd ε h hδ 0 0) (CSh hd ε h hδ 0 0)
    (euStatic hd Q ε h p x) (stopHiUnit hd Q ε h p x)

/-- **Full enlarged unit `euFull`**: mixes `euStatic`, `stopHiUnit`, and `termHiUnit`,
preserving `Predict.Paid` at `D0.u7`'s exact `(cU₀, CU₀)`. -/
def euFull (hδ : D0.markLoss hd ≤ δcapSh hd) : Predict.Units hd Q ε h p x :=
  mixUnits hd ε h Q p x
    (cSh hd ε h hδ 3 (D0.layout hd ε).Dc) (CSh hd ε h hδ 3 (D0.layout hd ε).Dc)
    (euMid hd Q ε h p x hδ) (termHiUnit hd Q ε h p x)

/-- Enlarged B26 score `scoreEFull = scoreEOf euFull`. -/
def scoreEFull (hδ : D0.markLoss hd ≤ δcapSh hd) :
    Word d x.t → D6.Sample L₀ p x → D7.Cover L₀ p x → ℝ :=
  scoreEOf hd Q ε h p x (euFull hd Q ε h p x hδ)

theorem euMid_nonneg (hδ : D0.markLoss hd ≤ δcapSh hd) :
    Predict.Nonneg hd Q ε h p x (euMid hd Q ε h p x hδ) :=
  mixUnits_nonneg hd ε h Q p x (cSh_pos hd ε h hδ 0 0) (CSh_nonneg hd ε h hδ 0 0)
    (euStatic_nonneg hd Q ε h p x) (shUnit_nonneg hd Q ε h p x 0 0 x.t)

theorem euFull_nonneg (hδ : D0.markLoss hd ≤ δcapSh hd) :
    Predict.Nonneg hd Q ε h p x (euFull hd Q ε h p x hδ) :=
  mixUnits_nonneg hd ε h Q p x
    (cSh_pos hd ε h hδ 3 (D0.layout hd ε).Dc) (CSh_nonneg hd ε h hδ 3 (D0.layout hd ε).Dc)
    (euMid_nonneg hd Q ε h p x hδ)
    (shUnit_nonneg hd Q ε h p x 3 (D0.layout hd ε).Dc (x.t + 2 * Fintype.card x.V + 4))

theorem euMid_paid (hδ : D0.markLoss hd ≤ δcapSh hd) (ht : 1 ≤ x.t) :
    Predict.Paid hd Q ε h p x (euMid hd Q ε h p x hδ) :=
  mixUnits_paid hd ε h Q p x (cSh_pos hd ε h hδ 0 0) (CSh_nonneg hd ε h hδ 0 0)
    (euStatic_paid hd Q ε h p x ht)
    (fun w hw τ a => shUnit_exp_moment hd Q ε h p x hδ ht 0 0 x.t (Nat.zero_le _) w hw τ a)

/-- **`euFull` satisfies `Predict.Paid` at `D0.u7`'s exact constants `(cU₀, CU₀)`**. -/
theorem euFull_paid (hδ : D0.markLoss hd ≤ δcapSh hd) (ht : 1 ≤ x.t) :
    Predict.Paid hd Q ε h p x (euFull hd Q ε h p x hδ) :=
  mixUnits_paid hd ε h Q p x
    (cSh_pos hd ε h hδ 3 (D0.layout hd ε).Dc) (CSh_nonneg hd ε h hδ 3 (D0.layout hd ε).Dc)
    (euMid_paid hd Q ε h p x hδ ht)
    (fun w hw τ a => shUnit_exp_moment hd Q ε h p x hδ ht 3 (D0.layout hd ε).Dc
      (x.t + 2 * Fintype.card x.V + 4) le_rfl w hw τ a)

/-- `P16K.scoreE` is dominated pointwise by `4 * scoreEFull`. -/
theorem scoreE_le_four_scoreEFull (hδ : D0.markLoss hd ≤ δcapSh hd)
    (w : Word d x.t) (η : D6.Sample L₀ p x) (a : D7.Cover L₀ p x) :
    P16K.scoreE hd Q ε h p x w η a ≤ 4 * scoreEFull hd Q ε h p x hδ w η a := by
  have h1 : P16K.scoreE hd Q ε h p x w η a ≤
      2 * scoreEOf hd Q ε h p x (euMid hd Q ε h p x hδ) w η a :=
    scoreEOf_mix_ge_left hd ε h Q p x (cSh_pos hd ε h hδ 0 0) (CSh_nonneg hd ε h hδ 0 0)
      (shUnit_nonneg hd Q ε h p x 0 0 x.t) w η a
  have h2 : scoreEOf hd Q ε h p x (euMid hd Q ε h p x hδ) w η a ≤
      2 * scoreEFull hd Q ε h p x hδ w η a :=
    scoreEOf_mix_ge_left hd ε h Q p x
      (cSh_pos hd ε h hδ 3 (D0.layout hd ε).Dc) (CSh_nonneg hd ε h hδ 3 (D0.layout hd ε).Dc)
      (shUnit_nonneg hd Q ε h p x 3 (D0.layout hd ε).Dc (x.t + 2 * Fintype.card x.V + 4)) w η a
  linarith

/-- Pure `(d, ε, h)`-only constant paying `stopHiUnit` from `scoreEFull`. -/
def C_stopHi (hδ : D0.markLoss hd ≤ δcapSh hd) : ℝ :=
  2 * (mixCoeff hd ε h (cSh hd ε h hδ 0 0) (CSh hd ε h hδ 0 0))⁻¹

/-- Pure `(d, ε, h)`-only constant paying `termHiUnit` from `scoreEFull`. -/
def C_termHi (hδ : D0.markLoss hd ≤ δcapSh hd) : ℝ :=
  (mixCoeff hd ε h (cSh hd ε h hδ 3 (D0.layout hd ε).Dc) (CSh hd ε h hδ 3 (D0.layout hd ε).Dc))⁻¹

lemma C_stopHi_pos (hδ : D0.markLoss hd ≤ δcapSh hd) : 0 < C_stopHi hd ε h hδ := by
  unfold C_stopHi
  have := mixCoeff_pos hd ε h (cSh_pos hd ε h hδ 0 0) (CSh_nonneg hd ε h hδ 0 0)
  positivity

lemma C_termHi_pos (hδ : D0.markLoss hd ≤ δcapSh hd) : 0 < C_termHi hd ε h hδ := by
  unfold C_termHi
  have := mixCoeff_pos hd ε h (cSh_pos hd ε h hδ 3 (D0.layout hd ε).Dc)
    (CSh_nonneg hd ε h hδ 3 (D0.layout hd ε).Dc)
  positivity

/-- Pointwise domination of the full directional `.stop` shifted `hiSq` sum by `C_stopHi * scoreEFull`. -/
theorem stop_hiSq_sum_le_scoreEFull (hδ : D0.markLoss hd ≤ δcapSh hd)
    (w : Word d x.t) (η : D6.Sample L₀ p x) (a : D7.Cover L₀ p x) :
    let s := (D6.observed x L₀ p η).status
    let X := shSys hd Q ε h x 0 x.t w s
    ∑ i : (auxSrc hd Q ε h x w s).ι,
      Real.exp (-(D0.small hd ε * (i.1.len : ℝ))) *
        X.hiSq 0 (M_sh hd) (Nst_sh hd ε) (κ₁_sh hd) i (η.1, η.2.1) ≤
      C_stopHi hd ε h hδ * scoreEFull hd Q ε h p x hδ w η a := by
  dsimp only
  set s := (D6.observed x L₀ p η).status
  set X := shSys hd Q ε h x 0 x.t w s
  have hle_unit : ∑ i : (auxSrc hd Q ε h x w s).ι,
        Real.exp (-(D0.small hd ε * (i.1.len : ℝ))) *
          X.hiSq 0 (M_sh hd) (Nst_sh hd ε) (κ₁_sh hd) i (η.1, η.2.1) ≤
      stopHiUnit hd Q ε h p x w a (Score.view hd Q ε h p x η) := by
    refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    exact hiSq_le_dsc_sq X 0 (M_sh hd) (Nst_sh hd ε) (two_κ_in_lt_κ₁ hd hδ) i (η.1, η.2.1)
  have hmid : stopHiUnit hd Q ε h p x w a (Score.view hd Q ε h p x η) ≤
      (mixCoeff hd ε h (cSh hd ε h hδ 0 0) (CSh hd ε h hδ 0 0))⁻¹ *
        euMid hd Q ε h p x hδ w a (Score.view hd Q ε h p x η) :=
    mixUnits_ge_right hd ε h Q p x (cSh_pos hd ε h hδ 0 0) (CSh_nonneg hd ε h hδ 0 0)
      (f₂ := stopHiUnit hd Q ε h p x) (euStatic_nonneg hd Q ε h p x) w a _
  have hfull : euMid hd Q ε h p x hδ w a (Score.view hd Q ε h p x η) ≤
      2 * euFull hd Q ε h p x hδ w a (Score.view hd Q ε h p x η) :=
    mixUnits_ge_left hd ε h Q p x
      (cSh_pos hd ε h hδ 3 (D0.layout hd ε).Dc) (CSh_nonneg hd ε h hδ 3 (D0.layout hd ε).Dc)
      (shUnit_nonneg hd Q ε h p x 3 (D0.layout hd ε).Dc (x.t + 2 * Fintype.card x.V + 4)) w a _
  have hsc : euFull hd Q ε h p x hδ w a (Score.view hd Q ε h p x η) ≤
      scoreEFull hd Q ε h p x hδ w η a :=
    units_le_scoreEOf hd ε h Q p x (euFull hd Q ε h p x hδ) w η a
  have hα := (mixCoeff_pos hd ε h (cSh_pos hd ε h hδ 0 0) (CSh_nonneg hd ε h hδ 0 0)).le
  calc _ ≤ stopHiUnit hd Q ε h p x w a (Score.view hd Q ε h p x η) := hle_unit
    _ ≤ (mixCoeff hd ε h (cSh hd ε h hδ 0 0) (CSh hd ε h hδ 0 0))⁻¹ *
          euMid hd Q ε h p x hδ w a (Score.view hd Q ε h p x η) := hmid
    _ ≤ (mixCoeff hd ε h (cSh hd ε h hδ 0 0) (CSh hd ε h hδ 0 0))⁻¹ *
          (2 * scoreEFull hd Q ε h p x hδ w η a) :=
        mul_le_mul_of_nonneg_left (hfull.trans (by linarith only [hsc])) (inv_nonneg.mpr hα)
    _ = C_stopHi hd ε h hδ * scoreEFull hd Q ε h p x hδ w η a := by unfold C_stopHi; ring

/-- Pointwise domination of the full terminal `.phys`/`.aux`/`.mat` shifted `hiSq` sum by
`C_termHi * scoreEFull`. -/
theorem term_hiSq_sum_le_scoreEFull (hδ : D0.markLoss hd ≤ δcapSh hd)
    (w : Word d x.t) (η : D6.Sample L₀ p x) (a : D7.Cover L₀ p x) :
    let s := (D6.observed x L₀ p η).status
    let X := shSys hd Q ε h x (D0.layout hd ε).Dc (x.t + 2 * Fintype.card x.V + 4) w s
    ∑ i : (auxSrc hd Q ε h x w s).ι,
      Real.exp (-(D0.small hd ε * (i.1.len : ℝ))) *
        X.hiSq 3 (M_sh hd) (Nst_sh hd ε) (κ₁_sh hd) i (η.1, η.2.1) ≤
      C_termHi hd ε h hδ * scoreEFull hd Q ε h p x hδ w η a := by
  dsimp only
  set s := (D6.observed x L₀ p η).status
  set X := shSys hd Q ε h x (D0.layout hd ε).Dc (x.t + 2 * Fintype.card x.V + 4) w s
  have hle_unit : ∑ i : (auxSrc hd Q ε h x w s).ι,
        Real.exp (-(D0.small hd ε * (i.1.len : ℝ))) *
          X.hiSq 3 (M_sh hd) (Nst_sh hd ε) (κ₁_sh hd) i (η.1, η.2.1) ≤
      termHiUnit hd Q ε h p x w a (Score.view hd Q ε h p x η) := by
    refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    exact hiSq_le_dsc_sq X 3 (M_sh hd) (Nst_sh hd ε) (two_κ_in_lt_κ₁ hd hδ) i (η.1, η.2.1)
  exact hle_unit.trans (units_right_le_scoreEOf_mix hd ε h Q p x
    (cSh_pos hd ε h hδ 3 (D0.layout hd ε).Dc) (CSh_nonneg hd ε h hδ 3 (D0.layout hd ε).Dc)
    (euMid_nonneg hd Q ε h p x hδ) w η a)

/-- **Deterministic `(U3)` low-depth indicator bound at `D0.stopSlope hd` and `D0.beta hd ε`**:
no extra exponential moment needed (already paid deterministically by `Z ≤ D0.envelope * scoreE`)! -/
def C_dloLow (hd : 2 ≤ d) (ε : ℝ) (h : 0 < ε) : ℝ :=
  (SCStops.Sys.u3_low 3 (D0.stopSlope hd) (Nst_sh hd ε) (D0.beta hd ε)
    (D0.upperB hd ε) (D0.count5 hd ε).choose
    (D0.beta_pos hd h).le (D0.upperB_lt hd h) (D0.count5 hd ε).choose_spec.1).choose *
    SCStops.WtB (D0.small hd ε) (D0.padding hd ε) * D0.envelope hd ε h

theorem aux_dlo_sq_sum_le_scoreE (ht : 1 ≤ x.t) (w : Word d x.t) (hw : (x.P.bareRun w).isSome)
    (η : D6.Sample L₀ p x) (a : D7.Cover L₀ p x) (maxM : ℕ) :
    let s := (D6.observed x L₀ p η).status
    let X := shSys hd Q ε h x (D0.layout hd ε).Dc maxM w s
    ∑ i : (auxSrc hd Q ε h x w s).ι,
      Real.exp (-(D0.small hd ε * (i.1.len : ℝ))) *
        X.dlo 3 (D0.stopSlope hd) (Nst_sh hd ε) (D0.beta hd ε) i ^ 2 ≤
      C_dloLow hd ε h * P16K.scoreE hd Q ε h p x w η a := by
  classical
  dsimp only
  let s := (D6.observed x L₀ p η).status
  let X := shSys hd Q ε h x (D0.layout hd ε).Dc maxM w s
  let Z := Probe2A5.zWord x.P (D0.path hd ε) w
  have hZ : 0 ≤ Z := Score.z_nonneg hd ε x w
  have hu3 := SCStops.Sys.u3_low 3 (D0.stopSlope hd) (Nst_sh hd ε) (D0.beta hd ε)
    (D0.upperB hd ε) (D0.count5 hd ε).choose
    (D0.beta_pos hd h).le (D0.upperB_lt hd h) (D0.count5 hd ε).choose_spec.1
  let Clow := hu3.choose
  have hClow0 : 0 ≤ Clow := hu3.choose_spec.1
  have hfam : ∀ k : AuxKey x.t,
      ∑ i ∈ univ.filter (fun i : (auxSrc hd Q ε h x w s).ι => X.win i = k),
        X.dlo 3 (D0.stopSlope hd) (Nst_sh hd ε) (D0.beta hd ε) i ^ 2 ≤ Clow * Z := fun k =>
    hu3.choose_spec.2 X (univ.filter fun i => X.win i = k) Z hZ
      (shSys_fcount hd Q ε h x ht (D0.layout hd ε).Dc maxM w hw s k)
  have hwt := SCStops.fam_weight_le (fun k : AuxKey x.t => X.spanK k) (D0.padding hd ε)
    (shSys_offCount hd Q ε h x (D0.layout hd ε).Dc maxM w s) (D0.small_pos hd h)
  have hfib : ∑ i : (auxSrc hd Q ε h x w s).ι,
        Real.exp (-(D0.small hd ε * (i.1.len : ℝ))) *
          X.dlo 3 (D0.stopSlope hd) (Nst_sh hd ε) (D0.beta hd ε) i ^ 2 =
      ∑ k : AuxKey x.t, Real.exp (-(D0.small hd ε * (X.spanK k : ℝ))) *
        ∑ i ∈ univ.filter (fun i : (auxSrc hd Q ε h x w s).ι => X.win i = k),
          X.dlo 3 (D0.stopSlope hd) (Nst_sh hd ε) (D0.beta hd ε) i ^ 2 := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := univ) (t := univ) (g := X.win) (fun _ _ => mem_univ _)]
    refine sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    refine sum_congr rfl fun i hi => ?_
    have hk : X.spanK k = i.1.len := by
      have hw' : X.win i = k := (mem_filter.mp hi).2
      rw [← hw']; rfl
    rw [hk]
  have hZ_sc : Z ≤ D0.envelope hd ε h * P16K.scoreE hd Q ε h p x w η a := by
    have hm3 := euStatic_m3 hd Q ε h p x ht w hw η a
    dsimp only at hm3
    have hnn : 0 ≤ ∑ pv : Fin (x.t + 1), ∑ k : AuxKey x.t,
        Real.exp (-(D0.small hd ε * (k.1.1.val : ℝ))) *
          (auxSys hd Q ε h x w s).Wfam d (D0.stops hd ε h).Kw (D0.stops hd ε h).Cb
            (D0.stops hd ε h).δW pv k (η.1, η.2.1) ^ 2 :=
      sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
    have heu_le : euStatic hd Q ε h p x w a (Score.view hd Q ε h p x η) ≤
        P16K.scoreE hd Q ε h p x w η a :=
      units_le_scoreEOf hd ε h Q p x (euStatic hd Q ε h p x) w η a
    have h1 : Z ≤ D0.envelope hd ε h * euStatic hd Q ε h p x w a (Score.view hd Q ε h p x η) := by
      exact (le_add_of_nonneg_right hnn).trans hm3
    exact h1.trans (mul_le_mul_of_nonneg_left heu_le (D0.envelope_pos hd ε h).le)
  calc ∑ i : (auxSrc hd Q ε h x w s).ι,
        Real.exp (-(D0.small hd ε * (i.1.len : ℝ))) *
          X.dlo 3 (D0.stopSlope hd) (Nst_sh hd ε) (D0.beta hd ε) i ^ 2
      = ∑ k : AuxKey x.t, Real.exp (-(D0.small hd ε * (X.spanK k : ℝ))) *
          ∑ i ∈ univ.filter (fun i : (auxSrc hd Q ε h x w s).ι => X.win i = k),
            X.dlo 3 (D0.stopSlope hd) (Nst_sh hd ε) (D0.beta hd ε) i ^ 2 := hfib
    _ ≤ ∑ k : AuxKey x.t, Real.exp (-(D0.small hd ε * (X.spanK k : ℝ))) * (Clow * Z) :=
        sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hfam k) (Real.exp_pos _).le
    _ = (∑ k : AuxKey x.t, Real.exp (-(D0.small hd ε * (X.spanK k : ℝ)))) * (Clow * Z) := by
        rw [← Finset.sum_mul]
    _ ≤ SCStops.WtB (D0.small hd ε) (D0.padding hd ε) * (Clow * Z) :=
        mul_le_mul_of_nonneg_right hwt (mul_nonneg hClow0 hZ)
    _ ≤ SCStops.WtB (D0.small hd ε) (D0.padding hd ε) *
          (Clow * (D0.envelope hd ε h * P16K.scoreE hd Q ε h p x w η a)) := by
        have hWt0 : 0 ≤ SCStops.WtB (D0.small hd ε) (D0.padding hd ε) :=
          le_trans (sum_nonneg fun _ _ => (Real.exp_pos _).le) hwt
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hZ_sc hClow0) hWt0
    _ = C_dloLow hd ε h * P16K.scoreE hd Q ε h p x w η a := by unfold C_dloLow; ring

end ShiftedSys

end CritFPTAS.CA1V2J.P16.altAgy
end
