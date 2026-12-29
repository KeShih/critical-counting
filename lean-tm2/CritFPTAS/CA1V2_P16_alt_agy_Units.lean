import CritFPTAS.CA1V2_D7_PSWalk
import CritFPTAS.CA1V2_P16_alt_agy_Matrix
import CritFPTAS.CA1V2_P16_alt_agy_RowBounds
import CritFPTAS.CA1V2_P16_Forecast
import CritFPTAS.CA1V2_P16_Rows
import CritFPTAS.CA1V2_P15
import CritFPTAS.CA1V2_P12
import CritFPTAS.ConcreteEU4Final

/-!
# CA-1 v2, P16 (`altAgy`). Static U7 units, strengthened activity, forecast/stop row domination

This module delivers four core components needed for the interior `LiveCopy` / `Fibre.Loads`
budget in `CritFPTAS.CA1V2J.P16.altAgy`:

1. **Strengthened activity splitting (`occurrence_full`)**: retains the full `a₀ ^ (n - k)`
   activity power on free marks (avoiding the `τ₀.q ^ s` slack loss of `P16.Copies.occurrence`)
   and collects exact `D0.envelope` domination inequalities (`reserve_le_envelope`,
   `cm3_le_envelope`, `cu7_le_envelope`, `activity_le_reference`).
2. **Direct `D0.u7` instantiation on `D6.auxiliary` (`euStatic`)**: instantiates
   `ConcreteEU4.u7m3_at` (`D0.u7 hd ε h`) directly on `D6.auxiliary` via the modified system
   `{ ConcreteD.sysOf ... with obs := fun _ _ => ∅ }` (`Λ = Empty`, `gaps = ∅`, `bstar = 0`,
   `extra = 0`). Unlike `P16.Predict.Rows.both` (which uses `D0.static17` whose constant
   never enters `D0.envelope` or `D0.tube`), `euStatic` satisfies `Predict.Nonneg`,
   `Predict.Paid` at `D0.u7`'s exact `(cU, CU)` (matching `D0.b26`), and `(M3b)` with
   `CM3 ≤ D0.envelope hd ε h` simultaneously dominating all four D6 `.fore` terms
   (`baseline`, `shortJ`, `incrementA`, `incrementE`) at non-`stat` rows and pricing `stat`
   rows via `D0.reserve * exp(small * len) * Z`.
3. **Complete `.fore` and `.stop` row domination on `unitFixedRow`**: bounds every non-`.z4`
   `.fore` row by `(d - 1) * |foreTerm|` and every non-`.z4` `.stop` row (`.static` and
   `.u4E h j`) by `2 * (d - 1) * |D0.proj5 hd ε| * ((d : ℝ) ^ g)⁻¹ * Real.exp (ε / 128 * g)`
   via `P12.link_norm`.
4. **Schur-test & `ActGood` bridge (`schur_sq_sum_le`, `actGood_scal_le`)**: transfers
   named-site kernel bounds `r_j ≤ C * a₀ * ∑_i K j i * W i` directly into the `ActGood`
   `ScalEnv` / `CycEnv` / `LoadEnv` bounds at `D0.activity`.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.altAgy

open Finset MeasureTheory AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words D8 P7 P8 P16
open ConcreteD ConcreteEU4

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

/-! ## 1. Strengthened activity splitting and `D0.envelope` helpers -/

section Activity

variable {d m t : ℕ}

lemma pay_degree_full {a r b ρ : ℝ} (hr : 0 < r) (hb : 0 < b)
    (ha : r * b ≤ a) (hρ : a ≤ ρ) {u : U3} (hu : ∀ i, ‖u i‖ ≤ r)
    {δ : A3} {k : ℕ} (hk : k ≤ Copies.order δ) :
    ‖mon δ u‖ * b ^ Copies.order δ ≤ ρ ^ k * a ^ (Copies.order δ - k) := by
  have ha' : 0 < a := lt_of_lt_of_le (mul_pos hr hb) ha
  have hm : ‖mon δ u‖ ≤ r ^ Copies.order δ := by
    unfold mon Copies.order
    rw [norm_mul, norm_mul, norm_pow, norm_pow, norm_pow, pow_add, pow_add]
    gcongr <;> exact hu _
  refine (mul_le_mul_of_nonneg_right hm (pow_nonneg hb.le _)).trans ?_
  rw [← mul_pow]
  refine (pow_le_pow_left₀ (mul_pos hr hb).le ha _).trans ?_
  have he : a ^ k * a ^ (Copies.order δ - k) = a ^ Copies.order δ := by
    rw [← pow_add, Nat.add_sub_of_le hk]
  rw [← he]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha'.le hρ k) (pow_nonneg ha'.le _)

variable (hd : 2 ≤ d) (ε : ℝ) (h : 0 < ε)
local notation "τ₀" => (D0.tolerance hd ε h)
local notation "a₀" => (Exists.choose (D0.activity hd ε h))
local notation "r₀" => (D0.tube hd ε h)
local notation "B₀" => (D0.base0 hd ε h)
local notation "b₀" => (Copies.divisor hd ε h)

theorem reserve_le_envelope : D0.reserve hd ε h ≤ D0.envelope hd ε h := by
  unfold D0.envelope D0.tieCount
  have h1 : 0 ≤ ((D0.words hd ε).choose / (min (D0.small hd ε / 2) 1) ^ 5) ^ 2 := by positivity
  linarith [abs_nonneg (SCAn.A20.a20C (D0.layout hd ε).ε0),
    abs_nonneg (D0.u7 hd ε h).choose_spec.choose_spec.choose,
    abs_nonneg (D0.u7 hd ε h).choose_spec.choose_spec.choose_spec.choose,
    abs_nonneg (D0.stageUnit d)]

theorem cm3_le_envelope :
    (D0.u7 hd ε h).choose_spec.choose_spec.choose ≤ D0.envelope hd ε h := by
  unfold D0.envelope D0.tieCount
  have h1 := (D0.reserve_pos hd h).le
  have h2 : 0 ≤ ((D0.words hd ε).choose / (min (D0.small hd ε / 2) 1) ^ 5) ^ 2 := by positivity
  linarith [le_abs_self (D0.u7 hd ε h).choose_spec.choose_spec.choose,
    abs_nonneg (SCAn.A20.a20C (D0.layout hd ε).ε0),
    abs_nonneg (D0.u7 hd ε h).choose_spec.choose_spec.choose_spec.choose,
    abs_nonneg (D0.stageUnit d)]

theorem cu7_le_envelope :
    (D0.u7 hd ε h).choose_spec.choose_spec.choose_spec.choose ≤ D0.envelope hd ε h := by
  unfold D0.envelope D0.tieCount
  have h1 := (D0.reserve_pos hd h).le
  have h2 : 0 ≤ ((D0.words hd ε).choose / (min (D0.small hd ε / 2) 1) ^ 5) ^ 2 := by positivity
  linarith [le_abs_self (D0.u7 hd ε h).choose_spec.choose_spec.choose_spec.choose,
    abs_nonneg (SCAn.A20.a20C (D0.layout hd ε).ε0),
    abs_nonneg (D0.u7 hd ε h).choose_spec.choose_spec.choose,
    abs_nonneg (D0.stageUnit d)]

theorem activity_le_reference : a₀ ≤ D0.reference hd ε h τ₀ :=
  (D0.activity hd ε h).choose_spec.2.1.trans (min_le_right _ _)

theorem reference_le_small_div_envelope :
    D0.reference hd ε h τ₀ ≤ D0.small hd ε / (2 * D0.envelope hd ε h) := by
  have he := D0.envelope_pos hd ε h
  have hs := D0.small_pos hd h
  have hden : 2 * D0.envelope hd ε h ≤
      2 * (1 + D0.envelope hd ε h +
        |(D0.words hd ε).choose / ConcreteCA1.L.epsM4T τ₀ ^ 5|) := by
    linarith [abs_nonneg ((D0.words hd ε).choose / ConcreteCA1.L.epsM4T τ₀ ^ 5)]
  unfold D0.reference
  refine (div_le_div_of_nonneg_right (min_le_left _ _) (by positivity)).trans ?_
  exact div_le_div_of_nonneg_left hs.le (by positivity) hden

theorem activity_le_small_div_envelope :
    a₀ ≤ D0.small hd ε / (2 * D0.envelope hd ε h) :=
  (activity_le_reference hd ε h).trans (reference_le_small_div_envelope hd ε h)

lemma scale_full {P : Finset ℕ} (D : Witness.Sig P)
    {u : U3} (hu : ∀ i, ‖u i‖ ≤ r₀) {δ : A3} (hk : D.val.card ≤ Copies.order δ) :
    ‖mon δ u / (Witness.wt P B₀ (τ₀).ρ D : ℂ)‖ ≤
      a₀ ^ (Copies.order δ - D.val.card) / (B₀ ^ (1 + D.val.card) * b₀ ^ Copies.order δ) := by
  have hB := zero_lt_one.trans_le (D0.base0_ge hd ε h)
  have hr := (D0.tolerance_pos hd ε h).2.2.2.2.1
  have hb := Copies.divisor_pos hd ε h
  have hw := Witness.price P hB hr D
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hw, Witness.wt,
    div_le_div_iff₀ (by positivity) (by positivity)]
  have hh := pay_degree_full (D0.tube_pos hd ε h) hb
    (D0.tube_mul_divisor_le hd ε h) (D0.activity hd ε h).choose_spec.2.2.1 hu hk
  convert mul_le_mul_of_nonneg_left hh (pow_nonneg hB.le (1 + D.val.card)) using 1 <;> ring

/-- Strengthened occurrence bound retaining the full `a₀ ^ (n - k)` factor on free marks
(no `τ₀.q ^ s` degradation). -/
theorem occurrence_full (Q : Quadrature d m) (p : Par) (x : Instc d) (w : Word d x.t)
    (hx : OK (plan hd Q ε h).K ε p x) (hw : (x.P.bareRun w).isSome)
    {u : U3} (hu : ∀ j, ‖u j‖ ≤ (plan hd Q ε h).K.ρu)
    {z : ℂ} (hz : ‖z‖ ≤ Real.exp (plan hd Q ε h).K.ν)
    (i : Fin (D8.placements (plan hd Q ε h) p x w).length) :
    let L₀ := plan hd Q ε h
    let c := (D8.placements L₀ p x w).get i
    let n := Copies.order (D8.uGrade c)
    let k := (Copies.signature hd Q ε h p x w i).val.card
    let W₀ := Witness.wt (SCB25.permBare x.P w) B₀ (KBDTol.ρ τ₀)
    ‖mon (D8.uGrade c) u * z ^ D8.zGrade c / (W₀ (Copies.signature hd Q ε h p x w i) : ℂ)‖ ≤
      (a₀ ^ (n - k) / (B₀ ^ (1 + k) * b₀ ^ n)) * Real.exp ((D8.zGrade c : ℝ) * r₀) := by
  dsimp only
  have hm := Copies.marked_degree hd Q ε h p x w hx hw i
  have hk : (Copies.signature hd Q ε h p x w i).val.card ≤
      Copies.order (D8.uGrade ((D8.placements (plan hd Q ε h) p x w).get i)) := by
    unfold Copies.order; omega
  rw [mul_div_right_comm, norm_mul, norm_pow, Real.exp_nat_mul]
  exact mul_le_mul (scale_full hd ε h (Copies.signature hd Q ε h p x w i) hu hk)
    (pow_le_pow_left₀ (norm_nonneg _) hz _) (by positivity)
    ((norm_nonneg _).trans (scale_full hd ε h (Copies.signature hd Q ε h p x w i) hu hk))

end Activity

/-! ## 2. Direct `D0.u7` instantiation on `D6.auxiliary` (`euStatic`) -/

section StaticU7

variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d)

local notation "L₀" => (plan hd Q ε h)
local notation "K₀" => (D6.Grid L₀ p x)
local notation "X₀" => (D6.hidden x L₀ p)
local notation "U₀" => (D0.u7 hd ε h)
local notation "S_c" => (D0.stops hd ε h)

/-- Family key `(len, off)` with `off < len + 1` matching `rowsV d x.t 1 (D0.roles d)`. -/
abbrev AuxKey (t : ℕ) := {k : Fin (t + 2) × Fin (t + 3) // k.2.val < k.1.val + 1}

lemma index_len_lt {t : ℕ} {i : D6.Index d t} (hi : i ∈ rowsV d t 1 (D0.roles d)) :
    i.len < t + 2 := by
  cases i with
  | inl q => exact q.2.1.isLt
  | inr q => simp [Idx13.len]

lemma index_off_lt {t : ℕ} {i : D6.Index d t} (hi : i ∈ rowsV d t 1 (D0.roles d)) :
    i.off < i.len + 1 := by
  classical
  have hv : i.valid := (mem_filter.mp hi).2
  cases i with
  | inl q => exact hv.2.2
  | inr q => simp [Idx13.off, Idx13.len]

lemma index_off_lt_t3 {t : ℕ} {i : D6.Index d t} (hi : i ∈ rowsV d t 1 (D0.roles d)) :
    i.off < t + 3 := by
  have h1 := index_len_lt hi
  have h2 := index_off_lt hi
  omega

open Classical in
/-- The `ConcreteD.StopsSrc` built from the non-`stat` rows of `D6.auxiliary`. -/
def auxSrc (w : Word d x.t) (s : D6.Status x) : StopsSrc x.V d :=
  let rp := D6.auxiliary x w L₀ s
  { ι := {i : D6.Index d x.t // i ∈ rowsL rp}
    Λ := Empty
    Ex := Unit
    Pv := Fin (x.t + 1)
    Kw := AuxKey x.t
    rows :=
      { pos := fun i => rp.F.pos i.1
        T := fun i => rp.F.T i.1
        y := fun _ => []
        W := fun i => rp.F.W i.1
        pm := fun i => rp.F.pm i.1 }
    ellRaw := fun _ _ _ => 0
    ellRRaw := fun i σ => rp.ell i.1 σ
    slot := Empty.elim
    m := Empty.elim
    A := Empty.elim
    Φ := Empty.elim
    gapsRaw := fun _ => ∅
    U := fun _ _ _ _ _ => 0
    Ψ := fun _ _ _ _ _ => 0
    J := fun _ _ => ∅
    mW := fun i => i.1.len
    short := fun i => rp.short i.1
    scal := fun i σ =>
      SCStops.pD d - SCLevels.rowT x.P.GS (bbOf x.P w) rp.F i.1
        (Geo3.rhoN4 x.P.GS (bbOf x.P w) (rp.F.R i.1) (L₀).Cm (L₀).Cp x.t (rp.F.pos i.1))
        (bv σ.2)
    bstar := fun _ => 0
    extra := fun _ => 0
    piv := fun i => ⟨min x.t (rp.F.pos i.1), Nat.lt_succ_of_le (min_le_left _ _)⟩
    win := fun i =>
      let hv : i.1 ∈ rowsV d x.t 1 (D0.roles d) := (mem_filter.mp i.2).1
      ⟨(⟨i.1.len, index_len_lt hv⟩, ⟨i.1.off, index_off_lt_t3 hv⟩), index_off_lt hv⟩
    spanK := fun k => k.1.1.val }

/-- The raw `sysOf` of `auxSrc` (for feeding `D0.stops17`, `D0.count5`, `D0.countRho`). -/
def auxRawSys (w : Word d x.t) (s : D6.Status x) :=
  sysOf x.P.GS (bbOf x.P w) x.t (L₀).Cm (L₀).Cp (S_c).M (S_c).Nst (auxSrc hd Q ε h x w s)

/-- The static `SCStops.Sys` obtained from `auxRawSys` by clearing `obs := fun _ _ => ∅`.
This preserves `n17score`, `Wpr`, `Wfam`, `FCount`, `RhoCount`, `M3In`, `U7In` definitionally
while making `ObsCard` and `N15Iface(obs)` trivial. -/
def auxSys (w : Word d x.t) (s : D6.Status x) :=
  { auxRawSys hd Q ε h x w s with obs := fun _ _ => ∅ }

private lemma auxSrc_pos_le (ht : 1 ≤ x.t) (w : Word d x.t) (hw : (x.P.bareRun w).isSome)
    (s : D6.Status x) (i : (auxSrc hd Q ε h x w s).ι) :
    (auxSrc hd Q ε h x w s).rows.pos i ≤ x.t :=
  ((P15.certified_rows hd x ht w hw L₀ s (D0.cap hd ε)).1 i.1 i.2).pos_le

open Classical in
private lemma auxSrc_mult (w : Word d x.t) (s : D6.Status x)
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
    have hlen : i.1.len = k.1.1.val := congrArg (fun z : AuxKey x.t => z.1.1.val) hwin
    have hoff : i.1.off = k.1.2.val := congrArg (fun z : AuxKey x.t => z.1.2.val) hwin
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨i.2, hlen, hoff⟩, hp'⟩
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
private lemma auxSrc_offCount (w : Word d x.t) (s : D6.Status x) :
    (auxRawSys hd Q ε h x w s).OffCount (D0.padding hd ε) := by
  intro n
  let f : (auxSrc hd Q ε h x w s).Kw → ℕ := fun k => k.1.2.val
  let S : Finset (auxSrc hd Q ε h x w s).Kw :=
    univ.filter fun k => (auxRawSys hd Q ε h x w s).spanK k = n
  have hsub : S.image f ⊆ range (n + 1) := by
    intro y hy
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hy
    have h1 : k.1.1.val = n := (mem_filter.mp hk).2
    have h2 : k.1.2.val < k.1.1.val + 1 := k.2
    exact mem_range.mpr (by dsimp only [f]; omega)
  have hinj : Set.InjOn f (S : Set (auxSrc hd Q ε h x w s).Kw) := by
    intro a ha b hb he
    have ha1 : a.1.1.val = n := (mem_filter.mp ha).2
    have hb1 : b.1.1.val = n := (mem_filter.mp hb).2
    exact Subtype.ext (Prod.ext (Fin.ext (ha1.trans hb1.symm)) (Fin.ext he))
  have h1 : S.card = (S.image f).card := (card_image_of_injOn hinj).symm
  have h2 : (S.image f).card ≤ n + 1 := (card_le_card hsub).trans (by rw [card_range])
  have h3 : n + 1 ≤ n + D0.padding hd ε := by unfold D0.padding; omega
  refine le_trans (le_of_eq (congrArg Finset.card (by
    ext k; simp only [S, mem_filter, mem_univ, true_and]))) ((h1.trans_le h2).trans h3)

private lemma auxSrc_stopRowsN17 (ht : 1 ≤ x.t) (w : Word d x.t)
    (hw : (x.P.bareRun w).isSome) (s : D6.Status x) :
    StopRowsN17 (L₀).Cm (L₀).Cp
      ⟨(D0.rows hd ε).K, (D0.rows hd ε).Cadm, D0.copies d, (D0.rows hd ε).K₂,
        (D0.rows hd ε).C₂, D0.rowPath hd, D0.coeff3 hd, D0.perLevel hd, D0.levelRate hd⟩
      x.P w (auxSrc hd Q ε h x w s) := by
  classical
  let rp := D6.auxiliary x w L₀ s
  have hrep := P15.certified_rows hd x ht w hw L₀ s (D0.cap hd ε)
  have hrep0 := P15.certified_rows hd x ht w hw L₀ s D0.initialCap
  have h15 := (P15.level_bounds hd ε x w hw rp hrep0 (P15.record hd x ht w hw L₀ s)).1
  refine ⟨?_, ?_, ?_⟩
  · intro k η hη
    have hsum : ∑ i ∈ univ.filter (fun i : (auxSrc hd Q ε h x w s).ι =>
          (auxSrc hd Q ε h x w s).win i = k), (auxSrc hd Q ε h x w s).rows.W i =
        ∑ i ∈ (rowsL rp).filter (fun i => i.len = k.1.1.val ∧ i.off = k.1.2.val), rp.F.W i := by
      refine sum_bij (fun i _ => i.1) (fun i hi => ?_) (fun _ _ _ _ he => Subtype.ext he)
        (fun i hi => ?_) (fun _ _ => rfl)
      · have hwin := (mem_filter.mp hi).2
        exact mem_filter.mpr ⟨i.2,
          congrArg (fun z : AuxKey x.t => z.1.1.val) hwin,
          congrArg (fun z : AuxKey x.t => z.1.2.val) hwin⟩
      · obtain ⟨hiL, hlen, hoff⟩ := mem_filter.mp hi
        refine ⟨⟨i, hiL⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩, rfl⟩
        exact Subtype.ext (Prod.ext (Fin.ext hlen) (Fin.ext hoff))
    rw [hsum]
    exact hrep.2.2.2.1 η hη k.1.1.val k.1.2.val
  · intro i hi
    exact hrep.2.2.2.2.2 i.1 i.2 hi
  · intro k ν hν hν1 hac r
    have hinner (σ : x.V → Bool) :
        ∑ i ∈ univ.filter (fun i : (auxSrc hd Q ε h x w s).ι =>
            (auxSrc hd Q ε h x w s).win i = k ∧ (auxSrc hd Q ε h x w s).short i = false),
          (SCLevels.rowA x.P.GS (bbOf x.P w) (L₀).Cm (auxSrc hd Q ε h x w s).rows r
              (fun j σb => min ((auxSrc hd Q ε h x w s).ellRRaw j σb)
                ((auxSrc hd Q ε h x w s).rows.R j)) i σ ^ 2 +
            |SCLevels.rowE x.P.GS (bbOf x.P w) x.t (L₀).Cm (L₀).Cp
              (auxSrc hd Q ε h x w s).rows r i σ|) =
        ∑ i ∈ (rowsL rp).filter (fun i => i.len = k.1.1.val ∧ i.off = k.1.2.val ∧
            rp.short i = false),
          (SCLevels.rowA x.P.GS (bbOf x.P w) (L₀).Cm rp.F r (ellC rp) i σ ^ 2 +
            |SCLevels.rowE x.P.GS (bbOf x.P w) x.t (L₀).Cm (L₀).Cp rp.F r i σ|) := by
      refine sum_bij (fun i _ => i.1) (fun i hi => ?_) (fun _ _ _ _ he => Subtype.ext he)
        (fun i hi => ?_) (fun i _ => ?_)
      · obtain ⟨hwin, hsh⟩ := (mem_filter.mp hi).2
        exact mem_filter.mpr ⟨i.2,
          congrArg (fun z : AuxKey x.t => z.1.1.val) hwin,
          congrArg (fun z : AuxKey x.t => z.1.2.val) hwin, hsh⟩
      · obtain ⟨hiL, hlen, hoff, hsh⟩ := mem_filter.mp hi
        refine ⟨⟨i, hiL⟩, mem_filter.mpr ⟨mem_univ _, ?_, hsh⟩, rfl⟩
        exact Subtype.ext (Prod.ext (Fin.ext hlen) (Fin.ext hoff))
      · rfl
    simp_rw [hinner]
    exact h15 ν hν hν1 hac k.1.1.val k.1.2.val r

/-- Full `U7M3Concl` for `auxSys` at `D0.u7`'s exact constants `(cU, CU, CM3, CU7)`. -/
theorem auxSys_u7m3 (ht : 1 ≤ x.t) (w : Word d x.t) (hw : (x.P.bareRun w).isSome)
    (τ : D6.Env L₀ p x) :
    let s := D6.readStatus x L₀ p τ
    let X := auxSys hd Q ε h x w s
    let κU := (ConcreteEU4.u7m3_at (S_c) (D0.stops_side hd h)).choose
    let cU := (U₀).choose
    let CU := (U₀).choose_spec.choose
    let CM3 := (U₀).choose_spec.choose_spec.choose
    let CU7 := (U₀).choose_spec.choose_spec.choose_spec.choose
    X.U7M3Concl d (S_c).CB (S_c).M (S_c).Nst (S_c).β (S_c).κ (S_c).κ₁ κU
      (S_c).δ' (S_c).ε' (S_c).κ'' (S_c).Kw (S_c).Cb (S_c).δW
      (SCB26.jointLaw2 K₀ (D7.PS x) (X₀).toV2 τ)
      (Probe2A5.zWord x.P (D0.path hd ε) w) (Probe2A5.biasBare x.P w) cU CU CM3 CU7 := by
  classical
  dsimp only
  let s := D6.readStatus x L₀ p τ
  let src := auxSrc hd Q ε h x w s
  let X := auxSys hd Q ε h x w s
  let μ := SCB26.jointLaw2 K₀ (D7.PS x) (X₀).toV2 τ
  let Z := Probe2A5.zWord x.P (D0.path hd ε) w
  let Yb := Probe2A5.biasBare x.P w
  have hμ : SCStops.IsProb μ := (SCB26.N.jointLaw2_facts hd x.V K₀ (D7.PS x) (X₀).toV2 τ).1
  have hZ : 0 ≤ Z := Score.z_nonneg hd ε x w
  have hYb : 0 ≤ Yb := Probe2A5.biasBare_nonneg x.P w
  have hrep : RepOK (P := x.P) (D0.rawRows hd (D0.cap hd ε)) w (D6.auxiliary x w L₀ s) :=
    P15.certified_rows hd x ht w hw L₀ s (D0.cap hd ε)
  have hTr : X.TrUnit := fun i r σ => SCLevels.fcCut_mem x.P.GS hd _ _ _
  have hT : X.TUnit := fun y r σ => SCLevels.fcCut_mem x.P.GS hd _ _ _
  have hU6 : X.U6In d (S_c).A0 (S_c).Ce (S_c).eps (S_c).lo (S_c).hi := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> intro i g hg <;> simp [X, auxSys, auxRawSys, sysOf, auxSrc] at hg
  have hU3 : ∀ k, X.U3In (S_c).CB (S_c).M (S_c).Nst (S_c).Cobs (S_c).Cg (S_c).bp
      (S_c).C5 (S_c).C15 (S_c).κN (univ.filter fun i => X.win i = k) μ Z := by
    intro k
    refine ⟨hT, ?_, ?_, ?_⟩
    · intro i g
      have hC := (D0.reserve_pos hd h).le
      simp only [X, auxSys, card_empty, Nat.cast_zero]
      exact mul_nonneg hC (Real.exp_pos _).le
    · exact (D0.count5 hd ε).choose_spec.2 x.P w hw (L₀).Cm (S_c).M (S_c).Nst src
        (univ.filter fun i => src.win i = k) (D0.path hd ε) (S_c).bp
        (D0.path_N5 hd ε) le_rfl (fun i _ => auxSrc_pos_le hd Q ε h x ht w hw s i)
        (fun j => by convert auxSrc_mult hd Q ε h x w s k j)
    · intro g r _ _ ν hν
      simp only [X, auxSys, sum_empty, mul_zero, sum_const_zero]
      have hkl := SCProb.kl_nonneg_of_le ν μ hν.1 hμ.1 hν.2.2 (hμ.2.trans hν.2.1.symm).le
      have hC15 : 0 ≤ (S_c).C15 := add_nonneg (D0.perLevel_pos hd).le (D0.reserve_pos hd h).le
      exact mul_nonneg (mul_nonneg (mul_nonneg hC15 (Real.exp_pos _).le) (Real.exp_pos _).le)
        (add_nonneg hZ hkl)
  have hU5 : ∀ k, X.U5In d (S_c).A0 (S_c).M (S_c).Nst (S_c).M1 (S_c).CK (S_c).α (S_c).ω
      (S_c).CJ (S_c).b (S_c).Crho (S_c).C9 (S_c).c1 (S_c).c2 (S_c).C15 (S_c).Cg (S_c).κN
      (univ.filter fun i => X.win i = k) μ Z := by
    intro k
    refine ⟨?_, ?_, hT, ?_, ?_, ?_, ?_, ?_⟩
    · intro i g hg; simp [X, auxSys, auxRawSys, sysOf, auxSrc] at hg
    · intro i g σ
      refine ⟨le_max_left _ _, max_le (min_le_right _ _) (min_le_right _ _)⟩
    · intro i g hg; simp [X, auxSys, auxRawSys, sysOf, auxSrc] at hg
    · have hl := ConcreteCA1.L.log_pos_of_two_le hd
      have hcap : (97 : ℝ) ≤ (D0.cap hd ε : ℝ) := by exact_mod_cast D0.cap_ge hd ε
      exact (D0.countRho hd ε).choose_spec.2 x.P w hw (S_c).M (S_c).Nst src
        (univ.filter fun i => src.win i = k) (D0.path hd ε) (S_c).b
        (D0.path_N5 hd ε)
        (by change 3 * Real.log d / (ConcreteCA1.L.CmT : ℝ) ≤ 3 * Real.log d / 97; norm_num [ConcreteCA1.L.CmT])
        (div_le_div_of_nonneg_left (by positivity) (by norm_num) hcap)
        (fun i _ => auxSrc_pos_le hd Q ε h x ht w hw s i)
        (fun j => by convert auxSrc_mult hd Q ε h x w s k j)
    · intro r ν hν
      have hgap (i : src.ι) : X.gaps i = ∅ := by simp [X, auxSys, auxRawSys, sysOf, auxSrc]
      simp only [hgap, sum_empty, mul_zero, sum_const_zero, zero_add]
      have hkl := SCProb.kl_nonneg_of_le ν μ hν.1 hμ.1 hν.2.2 (hμ.2.trans hν.2.1.symm).le
      exact mul_nonneg (mul_nonneg (mul_nonneg (D0.count9 hd).choose_spec.1 (by positivity))
        (Real.exp_pos _).le) hkl
    · intro g r _ _ ν hν
      have hp (i : src.ι) : X.presU5 i g = ∅ := by
        simp [SCStops.Sys.presU5, X, auxSys, auxRawSys, sysOf, auxSrc]
      simp only [hp, sum_empty, mul_zero, sum_const_zero]
      have hkl := SCProb.kl_nonneg_of_le ν μ hν.1 hμ.1 hν.2.2 (hμ.2.trans hν.2.1.symm).le
      have hC15 : 0 ≤ (S_c).C15 := add_nonneg (D0.perLevel_pos hd).le (D0.reserve_pos hd h).le
      exact mul_nonneg (mul_nonneg (mul_nonneg hC15 (Real.exp_pos _).le) (Real.exp_pos _).le)
        (add_nonneg hZ hkl)
    · intro i g hg; simp [X, auxSys, auxRawSys, sysOf, auxSrc] at hg
  have hM3 : X.M3In d (S_c).Cb (S_c).Kmult (S_c).c0 := by
    refine ⟨?_, ?_, hTr, ?_, ?_, ?_⟩
    · intro i σ
      have heq : X.scal i σ = SCStops.pD d - X.tr i (X.rho i) σ := by
        simp only [X, auxSys, auxRawSys, sysOf, auxSrc, SCStops.Sys.rho, Geo3.rhoN4,
          SCLevels.rowT, SCLevels.LvRows.apre, SCLevels.LvRows.R,
          D6.auxiliary, D6.represent, D6.frame, if_true]
      rw [heq, sub_self, abs_zero]
      exact add_nonneg (mul_nonneg (D0.reserve_pos hd h).le (abs_nonneg _)) (abs_nonneg _)
    · intro i σ; exact min_le_right _ _
    · intro i; exact Nat.le_add_right _ _
    · intro pv k
      have hsub : (univ.filter fun i : src.ι => X.piv i = pv ∧ X.win i = k) ⊆
          (univ.filter fun i : src.ι => src.win i = k).filter
            fun i => src.rows.pos i = pv.val := by
        intro i hi
        obtain ⟨hpv, hwin⟩ := (mem_filter.mp hi).2
        have hple : (D6.auxiliary x w L₀ s).F.pos i.1 ≤ x.t :=
          auxSrc_pos_le hd Q ε h x ht w hw s i
        have hval : src.rows.pos i = pv.val := by
          have h1 := congrArg Fin.val hpv
          simp only [X, auxSys, auxRawSys, sysOf, auxSrc] at h1
          rw [min_eq_right hple] at h1
          exact h1
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hwin⟩, hval⟩
      change _ ≤ D0.copies d
      exact (card_le_card hsub).trans (le_trans (le_of_eq (congrArg Finset.card (by
        ext i; simp only [src, mem_filter, mem_univ, true_and])))
        (auxSrc_mult hd Q ε h x w s k pv.val))
    · exact auxSrc_offCount hd Q ε h x w s
  have hellS : ∀ (i : src.ι) (σ : x.V → Bool),
      min (src.ellRRaw i σ) (src.rows.R i) =
        min (src.ellRRaw i (ConcreteD4.restrictS4 x.P.S σ)) (src.rows.R i) := by
    intro i σ
    have he : ConcreteD4.restrictS4 x.P.S (ConcreteD4.restrictS4 x.P.S σ) =
        ConcreteD4.restrictS4 x.P.S σ := by
      funext u
      unfold ConcreteD4.restrictS4
      by_cases hu : u ∈ x.P.S <;> simp [hu]
    have ht : D6.testAt x w hd (D6.book x w) s i.1 (ConcreteD4.restrictS4 x.P.S σ) =
        D6.testAt x w hd (D6.book x w) s i.1 σ := by
      funext r
      simp only [D6.testAt, he]
    simp only [src, auxSrc, D6.auxiliary, D6.represent, dif_pos hd, D6.first, ht]
  have hU7 : X.U7In d μ (S_c).ε' (S_c).κ' (S_c).c17 (S_c).C17 (S_c).CZ2 (S_c).Cx (S_c).ηx Z Yb := by
    refine ⟨?_, ?_, ?_⟩
    · -- Revision 6: the N17 rate is read at `D7.PS x`, whose `G[S]`, bare path and walk
      -- are those of `x.P` (CA1V2_D7_PSWalk); only the law `jointLaw2 K₀ (D7.PS x)` differs.
      have hw' : ((D7.PS x).bareRun w).isSome := by rw [D7.bareRun_PS]; exact hw
      have key := (D0.stopRate hd ε h).choose_spec.choose_spec.2.2 (D7.PS x) w hw' K₀ (X₀).toV2 τ
        (S_c).M (S_c).Nst src (D0.path hd ε) (D0.path_bounds hd ε).2.1
      simp only [D7.GS_PS, D7.bbOf_PS, D7.zWord_PS, D7.biasBare_PS] at key
      exact key
        (fun i => by
          obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hrep.1 i.1 i.2
          exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩) (fun _ => rfl)
        (fun k j => by convert auxSrc_mult hd Q ε h x w s k j) (fun _ => le_rfl)
        hellS (auxSrc_offCount hd Q ε h x w s)
        ((D7.stopRowsN17_PS x _ _ _ w src).2 (auxSrc_stopRowsN17 hd Q ε h x ht w hw s))
    · intro k
      simp only [X, auxSys, auxRawSys, sysOf, auxSrc, sq, zero_mul, sum_const_zero]
      exact mul_nonneg (D0.reserve_pos hd h).le hZ
    · intro k
      simp only [X, auxSys, auxRawSys, sysOf, auxSrc, sq, zero_mul, sum_const_zero]
      exact mul_nonneg (mul_nonneg (D0.reserve_pos hd h).le (Real.exp_pos _).le) hZ
  exact (U₀).choose_spec.choose_spec.choose_spec.choose_spec.2.2.2.2 μ X Z Yb
    hμ hZ hYb hU6 hU3 hU5 hM3 hU7

/-- The concrete `D0.u7` static forecast units `euStatic : Predict.Units hd Q ε h p x`:
its `(M3b)` constant `CM3` satisfies `CM3 ≤ D0.envelope hd ε h` and its exponential moment
matches `D0.u7`'s exact `(cU, CU)` without shrinking. -/
def euStatic : Predict.Units hd Q ε h p x := fun w _ q =>
  let s := D6.statusOf x X₀ q.1.1
  let X := auxSys hd Q ε h x w s
  let κU := (ConcreteEU4.u7m3_at (S_c) (D0.stops_side hd h)).choose
  X.EU d (S_c).CB (S_c).M (S_c).Nst (S_c).β (S_c).κ (S_c).κ₁ κU
    (S_c).δ' (S_c).ε' (S_c).κ''
    (Probe2A5.zWord x.P (D0.path hd ε) w) (Probe2A5.biasBare x.P w) (q.2.1, q.2.2)

theorem euStatic_nonneg : Predict.Nonneg hd Q ε h p x (euStatic hd Q ε h p x) := by
  intro w _ q
  unfold euStatic SCStops.Sys.EU SCStops.Sys.n17score
  refine add_nonneg (add_nonneg (add_nonneg (Score.z_nonneg hd ε x w)
    (Probe2A5.biasBare_nonneg x.P w)) ?_) ?_
  · refine sum_nonneg fun i _ => mul_nonneg (Real.exp_pos _).le ?_
    refine add_nonneg (add_nonneg (add_nonneg (sq_nonneg _) ?_) (sq_nonneg _)) (sq_nonneg _)
    exact sum_nonneg fun g _ => sum_nonneg fun r _ =>
      mul_nonneg (Real.exp_pos _).le (Real.iSup_nonneg fun _ => sq_nonneg _)
  · refine sum_nonneg fun i _ => mul_nonneg (Real.exp_pos _).le ?_
    exact add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))
      (sum_nonneg fun r _ => mul_nonneg (Real.exp_pos _).le (add_nonneg (sq_nonneg _) (abs_nonneg _)))

theorem euStatic_paid (ht : 1 ≤ x.t) : Predict.Paid hd Q ε h p x (euStatic hd Q ε h p x) := by
  intro w hw τ a
  exact (auxSys_u7m3 hd Q ε h p x ht w hw τ).2.2.2

/-- `(M3b)` for `euStatic` with `CM3 ≤ D0.envelope hd ε h`. -/
theorem euStatic_m3 (ht : 1 ≤ x.t) (w : Word d x.t) (hw : (x.P.bareRun w).isSome)
    (η : D6.Sample L₀ p x) (a : D7.Cover L₀ p x) :
    let τ := D6.environment x L₀ p η
    let s := D6.readStatus x L₀ p τ
    let X := auxSys hd Q ε h x w s
    Probe2A5.zWord x.P (D0.path hd ε) w +
      ∑ pv : Fin (x.t + 1), ∑ k : AuxKey x.t,
        Real.exp (-(D0.small hd ε * (k.1.1.val : ℝ))) *
          X.Wfam d (S_c).Kw (S_c).Cb (S_c).δW pv k (η.1, η.2.1) ^ 2 ≤
      D0.envelope hd ε h * euStatic hd Q ε h p x w a (Score.view hd Q ε h p x η) := by
  dsimp only
  have hm3 := (auxSys_u7m3 hd Q ε h p x ht w hw (D6.environment x L₀ p η)).2.1 (η.1, η.2.1)
  exact hm3.trans (mul_le_mul_of_nonneg_right (cm3_le_envelope hd ε h)
    (euStatic_nonneg hd Q ε h p x w a (Score.view hd Q ε h p x η)))

/-- The D6 forecast term read by a `.fore` row of a given `RowD`. -/
def foreTerm (L : Plan d) (w : Word d x.t) (η : D6.Draw x)
    (i : D6.Index d x.t) (r : RowD) : ℝ :=
  match r.term with
  | .static => D6.baseline x w L η i
  | .shortJ => D6.shortJ x w L η i
  | .n16A j => D6.incrementA x w L η i j
  | .n16E j => D6.incrementE x w L η i j
  | _ => 0

private lemma physical_eq_book_of_not_stat (w : Word d x.t) (L : Plan d) (s : D6.Status x)
    (i : D6.Index d x.t) (a : D6.Label d) (ha : D6.physical x w i = some a)
    (hn : (D6.auxiliary x w L s).stat i = false) :
    D6.physical x w i = D6.book x w i := by
  have hw : D6.weight x w i (D6.book x w i) ≠ 1 := by
    intro h1
    have : (D6.auxiliary x w L s).stat i = true := by
      simp [D6.auxiliary, D6.represent, h1]
    rw [hn] at this
    exact Bool.false_ne_true this
  rw [D6.book_weight, D6.physical_placed x w i a ha, ← ha] at hw
  exact D6.book_eq x w i a ha hw

/-- Every non-`.z4` `.fore` term at a non-`stat` row `i ∈ rowsL (D6.auxiliary ...)` is
pointwise bounded by `auxSys.Wpr`, with the `exp(δW * r)` bonus on `.n16A r` / `.n16E r`. -/
theorem foreTerm_le_Wpr (w : Word d x.t) (hw : (x.P.bareRun w).isSome)
    (η : D6.Sample L₀ p x) (i : D6.Index d x.t)
    (hi : i ∈ rowsL (D6.auxiliary x w L₀ (D6.observed x L₀ p η).status))
    (r : RowD) :
    let draw := D6.observed x L₀ p η
    let X := auxSys hd Q ε h x w draw.status
    (match r.term with
      | .n16A j => Real.exp ((S_c).δW * j)
      | .n16E j => Real.exp ((S_c).δW * j)
      | _ => 1) * |foreTerm x L₀ w draw i r| ≤
      X.Wpr d (S_c).Kw (S_c).Cb (S_c).δW ⟨i, hi⟩ (η.1, η.2.1) := by
  classical
  dsimp only
  let draw := D6.observed x L₀ p η
  let A := D6.actual x w L₀ draw.status
  let B := D6.auxiliary x w L₀ draw.status
  let X := auxSys hd Q ε h x w draw.status
  let ii : (auxSrc hd Q ε h x w draw.status).ι := ⟨i, hi⟩
  have hKw : 1 ≤ (S_c).Kw := (D0.words hd ε).choose_spec.1
  have hKw0 : 0 ≤ (S_c).Kw := zero_le_one.trans hKw
  have hCb0 : 0 ≤ (S_c).Cb := (D0.reserve_pos hd h).le
  have hWpr_ge {val : ℝ} (hv0 : 0 ≤ val)
      (hval : val ≤ |X.Bn d ii (η.1, η.2.1)| + |X.Jn d ii (η.1, η.2.1)| +
        ∑ k ∈ range (X.R ii), Real.exp ((S_c).δW * k) *
          (|X.An ii k (η.1, η.2.1)| + |X.En ii k (η.1, η.2.1)|)) :
      val ≤ X.Wpr d (S_c).Kw (S_c).Cb (S_c).δW ii (η.1, η.2.1) := by
    unfold SCStops.Sys.Wpr
    have hsum_nn : 0 ≤ |X.Bn d ii (η.1, η.2.1)| + |X.Jn d ii (η.1, η.2.1)| +
        ∑ k ∈ range (X.R ii), Real.exp ((S_c).δW * k) *
          (|X.An ii k (η.1, η.2.1)| + |X.En ii k (η.1, η.2.1)|) :=
      hv0.trans hval
    have h1 : val ≤ (S_c).Kw * (|X.Bn d ii (η.1, η.2.1)| + |X.Jn d ii (η.1, η.2.1)| +
        ∑ k ∈ range (X.R ii), Real.exp ((S_c).δW * k) *
          (|X.An ii k (η.1, η.2.1)| + |X.En ii k (η.1, η.2.1)|)) :=
      hval.trans (le_mul_of_one_le_left hsum_nn hKw)
    exact h1.trans (le_add_of_nonneg_right (abs_nonneg _)) |>.trans
      (by linarith [mul_nonneg hCb0 (abs_nonneg (X.bstar ii))])
  have hWpr_nn : 0 ≤ X.Wpr d (S_c).Kw (S_c).Cb (S_c).δW ii (η.1, η.2.1) :=
    hWpr_ge le_rfl (add_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))
      (sum_nonneg fun _ _ => mul_nonneg (Real.exp_pos _).le
        (add_nonneg (abs_nonneg _) (abs_nonneg _))))
  have hBn : |X.Bn d ii (η.1, η.2.1)| ≤ X.Wpr d (S_c).Kw (S_c).Cb (S_c).δW ii (η.1, η.2.1) :=
    hWpr_ge (abs_nonneg _) (by
      have hs : 0 ≤ ∑ j ∈ range (X.R ii), Real.exp ((S_c).δW * j) *
          (|X.An ii j (η.1, η.2.1)| + |X.En ii j (η.1, η.2.1)|) :=
        sum_nonneg fun _ _ => mul_nonneg (Real.exp_pos _).le (add_nonneg (abs_nonneg _) (abs_nonneg _))
      linarith [abs_nonneg (X.Jn d ii (η.1, η.2.1))])
  have hJn : |X.Jn d ii (η.1, η.2.1)| ≤ X.Wpr d (S_c).Kw (S_c).Cb (S_c).δW ii (η.1, η.2.1) :=
    hWpr_ge (abs_nonneg _) (by
      have hs : 0 ≤ ∑ j ∈ range (X.R ii), Real.exp ((S_c).δW * j) *
          (|X.An ii j (η.1, η.2.1)| + |X.En ii j (η.1, η.2.1)|) :=
        sum_nonneg fun _ _ => mul_nonneg (Real.exp_pos _).le (add_nonneg (abs_nonneg _) (abs_nonneg _))
      linarith [abs_nonneg (X.Bn d ii (η.1, η.2.1))])
  have hAn (j : ℕ) (hj : j < X.R ii) :
      Real.exp ((S_c).δW * j) * |X.An ii j (η.1, η.2.1)| ≤
        X.Wpr d (S_c).Kw (S_c).Cb (S_c).δW ii (η.1, η.2.1) := by
    refine hWpr_ge (mul_nonneg (Real.exp_pos _).le (abs_nonneg _)) ?_
    have hterm : Real.exp ((S_c).δW * j) * |X.An ii j (η.1, η.2.1)| ≤
        ∑ k ∈ range (X.R ii), Real.exp ((S_c).δW * k) *
          (|X.An ii k (η.1, η.2.1)| + |X.En ii k (η.1, η.2.1)|) :=
      calc Real.exp ((S_c).δW * j) * |X.An ii j (η.1, η.2.1)|
          ≤ Real.exp ((S_c).δW * j) * (|X.An ii j (η.1, η.2.1)| + |X.En ii j (η.1, η.2.1)|) :=
            mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (abs_nonneg _)) (Real.exp_pos _).le
        _ ≤ _ := single_le_sum (f := fun k : ℕ => Real.exp ((S_c).δW * (k : ℝ)) *
              (|X.An ii k (η.1, η.2.1)| + |X.En ii k (η.1, η.2.1)|))
            (fun k _ => mul_nonneg (Real.exp_pos _).le (add_nonneg (abs_nonneg _) (abs_nonneg _)))
            (mem_range.mpr hj)
    linarith [abs_nonneg (X.Bn d ii (η.1, η.2.1)), abs_nonneg (X.Jn d ii (η.1, η.2.1))]
  have hEn (j : ℕ) (hj : j < X.R ii) :
      Real.exp ((S_c).δW * j) * |X.En ii j (η.1, η.2.1)| ≤
        X.Wpr d (S_c).Kw (S_c).Cb (S_c).δW ii (η.1, η.2.1) := by
    refine hWpr_ge (mul_nonneg (Real.exp_pos _).le (abs_nonneg _)) ?_
    have hterm : Real.exp ((S_c).δW * j) * |X.En ii j (η.1, η.2.1)| ≤
        ∑ k ∈ range (X.R ii), Real.exp ((S_c).δW * k) *
          (|X.An ii k (η.1, η.2.1)| + |X.En ii k (η.1, η.2.1)|) :=
      calc Real.exp ((S_c).δW * j) * |X.En ii j (η.1, η.2.1)|
          ≤ Real.exp ((S_c).δW * j) * (|X.An ii j (η.1, η.2.1)| + |X.En ii j (η.1, η.2.1)|) :=
            mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (abs_nonneg _)) (Real.exp_pos _).le
        _ ≤ _ := single_le_sum (f := fun k : ℕ => Real.exp ((S_c).δW * (k : ℝ)) *
              (|X.An ii k (η.1, η.2.1)| + |X.En ii k (η.1, η.2.1)|))
            (fun k _ => mul_nonneg (Real.exp_pos _).le (add_nonneg (abs_nonneg _) (abs_nonneg _)))
            (mem_range.mpr hj)
    linarith [abs_nonneg (X.Bn d ii (η.1, η.2.1)), abs_nonneg (X.Jn d ii (η.1, η.2.1))]
  have hBstat : B.stat i = false := (mem_filter.mp hi).2
  cases ht : r.term with
  | static =>
    simp only [foreTerm, ht, one_mul]
    have hbl := D6.baseline_le x w hd hw L₀ draw i
    have hbv : |bvR x.P (L₀).Cm (L₀).Cp w B draw.redraw i| ≤
        X.Wpr d (S_c).Kw (S_c).Cb (S_c).δW ii (η.1, η.2.1) := by
      simp only [bvR, fvR, RowRep.flat, hBstat, Bool.false_or, Bool.false_eq_true, if_false]
      by_cases hsh : B.short i = true
      · rw [if_pos hsh]
        refine le_trans (le_of_eq ?_) hJn
        have hsh' : X.short ii = true := hsh
        simp only [SCStops.Sys.Jn, hsh', if_true]
        simp only [X, auxSys, auxRawSys, sysOf, auxSrc, ii, SCStops.Sys.rho, rhoR, Geo3.rhoN4,
          SCLevels.rowT, SCLevels.LvRows.apre, SCLevels.LvRows.R,
          draw, D6.observed, D6.draw, Hid2.drop, B, D6.auxiliary, D6.represent, D6.frame, if_true]
      · rw [if_neg hsh]
        refine le_trans (le_of_eq ?_) hBn
        have hsh' : ¬ X.short ii = true := hsh
        simp only [SCStops.Sys.Bn, hsh']
        simp only [X, auxSys, auxRawSys, sysOf, auxSrc, ii, ellC,
          SCLevels.rowT, SCLevels.LvRows.apre, SCLevels.LvRows.R,
          draw, D6.observed, D6.draw, Hid2.drop, B, D6.auxiliary, D6.represent, D6.frame,
          Bool.false_eq_true, if_false, if_true]
    exact hbl.trans hbv
  | shortJ =>
    simp only [foreTerm, ht, one_mul, D6.shortJ]
    by_cases he : D6.explicitJ x A i = true
    · rw [if_pos he, D6.forecast, D6.atDepth]
      cases hp : D6.physical x w i with
      | none => simpa using hWpr_nn
      | some a =>
        have hpb := physical_eq_book_of_not_stat x w L₀ draw.status i a hp hBstat
        have hAs : A.stat i = false := by
          simp only [A, D6.actual, D6.represent, hpb]
          exact hBstat
        have hAsh : A.short i = B.short i := by
          simp only [A, B, D6.actual, D6.auxiliary, D6.represent, hpb]
        have hsh : B.short i = true := by
          cases i with
          | inl q =>
            simp only [D6.explicitJ, RowRep.flat, hAs, Bool.false_or, hAsh] at he
            exact he
          | inr q => simp [D6.explicitJ] at he
        refine le_trans (le_of_eq ?_) hJn
        have hsh' : X.short ii = true := hsh
        have hdw : decide (D6.weight x w i (D6.book x w i) = 1) = false := hBstat
        simp only [SCStops.Sys.Jn, hsh', if_true]
        simp only [X, auxSys, auxRawSys, sysOf, auxSrc, ii, SCStops.Sys.rho,
          D6.cap, D6.vertex_eq x w hw, Geo3.rhoN4, SCLevels.rowT, SCLevels.LvRows.apre,
          SCLevels.LvRows.R, D6.actual, D6.auxiliary, D6.represent, D6.frame, hpb, hdw,
          Bool.false_eq_true, if_false, if_true, draw, D6.observed, D6.draw, Hid2.drop]
    · rw [if_neg he, abs_zero]; exact hWpr_nn
  | n16A j =>
    simp only [foreTerm, ht, D6.incrementA]
    by_cases hf : A.flat i = true
    · rw [if_pos hf, abs_zero, mul_zero]; exact hWpr_nn
    · rw [if_neg hf]
      have hAs : A.stat i = false := by
        cases h' : A.stat i
        · rfl
        · exfalso; exact hf (by simp [RowRep.flat, h'])
      have hAsh : A.short i = false := by
        cases h' : A.short i
        · rfl
        · exfalso; exact hf (by simp [RowRep.flat, h'])
      cases hp : D6.physical x w i with
      | none =>
        have h1 : D6.weight x w i (D6.physical x w i) = 1 := by simp [hp, D6.weight]
        have : A.stat i = true := by simp [A, D6.actual, D6.represent, h1]
        rw [hAs] at this; exact absurd this Bool.false_ne_true
      | some a =>
        have hpb := physical_eq_book_of_not_stat x w L₀ draw.status i a hp hBstat
        have hBsh : B.short i = false := by
          simpa [A, B, D6.actual, D6.auxiliary, D6.represent, hpb] using hAsh
        have hR : A.F.R i = X.R ii := by
          simp only [X, auxSys, auxRawSys, sysOf, auxSrc, ii, SCLevels.LvRows.R,
            A, D6.actual, D6.auxiliary, D6.represent, D6.frame, hpb]
        by_cases hj : j < X.R ii
        · refine le_trans (le_of_eq ?_) (hAn j hj)
          have hjA : j < A.F.R i := hR.symm ▸ hj
          have hDlev : Probe3LEVELS.Dlev (SCLevels.rowS x.P.GS (bbOf x.P w) A.F j) i
              (bv draw.redraw) = X.dtr ii j (η.1, η.2.1) := by
            unfold Probe3LEVELS.Dlev SCLevels.rowS SCStops.Sys.dtr
            dsimp only
            rw [SCLevels.chg3_sum]
            simp only [X, auxSys, auxRawSys, sysOf, auxSrc, ii, SCLevels.rowT,
              SCLevels.LvRows.apre, A, D6.actual, D6.auxiliary, D6.represent, D6.frame, hpb,
              draw, D6.observed, D6.draw, Hid2.drop]
          have hsh' : X.short ii = false := hBsh
          have hAn_eq : SCLevels.rowA x.P.GS (D6.vertex x w) (L₀).Cm A.F j (ellC A) i
              (bv draw.redraw) = X.An ii j (η.1, η.2.1) := by
            rw [D6.vertex_eq x w hw, SCLevels.rowA, Probe3LEVELS.Aval, hDlev,
              D6.common_level x w L₀ draw.status i hpb]
            simp only [SCStops.Sys.An, hsh', Bool.false_eq_true, if_false, Probe3LEVELS.ind,
              hjA, if_true, one_mul]
            simp only [X, auxSys, auxRawSys, sysOf, auxSrc, ii, ellC, SCLevels.LvRows.R,
              A, D6.actual, D6.auxiliary, D6.represent, D6.frame, hpb,
              draw, D6.observed, D6.draw, Hid2.drop]
          rw [hAn_eq]
        · have h0 : SCLevels.rowA x.P.GS (D6.vertex x w) (L₀).Cm A.F j (ellC A) i
              (bv draw.redraw) = 0 := by
            rw [SCLevels.rowA, Probe3LEVELS.Aval]
            simp [Probe3LEVELS.ind, hR, hj]
          rw [h0, abs_zero, mul_zero]; exact hWpr_nn
  | n16E j =>
    simp only [foreTerm, ht, D6.incrementE]
    by_cases hf : A.flat i = true
    · rw [if_pos hf, abs_zero, mul_zero]; exact hWpr_nn
    · rw [if_neg hf]
      have hAs : A.stat i = false := by
        cases h' : A.stat i
        · rfl
        · exfalso; exact hf (by simp [RowRep.flat, h'])
      have hAsh : A.short i = false := by
        cases h' : A.short i
        · rfl
        · exfalso; exact hf (by simp [RowRep.flat, h'])
      cases hp : D6.physical x w i with
      | none =>
        have h1 : D6.weight x w i (D6.physical x w i) = 1 := by simp [hp, D6.weight]
        have : A.stat i = true := by simp [A, D6.actual, D6.represent, h1]
        rw [hAs] at this; exact absurd this Bool.false_ne_true
      | some a =>
        have hpb := physical_eq_book_of_not_stat x w L₀ draw.status i a hp hBstat
        have hBsh : B.short i = false := by
          simpa [A, B, D6.actual, D6.auxiliary, D6.represent, hpb] using hAsh
        have hR : A.F.R i = X.R ii := by
          simp only [X, auxSys, auxRawSys, sysOf, auxSrc, ii, SCLevels.LvRows.R,
            A, D6.actual, D6.auxiliary, D6.represent, D6.frame, hpb]
        by_cases hj : j < X.R ii
        · refine le_trans (le_of_eq ?_) (hEn j hj)
          have hjA : j < A.F.R i := hR.symm ▸ hj
          have hDlev : Probe3LEVELS.Dlev (SCLevels.rowS x.P.GS (bbOf x.P w) A.F j) i
              (bv draw.redraw) = X.dtr ii j (η.1, η.2.1) := by
            unfold Probe3LEVELS.Dlev SCLevels.rowS SCStops.Sys.dtr
            dsimp only
            rw [SCLevels.chg3_sum]
            simp only [X, auxSys, auxRawSys, sysOf, auxSrc, ii, SCLevels.rowT,
              SCLevels.LvRows.apre, A, D6.actual, D6.auxiliary, D6.represent, D6.frame, hpb,
              draw, D6.observed, D6.draw, Hid2.drop]
          have hsh' : X.short ii = false := hBsh
          have hEn_eq : SCLevels.rowE x.P.GS (D6.vertex x w) x.t (L₀).Cm (L₀).Cp A.F j i
              (bv draw.redraw) = X.En ii j (η.1, η.2.1) := by
            rw [D6.vertex_eq x w hw, SCLevels.rowE, Probe3LEVELS.Eval, hDlev]
            simp only [SCStops.Sys.En, hsh', Bool.false_eq_true, if_false, Probe3LEVELS.ind,
              hjA, if_true, one_mul, neg_mul]
            simp only [X, auxSys, auxRawSys, sysOf, auxSrc, ii,
              A, D6.actual, D6.auxiliary, D6.represent, D6.frame, hpb,
              draw, D6.observed, D6.draw, Hid2.drop]
          rw [hEn_eq]
        · have h0 : SCLevels.rowE x.P.GS (D6.vertex x w) x.t (L₀).Cm (L₀).Cp A.F j i
              (bv draw.redraw) = 0 := by
            rw [SCLevels.rowE, Probe3LEVELS.Eval]
            simp [Probe3LEVELS.ind, hR, hj]
          rw [h0, abs_zero, mul_zero]; exact hWpr_nn
  | u2lo | u2hi _ | u4E _ _ | z4 =>
    simp only [foreTerm, ht, abs_zero, mul_zero]; exact hWpr_nn

/-- On `stat` rows, every `.fore` term has absolute value at most `1`, and the count of
`stat` rows per `(len, off)` is bounded by `D0.reserve * exp(D0.small * len) * Z`. -/
theorem stat_fore_bound (ht : 1 ≤ x.t) (w : Word d x.t) (hw : (x.P.bareRun w).isSome)
    (draw : D6.Draw x) (m₁ o₁ : ℕ) :
    (∀ i, (D6.actual x w L₀ draw.status).stat i = true → ∀ r : RowD,
      |foreTerm x L₀ w draw i r| ≤ 1) ∧
    ((((rowsV d x.t 1 (D0.roles d)).filter
        (fun i => (D6.auxiliary x w L₀ draw.status).stat i = true ∧
          i.len = m₁ ∧ i.off = o₁)).card : ℕ) : ℝ) ≤
      D0.reserve hd ε h * Real.exp (D0.small hd ε * m₁) *
        Probe2A5.zWord x.P (D0.path hd ε) w := by
  constructor
  · intro i hst r
    have hfl : (D6.actual x w L₀ draw.status).flat i = true := by simp [RowRep.flat, hst]
    cases ht' : r.term with
    | static =>
      simp only [foreTerm, ht', D6.baseline]
      split_ifs
      · simp
      · unfold D6.atDepth
        cases D6.physical x w i with
        | none => simp
        | some a =>
          simp only [hst, if_true]
          exact D6.direct_bound x w hd draw.spin a
    | shortJ =>
      simp only [foreTerm, ht', D6.shortJ]
      split_ifs
      · unfold D6.forecast D6.atDepth
        cases D6.physical x w i with
        | none => simp
        | some a =>
          simp only [hst, if_true]
          exact D6.direct_bound x w hd draw.spin a
      · simp
    | n16A _ => simp [foreTerm, ht', D6.incrementA, hfl]
    | n16E _ => simp [foreTerm, ht', D6.incrementE, hfl]
    | u2lo | u2hi _ | u4E _ _ | z4 => simp [foreTerm, ht']
  · have hrep := (P15.certified_rows hd x ht w hw L₀ draw.status (D0.cap hd ε)).2.2.2.2.1
      (D0.small hd ε) (D0.small_pos hd h) m₁ o₁
    have hc3 : D0.coeff3 hd (D0.small hd ε) ≤ D0.reserve hd ε h := by
      have hd2 : (1 : ℝ) ≤ (d : ℝ) + 2 := by
        have : (2 : ℝ) ≤ d := by exact_mod_cast hd
        linarith
      have hpow : (1 : ℝ) ≤ ((d : ℝ) + 2) ^ D0.padding hd ε := one_le_pow₀ hd2
      have h1 : D0.coeff3 hd (D0.small hd ε) ≤
          1 + |D0.proj5 hd ε| + |(D0.proj6 hd ε h).choose| + |(D0.layout hd ε).BZ12| +
          |(D0.words hd ε).choose| + |D0.coeff3 hd (D0.small hd ε)| + 1 / D0.small hd ε := by
        have hs := D0.small_pos hd h
        linarith [le_abs_self (D0.coeff3 hd (D0.small hd ε)),
          abs_nonneg (D0.proj5 hd ε), abs_nonneg (D0.proj6 hd ε h).choose,
          abs_nonneg (D0.layout hd ε).BZ12, abs_nonneg (D0.words hd ε).choose,
          one_div_nonneg.mpr hs.le]
      unfold D0.reserve
      exact h1.trans (le_mul_of_one_le_right (by linarith [D0.coeff3_nonneg hd (D0.small hd ε)]) hpow)
    have hZ : D0.rowPath hd x.V x.P.GS (SCLevels.bbList (bbOf x.P w) x.t) ≤
        Probe2A5.zWord x.P (D0.path hd ε) w := by
      have hlist : SCLevels.bbList (bbOf x.P w) x.t = (SCGreen.barePath x.P w).reverse := by
        obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hw
        have hlen : (SCGreen.barePath x.P w).reverse.length = x.t + 1 := by
          rw [List.length_reverse]
          exact (SCGreen.bare_path_mass_spec x.P w b hb).2.1
        apply List.ext_getElem
        · simp [SCLevels.bbList, hlen]
        · intro i h1 h2
          simp only [SCLevels.bbList, List.getElem_map, List.getElem_range, bbOf]
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2, Option.getD_some]
      rw [hlist]
      exact (D0.path_bounds hd ε).2.2 x.V x.P.GS x.P.GS_degree_le _
    refine hrep.trans ?_
    have hnn1 : 0 ≤ D0.rowPath hd x.V x.P.GS (SCLevels.bbList (bbOf x.P w) x.t) :=
      zero_le_one.trans (P15.row_path_one hd x _)
    exact mul_le_mul (mul_le_mul_of_nonneg_right hc3 (Real.exp_pos _).le) hZ hnn1
      (mul_nonneg (D0.reserve_pos hd h).le (Real.exp_pos _).le)

end StaticU7

/-! ## 3. Complete `.fore` and `.stop` row domination on `unitFixedRow` -/

section RowDom

variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d)
local notation "L₀" => (plan hd Q ε h)

private lemma multiplier_norm_le_sub_one (hd : 2 ≤ d) (x : Instc d) (w : Word d x.t)
    (q : D4.Inc d) : ‖D8.multiplier x w q‖ ≤ (d : ℝ) - 1 := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  unfold D8.multiplier
  split_ifs
  · rw [show (1 : ℂ) - (d : ℂ) = ((1 - (d : ℝ) : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
    linarith
  · simp; linarith

/-- Every non-`.z4` `.fore` `unitFixedRow` is bounded by `(d - 1) * |foreTerm|`. -/
theorem unitFixedRow_fore_le (w : Word d x.t) (η : D6.Sample L₀ p x)
    (e : Entry d) (hch : e.2.1.ch = .fore) (hz : e.2.1.term ≠ .z4)
    {i : D6.Index d x.t} (hi : D6.index x e.1 e.2 = some i) :
    ‖unitFixedRow L₀ p x w hd η e‖ ≤
      ((d : ℝ) - 1) * |foreTerm x L₀ w (D6.observed x L₀ p η) i e.2.1| := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hb : unitBefore L₀ p x w η e.1 e.2.1 i =
      ((1 - spinV η.1 (D6.vertex x w e.2.1.pos) : ℝ) : ℂ) *
        (foreTerm x L₀ w (D6.observed x L₀ p η) i e.2.1 : ℂ) := by
    unfold unitBefore foreTerm D8.vacancy P7.Matrix.env
    rw [hch]
    rcases e.2.1.term <;> simp
  unfold unitFixedRow
  rw [hi]
  simp only [hz, if_false, hb, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hm := multiplier_norm_le_sub_one hd x w e.2
  have hv : |1 - spinV η.1 (D6.vertex x w e.2.1.pos)| ≤ 1 := by
    unfold spinV; split_ifs <;> norm_num
  have ha := abs_nonneg (foreTerm x L₀ w (D6.observed x L₀ p η) i e.2.1)
  calc ‖D8.multiplier x w e.2‖ * (|1 - spinV η.1 (D6.vertex x w e.2.1.pos)| *
        |foreTerm x L₀ w (D6.observed x L₀ p η) i e.2.1|)
      ≤ ((d : ℝ) - 1) * (1 * |foreTerm x L₀ w (D6.observed x L₀ p η) i e.2.1|) := by
        gcongr
        linarith [norm_nonneg (D8.multiplier x w e.2)]
    _ = _ := by ring

/-- Every `.stop` `.static` or `.u4E` `unitFixedRow` satisfies the (K5)/(U4) exponential
gap decay bound using `P12.link_norm`. -/
theorem unitFixedRow_stop_le (w : Word d x.t) (η : D6.Sample L₀ p x)
    (e : Entry d) (hch : e.2.1.ch = .stop) (hz : e.2.1.term ≠ .z4) :
    let g := D5.stopGap e.1.base e.2.1.pos
    ‖unitFixedRow L₀ p x w hd η e‖ ≤
      2 * ((d : ℝ) - 1) * |D0.proj5 hd ε| * ((d : ℝ) ^ g)⁻¹ * Real.exp (ε / 128 * g) := by
  dsimp only
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hRHS : 0 ≤ 2 * ((d : ℝ) - 1) * |D0.proj5 hd ε| *
      ((d : ℝ) ^ D5.stopGap e.1.base e.2.1.pos)⁻¹ *
      Real.exp (ε / 128 * D5.stopGap e.1.base e.2.1.pos) := by
    have : 0 ≤ (d : ℝ) - 1 := by linarith
    positivity
  unfold unitFixedRow
  cases hi : D6.index x e.1 e.2 with
  | none => simpa only [norm_zero] using hRHS
  | some i =>
    simp only [hz, if_false, norm_mul]
    have hm := multiplier_norm_le_sub_one hd x w e.2
    have hnn : 0 ≤ |D0.proj5 hd ε| * ((d : ℝ) ^ D5.stopGap e.1.base e.2.1.pos)⁻¹ *
        Real.exp (ε / 128 * D5.stopGap e.1.base e.2.1.pos) := by positivity
    have hA (n : ℕ) :
        ‖unitAtDepth L₀ p x w η e.1 e.2.1 i n none‖ ≤
          |D0.proj5 hd ε| * ((d : ℝ) ^ D5.stopGap e.1.base e.2.1.pos)⁻¹ *
            Real.exp (ε / 128 * D5.stopGap e.1.base e.2.1.pos) := by
      unfold unitAtDepth
      simp only [hch]
      exact P12.link_norm p x hd Q ε h _ _ _ _
    have hB : ‖unitBefore L₀ p x w η e.1 e.2.1 i‖ ≤
        2 * (|D0.proj5 hd ε| * ((d : ℝ) ^ D5.stopGap e.1.base e.2.1.pos)⁻¹ *
          Real.exp (ε / 128 * D5.stopGap e.1.base e.2.1.pos)) := by
      unfold unitBefore
      simp only [hch]
      cases ht : e.2.1.term with
      | static =>
        simp only [SC.KID.RowSplitKind.termVal]
        exact (hA _).trans (by linarith)
      | u4E h' j =>
        dsimp only
        split_ifs
        · simp only [SC.KID.RowSplitKind.termVal]
          split_ifs with h1 h2 h2
          · simp only [sub_self, norm_zero]; linarith
          · rw [sub_zero]
            exact (norm_sub_le _ _).trans (by linarith [hA j, hA (j + 1)])
          · rw [zero_sub, norm_neg]
            exact (norm_sub_le _ _).trans (by linarith [hA j, hA (j + 1)])
          · simp only [sub_self, norm_zero]; linarith
        · rw [norm_zero]; linarith
      | shortJ | n16A _ | n16E _ | u2lo | u2hi _ | z4 =>
        rw [norm_zero]; linarith
    calc ‖D8.multiplier x w e.2‖ * ‖unitBefore L₀ p x w η e.1 e.2.1 i‖
        ≤ ((d : ℝ) - 1) * (2 * (|D0.proj5 hd ε| *
            ((d : ℝ) ^ D5.stopGap e.1.base e.2.1.pos)⁻¹ *
            Real.exp (ε / 128 * D5.stopGap e.1.base e.2.1.pos))) :=
          mul_le_mul hm hB (norm_nonneg _) (by linarith)
      _ = _ := by ring

end RowDom

/-! ## 4. Schur test and `ActGood` bridge for named singleton/pair loads -/

section SchurLoads

/-- Finite-dimensional Schur test: a nonnegative kernel with row sums `≤ A` and column sums
`≤ B` has `ℓ² → ℓ²` squared operator norm at most `A * B`. -/
theorem schur_sq_sum_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    (K : ι → κ → ℝ) (W : κ → ℝ) {A B : ℝ}
    (hA : 0 ≤ A) (_hB : 0 ≤ B)
    (hK : ∀ i j, 0 ≤ K i j) (_hW : ∀ j, 0 ≤ W j)
    (hrow : ∀ i, ∑ j, K i j ≤ A) (hcol : ∀ j, ∑ i, K i j ≤ B) :
    ∑ i, (∑ j, K i j * W j) ^ 2 ≤ A * B * ∑ j, W j ^ 2 := by
  have hcs (i : ι) : (∑ j, K i j * W j) ^ 2 ≤ A * ∑ j, K i j * W j ^ 2 := by
    have hsplit : ∑ j, K i j * W j = ∑ j, Real.sqrt (K i j) * (Real.sqrt (K i j) * W j) :=
      sum_congr rfl fun j _ => by
        rw [← mul_assoc, Real.mul_self_sqrt (hK i j)]
    rw [hsplit]
    refine (sum_mul_sq_le_sq_mul_sq univ (fun j => Real.sqrt (K i j))
      (fun j => Real.sqrt (K i j) * W j)).trans ?_
    have h1 : ∑ j, Real.sqrt (K i j) ^ 2 = ∑ j, K i j :=
      sum_congr rfl fun j _ => Real.sq_sqrt (hK i j)
    have h2 : ∑ j, (Real.sqrt (K i j) * W j) ^ 2 = ∑ j, K i j * W j ^ 2 :=
      sum_congr rfl fun j _ => by rw [mul_pow, Real.sq_sqrt (hK i j)]
    rw [h1, h2]
    exact mul_le_mul_of_nonneg_right (hrow i)
      (sum_nonneg fun j _ => mul_nonneg (hK i j) (sq_nonneg _))
  calc ∑ i, (∑ j, K i j * W j) ^ 2
      ≤ ∑ i, A * ∑ j, K i j * W j ^ 2 := sum_le_sum fun i _ => hcs i
    _ = A * ∑ i, ∑ j, K i j * W j ^ 2 := by rw [← Finset.mul_sum]
    _ = A * ∑ j, (∑ i, K i j) * W j ^ 2 := by
        congr 1
        rw [Finset.sum_comm]
        exact sum_congr rfl fun j _ => (Finset.sum_mul _ _ _).symm
    _ ≤ A * ∑ j, B * W j ^ 2 := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun j _ => ?_) hA
        exact mul_le_mul_of_nonneg_right (hcol j) (sq_nonneg _)
    _ = A * B * ∑ j, W j ^ 2 := by rw [← Finset.mul_sum, mul_assoc]

/-- Connect a single-shape named-site Schur load at activity `a₀ = (D0.activity hd ε h).choose`
directly into `ActGood`'s `ScalEnv`, yielding `∑ q² ≤ (τ₀.ξ30 / 9) * E` and `≤ τ₀.ξ * E`. -/
theorem actGood_schur_loads {d : ℕ} (hd : 2 ≤ d) (ε : ℝ) (h : 0 < ε)
    {S κ : Type} [Fintype S] [Fintype κ]
    (q : S → ℝ) (K : S → κ → ℝ) (W : κ → ℝ) {A B E : ℝ}
    (hq : ∀ i, 0 ≤ q i) (hA : 0 ≤ A) (hB : 0 ≤ B) (hE : 0 ≤ E)
    (hK : ∀ i j, 0 ≤ K i j) (hW : ∀ j, 0 ≤ W j)
    (hrow : ∀ i, ∑ j, K i j ≤ A) (hcol : ∀ j, ∑ i, K i j ≤ B)
    (hdom : ∀ i, q i ≤ (D0.activity hd ε h).choose * ∑ j, K i j * W j)
    (hWsq : ∑ j, W j ^ 2 ≤ D0.envelope hd ε h * E)
    (hAB : D0.reference hd ε h (D0.tolerance hd ε h) *
      Real.sqrt (A * B * D0.envelope hd ε h) ≤ D0.envelope hd ε h) :
    ∑ i, q i ^ 2 ≤ ((D0.tolerance hd ε h).ξ30 / 9) * E ∧
    ∑ i, q i ^ 2 ≤ (D0.tolerance hd ε h).ξ * E := by
  let a₀ := (D0.activity hd ε h).choose
  let τ₀ := D0.tolerance hd ε h
  let src := D0.source hd ε h τ₀
  have hact := (D0.activity hd ε h).choose_spec
  have hres1 : 1 ≤ D0.reserve hd ε h := by
    have hd2 : (1 : ℝ) ≤ (d : ℝ) + 2 := by
      have : (2 : ℝ) ≤ d := by exact_mod_cast hd
      linarith
    have hs := D0.small_pos hd h
    unfold D0.reserve
    exact one_le_mul_of_one_le_of_one_le
      (by linarith [abs_nonneg (D0.proj5 hd ε), abs_nonneg (D0.proj6 hd ε h).choose,
        abs_nonneg (D0.layout hd ε).BZ12, abs_nonneg (D0.words hd ε).choose,
        abs_nonneg (D0.coeff3 hd (D0.small hd ε)), one_div_nonneg.mpr hs.le])
      (one_le_pow₀ hd2)
  have hscal : ConcreteB.ScalEnv q a₀ src.ρ₀ src.Cscal src.CUs E := by
    let u : Unit → S → ℝ := fun _ i => ∑ j, K i j * W j
    let Bσ : Unit → ℝ := fun _ => Real.sqrt (A * B * D0.envelope hd ε h)
    refine ⟨Unit, inferInstance, fun _ => 1, u, Bσ, fun _ => le_rfl, hq,
      fun _ i => sum_nonneg fun j _ => mul_nonneg (hK i j) (hW j),
      fun _ => Real.sqrt_nonneg _, hE, ?_, ?_, ?_⟩
    · intro i
      simpa only [Fintype.sum_unique, pow_one, u] using hdom i
    · intro _
      simp only [u, Bσ]
      have hsq : Real.sqrt (A * B * D0.envelope hd ε h) ^ 2 = A * B * D0.envelope hd ε h :=
        Real.sq_sqrt (mul_nonneg (mul_nonneg hA hB) (D0.envelope_pos hd ε h).le)
      rw [hsq]
      calc ∑ i, (∑ j, K i j * W j) ^ 2
          ≤ A * B * ∑ j, W j ^ 2 := schur_sq_sum_le K W hA hB hK hW hrow hcol
        _ ≤ A * B * (D0.envelope hd ε h * E) :=
            mul_le_mul_of_nonneg_left hWsq (mul_nonneg hA hB)
        _ = (A * B * D0.envelope hd ε h) * (1 * E) := by ring
        _ ≤ (A * B * D0.envelope hd ε h) * (src.CUs * E) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hres1 hE)
              (mul_nonneg (mul_nonneg hA hB) (D0.envelope_pos hd ε h).le)
    · simpa only [Fintype.sum_unique, pow_one, Bσ, src, D0.source] using hAB
  have h1 := hact.2.2.2.2.1 q a₀ E hact.1.le le_rfl hscal
  have hload : ConcreteB.LoadEnv q a₀ src E := by
    refine ⟨fun _ => 0, q, fun _ => 0, fun i => by simp, ?_, hscal, ?_⟩
    · refine ⟨Empty, inferInstance, Empty.elim, Empty.elim, Empty.elim, 0,
        fun σ => Empty.elim σ, fun _ => le_rfl, fun σ => Empty.elim σ, fun σ => Empty.elim σ,
        le_rfl, hE, fun _ => by simp, fun σ => Empty.elim σ,
        by simp [src, D0.source, (D0.envelope_pos hd ε h).le]⟩
    · refine ⟨Empty, inferInstance, Empty.elim, Empty.elim, Empty.elim, Empty.elim,
        fun _ => 0, fun i => (Fintype.equivFin S i).val,
        fun a b hab => (Fintype.equivFin S).injective (Fin.ext (Int.ofNat_inj.mp hab)),
        fun C => Empty.elim C, fun _ => le_rfl, fun _ => le_rfl, hE, fun C => Empty.elim C,
        fun _ => by simp, by simp [src, D0.source, mul_nonneg (D0.envelope_pos hd ε h).le hE],
        fun _ => by simp⟩
  have h2 := hact.2.2.2.2.2.2 q a₀ E hact.1.le le_rfl hq hload
  exact ⟨h1, h2⟩

end SchurLoads

end CritFPTAS.CA1V2J.P16.altAgy
end
