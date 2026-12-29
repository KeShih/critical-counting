import CritFPTAS.CA1V2_P16_alt_agy_Matrix
import CritFPTAS.CA1V2_P16_alt_agy_RowBounds
import CritFPTAS.CA1V2_P16_alt_agy_Units
import CritFPTAS.CA1V2_P16_alt_agy_Replay

/-!
# CA-1 v2, P16 (`altAgy`). Complete channel row bounds and combined termwise estimates

Unifies all row channels (`.fore`, `.stop`, `.phys`, `.aux`, `.mat`) and all terms
(`.static`, `.shortJ`, `.n16A`, `.n16E`, `.u4E`, `.u2lo`, `.u2hi`, `.z4`) on the
collision-eliminated product `unitProduct`, then combines:
* `averagedRows_bound` (exact collision elimination, zero `Tail`/`wV`/`x.s`),
* `occurrence_full` (retaining full `a₀ ^ (n - k)` on free marks),
* `outer_price_prod_le` (general placements including `.wall` / frozen parts, exposing
  `replayUnit d = 3 * stagePrice d ^ 2`), and
* `entryTotal` channel-by-channel bounds (`euStatic` / `auxSys.Wpr`, `P8.descend`,
  `P12.link_norm`, `outputConst d`)

into the unconditional quiet term bound (`quiet_term_bound`) and the conditional
required-placement term bound (`pinned_term_bound`, taking only `P7.MassAgreement`).
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.altAgy
open Finset MeasureTheory AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words D8 P7 P8 P16
open ConcreteD

set_option maxHeartbeats 1400000
set_option maxRecDepth 4096

/-! ## 1. Universal bounds for `.phys` / `.aux` / `.mat` row channels -/

section ShortChannels
variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d)
local notation "L₀" => (plan hd Q ε h)
local notation "K₀" => (D6.Grid L₀ p x)

include hd in
/-- Unconditional bound `|SC.Proj.trD σu σ z| ≤ 1` for every spin assignment. -/
theorem trD_abs_le_one (σu : Bool) (σ : SC.Proj.Pos (d - 1) → Bool)
    (z : SC.Proj.Pos (d - 1)) :
    |SC.Proj.trD σu σ z| ≤ 1 := by
  have hlam : 0 < lamc (d - 1 + 1) := lamc_pos (by omega)
  have hbeta0 : 0 ≤ SC.Proj.betaC (d - 1) := by unfold SC.Proj.betaC; positivity
  have hbeta1 : SC.Proj.betaC (d - 1) ≤ 1 := by
    unfold SC.Proj.betaC
    rw [div_le_one (by linarith)]
    linarith
  have hbv : ∀ b : Bool, 0 ≤ SC.Proj.bv b ∧ SC.Proj.bv b ≤ 1 := fun b => by
    cases b <;> simp [SC.Proj.bv]
  have hsp : ∀ γ, 0 ≤ SC.Proj.sp σ γ ∧ SC.Proj.sp σ γ ≤ 1 := fun γ => hbv (σ γ)
  have hpar0 : 0 ≤ 1 - SC.Proj.bv (SC.Proj.parS σu σ z) := by
    linarith [(hbv (SC.Proj.parS σu σ z)).2]
  have hpar1 : 1 - SC.Proj.bv (SC.Proj.parS σu σ z) ≤ 1 := by
    linarith [(hbv (SC.Proj.parS σu σ z)).1]
  have hprod0 : 0 ≤ ∏ i : Fin (d - 1 + 1), (1 - SC.Proj.sp σ (z ++ [i])) :=
    prod_nonneg fun i _ => by linarith [(hsp (z ++ [i])).2]
  have hprod1 : ∏ i : Fin (d - 1 + 1), (1 - SC.Proj.sp σ (z ++ [i])) ≤ 1 :=
    prod_le_one₀ (fun i _ => by linarith [(hsp (z ++ [i])).2])
      (fun i _ => by linarith [(hsp (z ++ [i])).1])
  have hterm0 : 0 ≤ SC.Proj.betaC (d - 1) * (1 - SC.Proj.bv (SC.Proj.parS σu σ z)) *
      ∏ i : Fin (d - 1 + 1), (1 - SC.Proj.sp σ (z ++ [i])) :=
    mul_nonneg (mul_nonneg hbeta0 hpar0) hprod0
  have hterm1 : SC.Proj.betaC (d - 1) * (1 - SC.Proj.bv (SC.Proj.parS σu σ z)) *
      ∏ i : Fin (d - 1 + 1), (1 - SC.Proj.sp σ (z ++ [i])) ≤ 1 :=
    mul_le_one₀ (mul_le_one₀ hbeta1 hpar0 hpar1) hprod0 hprod1
  unfold SC.Proj.trD
  rw [abs_le]
  exact ⟨by linarith [(hsp z).1], by linarith [(hsp z).2]⟩

/-- Uniform norm bound on `D8.endpoint` in terms of `sup_g ‖K g‖`. -/
lemma endpoint_norm_le (w : Word d x.t) (r : RowD) (K : Option ℕ → ℂ) {M : ℝ}
    (hM : 0 ≤ M) (hK : ∀ g, ‖K g‖ ≤ M) :
    ‖D8.endpoint x w r K‖ ≤ (if r.alt.isSome then (2 : ℝ) else 1) * M := by
  unfold D8.endpoint
  cases h : r.alt with
  | none => simpa using hK none
  | some u =>
    rcases u with ⟨h0, pos⟩
    simp only [Option.isSome_some, ↓reduceIte]
    split_ifs
    · exact (norm_sub_le _ _).trans (by linarith [hK (some h0), hK none])
    · rw [norm_neg]
      exact (norm_sub_le _ _).trans (by linarith [hK (some h0), hK none])
    · rw [norm_zero]; linarith

/-- The raw projection coefficient inside `D8.heat` (before multiplying by `trD`). -/
def heatCoef (D : D8.SlotD x.V d) (s : D8.Deform d) (pins : D8.Mask d)
    (σ : Finset x.V) (g : Option ℕ) (z : SC.Proj.Pos (d - 1))
    (pm : D8.Dart x → Bool) : ℂ :=
  let st := D8.marks x D (pins ∪ D8.terminals x K₀ D none)
    (fun e => if e.2 = D8.zVD D z then false else pm e)
  let b := decide (D.u ∈ σ)
  let τ := D8.sigTD D σ
  match s with
  | none => SCShort.z4KOrig (K₀).Lblk (K₀).bblk (K₀).Bbuf (K₀).omegaK4 g (D8.T0D D) D.J st b τ z
  | some (sp, v) =>
      SCShort.z4K (K₀).Lblk (K₀).bblk (K₀).Bbuf (K₀).omegaK4 g (D8.T0D D) D.J sp st b τ v z

/-- Uniform norm bound on `unitAtDepth` for `.phys`, `.aux`, `.mat` rows at any deformation
`s : D8.Deform d`, factoring through `outputConst d` and `heatCoef`. -/
theorem unitAtDepth_short_norm_le (w : Word d x.t) (η : D6.Sample L₀ p x)
    (I : IRec2 d) (r : RowD) (hch : r.ch = .phys ∨ r.ch = .aux ∨ r.ch = .mat)
    (i : D6.Index d x.t) (n : ℕ) (s : D8.Deform d) {M : ℝ} (hM : 0 ≤ M)
    (hcoef : ∀ z ∈ SC.Proj.nodes (D8.layout x K₀ (D8.slot x w i n) s),
      D8.arm x (D8.slot x w i n) z = some (D4.mainLeg r) →
      ∀ (g : Option ℕ) (pm : D8.Dart x → Bool),
        ‖heatCoef hd Q ε h p x (D8.slot x w i n) s
          (D8.terminals x K₀ (D8.slot x w i n) s) (D6.observed x L₀ p η).spin g z pm‖ ≤ M) :
    let D := D8.slot x w i n
    ‖unitAtDepth L₀ p x w η I r i n s‖ ≤
      ((SC.Proj.nodes (D8.layout x K₀ D s)).filter
        fun z => D8.arm x D z = some (D4.mainLeg r)).card *
        ((if r.alt.isSome then (2 : ℝ) else 1) * (outputConst d * M)) := by
  dsimp only
  let D := D8.slot x w i n
  let draw := D6.observed x L₀ p η
  let pins := D8.terminals x K₀ D s
  let y₀ := P7.Matrix.env L₀ p x η (P7.Matrix.initial L₀ p x)
  let pm := D8.status L₀ p x w y₀ i
  have hmatch : unitAtDepth L₀ p x w η I r i n s =
      ∑ z ∈ SC.Proj.nodes (D8.layout x K₀ D s),
        if D8.arm x D z = some (D4.mainLeg r) then
          D8.endpoint x w r fun g =>
            unitOutput L₀ p x η r D pins z pm (D8.heat x K₀ D s pins draw.spin g z)
        else 0 := by
    rcases hch with h1 | h1 | h1 <;> simp [unitAtDepth, h1, D, draw, pins, y₀, pm]
  rw [hmatch, ← sum_filter]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ z ∈ (SC.Proj.nodes (D8.layout x K₀ D s)).filter
          (fun z => D8.arm x D z = some (D4.mainLeg r)),
          ‖D8.endpoint x w r fun g =>
            unitOutput L₀ p x η r D pins z pm (D8.heat x K₀ D s pins draw.spin g z)‖
      ≤ ∑ _z ∈ (SC.Proj.nodes (D8.layout x K₀ D s)).filter
          (fun z => D8.arm x D z = some (D4.mainLeg r)),
          ((if r.alt.isSome then (2 : ℝ) else 1) * (outputConst d * M)) := by
        refine sum_le_sum fun z hz => ?_
        obtain ⟨hzN, hzA⟩ := mem_filter.mp hz
        refine endpoint_norm_le x w r _ (mul_nonneg (outputConst_nonneg d) hM) fun g => ?_
        refine unitOutput_norm_le hd Q ε h p x η r D pins z pm _ hM fun pm' => ?_
        have hheat : D8.heat x K₀ D s pins draw.spin g z pm' =
            heatCoef hd Q ε h p x D s pins draw.spin g z pm' *
              (SC.Proj.trD (decide (D.u ∈ draw.spin)) (D8.sigTD D draw.spin) z : ℂ) := by
          cases s <;> rfl
        rw [hheat, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact (mul_le_mul (hcoef z hzN hzA g pm') (trD_abs_le_one hd _ _ z)
          (abs_nonneg _) hM).trans (by rw [mul_one])
    _ = _ := by rw [sum_const, nsmul_eq_mul]

/-- Uniform norm bound on `unitBefore` for ALL non-`.z4` `.phys`, `.aux`, `.mat` rows
(`.static`, `.u2lo`, `.u2hi`, and `0` on other terms), handling both short and long slabs. -/
theorem unitBefore_short_norm_le (w : Word d x.t) (η : D6.Sample L₀ p x)
    (I : IRec2 d) (r : RowD) (hch : r.ch = .phys ∨ r.ch = .aux ∨ r.ch = .mat)
    (hz : r.term ≠ .z4) (i : D6.Index d x.t) {M : ℝ} (hM : 0 ≤ M)
    (hA : ∀ n, ‖unitAtDepth L₀ p x w η I r i n none‖ ≤ M) :
    ‖unitBefore L₀ p x w η I r i‖ ≤ (if r.term = .static then (1 : ℝ) else 2) * M := by
  let rp := D6.actual x w L₀ (D6.observed x L₀ p η).status
  have hmatch : unitBefore L₀ p x w η I r i =
      if rp.short i then
        if r.term = .static then unitAtDepth L₀ p x w η I r i (D6.cap x w L₀ rp i) none else 0
      else
        let A := fun n => unitAtDepth L₀ p x w η I r i n none
        let R := rp.F.R i
        let ρ := D6.cap x w L₀ rp i
        let S := (min (R : ℕ∞) (Geo3.capHi x.P.GS (D6.vertex x w) (L₀).Cm r.pos)).toNat
        let g := SCStops.gOf 3 (r.traj + (r.alt.map Prod.fst).getD 0)
        let N := D4.lowRange L₀ r
        let ℓ := D8.first L₀ p x w (P7.Matrix.env L₀ p x η (P7.Matrix.initial L₀ p x)) i g R
          (g + (L₀).block.Dc)
        let k := SC.KID.RowSplitKind.u2 A ρ S ℓ N R
        match r.term with
        | .u2hi j => if N ≤ j ∧ j < R then k.termVal 0 r.term else 0
        | _ => k.termVal 0 r.term := by
    rcases hch with h1 | h1 | h1 <;> (simp only [unitBefore, h1, rp]; rfl)
  rw [hmatch]
  by_cases hsh : rp.short i = true
  · rw [if_pos hsh]
    by_cases hst : r.term = .static
    · rw [if_pos hst, if_pos hst, one_mul]; exact hA _
    · rw [if_neg hst, if_neg hst, norm_zero]; positivity
  · rw [if_neg hsh]
    dsimp only
    have hdiff (a b : ℕ) :
        ‖unitAtDepth L₀ p x w η I r i a none - unitAtDepth L₀ p x w η I r i b none‖ ≤ 2 * M :=
      (norm_sub_le _ _).trans (by linarith [hA a, hA b])
    cases ht : r.term with
    | static =>
      simp only [SC.KID.RowSplitKind.termVal, ↓reduceIte, one_mul]
      split_ifs <;> exact hA _
    | u2lo =>
      simp only [SC.KID.RowSplitKind.termVal, reduceCtorEq, ↓reduceIte]
      split_ifs
      · exact hdiff _ _
      · exact hdiff _ _
      · rw [norm_zero]; linarith
    | u2hi j =>
      simp only [SC.KID.RowSplitKind.termVal, reduceCtorEq, ↓reduceIte]
      split_ifs
      · rw [sub_self, norm_zero]; linarith
      · rw [sub_zero]; exact hdiff _ _
      · rw [zero_sub, norm_neg]; exact hdiff _ _
      · rw [sub_self, norm_zero]; linarith
      · rw [norm_zero]; linarith
      · rw [norm_zero]; linarith
    | z4 => exact (hz ht).elim
    | shortJ | n16A _ | n16E _ | u4E _ _ =>
      simp only [SC.KID.RowSplitKind.termVal, reduceCtorEq, ↓reduceIte, norm_zero]
      linarith

/-- Uniform `unitFixedRow` bound for any non-`.z4` `.phys` / `.aux` / `.mat` entry. -/
theorem unitFixedRow_short_norm_le (w : Word d x.t) (η : D6.Sample L₀ p x)
    (e : P7.Entry d) (hch : e.2.1.ch = .phys ∨ e.2.1.ch = .aux ∨ e.2.1.ch = .mat)
    (hz : e.2.1.term ≠ .z4) {i : D6.Index d x.t} (hi : D6.index x e.1 e.2 = some i)
    {M : ℝ} (hM : 0 ≤ M) (hA : ∀ n, ‖unitAtDepth L₀ p x w η e.1 e.2.1 i n none‖ ≤ M) :
    ‖unitFixedRow L₀ p x w hd η e‖ ≤
      ((d : ℝ) - 1) * ((if e.2.1.term = .static then (1 : ℝ) else 2) * M) := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hm : ‖D8.multiplier x w e.2‖ ≤ (d : ℝ) - 1 := by
    unfold D8.multiplier
    split_ifs
    · rw [show (1 : ℂ) - (d : ℂ) = ((1 - (d : ℝ) : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
      linarith
    · simp; linarith
  unfold unitFixedRow
  simp only [hi, hz, if_false, norm_mul]
  exact mul_le_mul hm (unitBefore_short_norm_le hd Q ε h p x w η e.1 e.2.1 hch hz i hM hA)
    (norm_nonneg _) (by linarith)

/-- Uniform `unitFixedRow` bound for any `.z4` entry (vanishes unless `Active`). -/
theorem unitFixedRow_z4_norm_le (w : Word d x.t) (η : D6.Sample L₀ p x) (e : P7.Entry d)
    (hz : e.2.1.term = .z4) :
    ‖unitFixedRow L₀ p x w hd η e‖ ≤ (d : ℝ) - 1 := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hm : ‖D8.multiplier x w e.2‖ ≤ (d : ℝ) - 1 := by
    unfold D8.multiplier
    split_ifs
    · rw [show (1 : ℂ) - (d : ℂ) = ((1 - (d : ℝ) : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
      linarith
    · simp; linarith
  unfold unitFixedRow
  cases hi : D6.index x e.1 e.2 with
  | none => rw [norm_zero]; linarith
  | some i =>
    simp only [hz, ↓reduceIte]
    split_ifs
    · simpa using hm
    · rw [mul_zero, norm_zero]; linarith

/-- Uniform `unitChange` bound for any `.phys`, `.aux`, or `.mat` `.z4` reader from
`unitAtDepth` bounds at `s = some (stopped B, v)` and `s = none`. -/
theorem unitChange_short_norm_le (η : D6.Sample L₀ p x) (a : D8.Request x)
    (B : D8.Mask d) (v : ℂ) {M₁ M₀ : ℝ}
    (h₁ : ‖unitAtDepth L₀ p x a.path η a.recd a.inc.1 a.idx a.inc.1.rho
        (some (D8.stopped L₀ x a B, v))‖ ≤ M₁)
    (h₀ : ‖unitAtDepth L₀ p x a.path η a.recd a.inc.1 a.idx a.inc.1.rho none‖ ≤ M₀) :
    ‖unitChange L₀ p x η a B v‖ ≤ M₁ + M₀ :=
  (norm_sub_le _ _).trans (add_le_add h₁ h₀)

end ShortChannels

/-! ## 2. Unified per-entry factorization of `unitProduct` across all channels -/

section EntryFactorization
variable {d m : ℕ}

/-- Single-entry contribution to `unitProduct`, bundling `unitFixedRow` and (when active)
its `unitChange`. -/
def entryTotal (L : Plan d) (p : Par) (x : Instc d) (w : Word d x.t)
    (c : List (Part d x.t)) (hd : 2 ≤ d) (η : D6.Sample L p x) (v : ℂ)
    (B : P7.Occ x c → D8.Mask d) (j : P7.Occ x c) : ℂ :=
  unitFixedRow L p x w hd η ((P7.ordered x c).get j) *
    if j ∈ P7.activeReaders L p x w c hd (P7.Matrix.env L p x η (P7.Matrix.initial L p x)) then
      unitChange L p x η (P7.reader x w c hd j) (B j) v
    else 1

theorem unitProduct_eq_prod_entryTotal (L : Plan d) (p : Par) (x : Instc d) (w : Word d x.t)
    (c : List (Part d x.t)) (hd : 2 ≤ d) (η : D6.Sample L p x) (v : ℂ)
    (B : P7.Occ x c → D8.Mask d) :
    unitProduct L p x w c hd η v B = ∏ j : P7.Occ x c, entryTotal L p x w c hd η v B j := by
  classical
  unfold unitProduct unitFixedProduct entryTotal
  rw [prod_mul_distrib, prod_ite, prod_const_one, mul_one]
  congr 1
  refine prod_congr ?_ (fun _ _ => rfl)
  ext j
  simp

variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d)
local notation "L₀" => (plan hd Q ε h)
local notation "S_c" => (D0.stops hd ε h)

private lemma not_mem_activeReaders_of_ne_z4 (w : Word d x.t) (c : List (Part d x.t))
    (η : D6.Sample L₀ p x) (j : P7.Occ x c)
    (hz : ((P7.ordered x c).get j).2.1.term ≠ .z4) :
    j ∉ P7.activeReaders L₀ p x w c hd (P7.Matrix.env L₀ p x η (P7.Matrix.initial L₀ p x)) := by
  intro hm
  classical
  have hact := (mem_filter.mp hm).2
  exact hz hact.2.1

/-- Channel bound: non-`.z4` `.fore` entry at a non-`stat` row `i ∈ rowsL (D6.auxiliary ...)`
is dominated by `(d - 1) * (n16 bonus)⁻¹ * auxSys.Wpr`. -/
theorem entryTotal_fore_nonstat_le (w : Word d x.t) (hw : (x.P.bareRun w).isSome)
    (c : List (Part d x.t)) (η : D6.Sample L₀ p x) (v : ℂ) (B : P7.Occ x c → D8.Mask d)
    (j : P7.Occ x c)
    (hch : ((P7.ordered x c).get j).2.1.ch = .fore)
    (hz : ((P7.ordered x c).get j).2.1.term ≠ .z4)
    {i : D6.Index d x.t} (hi : D6.index x ((P7.ordered x c).get j).1 ((P7.ordered x c).get j).2 = some i)
    (hiL : i ∈ rowsL (D6.auxiliary x w L₀ (D6.observed x L₀ p η).status)) :
    let e := (P7.ordered x c).get j
    let draw := D6.observed x L₀ p η
    let X := auxSys hd Q ε h x w draw.status
    ‖entryTotal L₀ p x w c hd η v B j‖ ≤
      ((d : ℝ) - 1) *
        (match e.2.1.term with
          | .n16A r => Real.exp (-((S_c).δW * r))
          | .n16E r => Real.exp (-((S_c).δW * r))
          | _ => 1) *
        X.Wpr d (S_c).Kw (S_c).Cb (S_c).δW ⟨i, hiL⟩ (η.1, η.2.1) := by
  dsimp only
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hna := not_mem_activeReaders_of_ne_z4 hd Q ε h p x w c η j hz
  rw [entryTotal, if_neg hna, mul_one]
  refine (unitFixedRow_fore_le hd Q ε h p x w η ((P7.ordered x c).get j) hch hz hi).trans ?_
  have hwpr := foreTerm_le_Wpr hd Q ε h p x w hw η i hiL ((P7.ordered x c).get j).2.1
  dsimp only at hwpr
  cases ht : ((P7.ordered x c).get j).2.1.term with
  | n16A r =>
    simp only [ht] at hwpr ⊢
    have hle : |foreTerm x L₀ w (D6.observed x L₀ p η) i ((P7.ordered x c).get j).2.1| ≤
        Real.exp (-((S_c).δW * r)) *
          (auxSys hd Q ε h x w (D6.observed x L₀ p η).status).Wpr d
            (S_c).Kw (S_c).Cb (S_c).δW ⟨i, hiL⟩ (η.1, η.2.1) := by
      rw [Real.exp_neg, inv_mul_eq_div, le_div_iff₀' (Real.exp_pos _)]
      exact hwpr
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hle (by linarith)
  | n16E r =>
    simp only [ht] at hwpr ⊢
    have hle : |foreTerm x L₀ w (D6.observed x L₀ p η) i ((P7.ordered x c).get j).2.1| ≤
        Real.exp (-((S_c).δW * r)) *
          (auxSys hd Q ε h x w (D6.observed x L₀ p η).status).Wpr d
            (S_c).Kw (S_c).Cb (S_c).δW ⟨i, hiL⟩ (η.1, η.2.1) := by
      rw [Real.exp_neg, inv_mul_eq_div, le_div_iff₀' (Real.exp_pos _)]
      exact hwpr
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hle (by linarith)
  | static | shortJ | u2lo | u2hi _ | u4E _ _ | z4 =>
    simp only [ht, one_mul] at hwpr ⊢
    rw [mul_one]
    exact mul_le_mul_of_nonneg_left hwpr (by linarith)

/-- Channel bound: non-`.z4` `.fore` entry at a `stat` row has norm at most `d - 1`. -/
theorem entryTotal_fore_stat_le (ht : 1 ≤ x.t) (w : Word d x.t) (hw : (x.P.bareRun w).isSome)
    (c : List (Part d x.t)) (η : D6.Sample L₀ p x) (v : ℂ) (B : P7.Occ x c → D8.Mask d)
    (j : P7.Occ x c)
    (hch : ((P7.ordered x c).get j).2.1.ch = .fore)
    (hz : ((P7.ordered x c).get j).2.1.term ≠ .z4)
    {i : D6.Index d x.t} (hi : D6.index x ((P7.ordered x c).get j).1 ((P7.ordered x c).get j).2 = some i)
    (hst : (D6.actual x w L₀ (D6.observed x L₀ p η).status).stat i = true) :
    ‖entryTotal L₀ p x w c hd η v B j‖ ≤ (d : ℝ) - 1 := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hna := not_mem_activeReaders_of_ne_z4 hd Q ε h p x w c η j hz
  rw [entryTotal, if_neg hna, mul_one]
  refine (unitFixedRow_fore_le hd Q ε h p x w η _ hch hz hi).trans ?_
  have h1 := (stat_fore_bound hd Q ε h x ht w hw (D6.observed x L₀ p η) 0 0).1 i hst
    ((P7.ordered x c).get j).2.1
  exact (mul_le_mul_of_nonneg_left h1 (by linarith)).trans (by rw [mul_one])

/-- Channel bound: `.fore` `.z4` entry at a concrete sparse witness on the interpolation
tube `InterpLog.tube (L₀).K.rv` has norm at most `4 * (d - 1)`. -/
theorem entryTotal_fore_z4_le (w : Word d x.t) (c : List (Part d x.t))
    (η : D6.Sample L₀ p x) {v : ℂ} (hv : v ∈ InterpLog.tube (L₀).K.rv)
    (B : P7.Occ x c → D8.Mask d) (j : P7.Occ x c)
    (hB : Readers.Concrete x w c hd Q ε h j (B j))
    (hch : ((P7.ordered x c).get j).2.1.ch = .fore)
    (hz : ((P7.ordered x c).get j).2.1.term = .z4) :
    ‖entryTotal L₀ p x w c hd η v B j‖ ≤ 4 * ((d : ℝ) - 1) := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  unfold entryTotal
  rw [norm_mul]
  have hf := unitFixedRow_z4_norm_le hd Q ε h p x w η ((P7.ordered x c).get j) hz
  split_ifs
  · have hc : ‖unitChange L₀ p x η (P7.reader x w c hd j) (B j) v‖ ≤ 4 :=
      unitChange_fore_norm_le hd Q ε h p x η (P7.reader x w c hd j) hch (B j) hB.2.2
        ((P8.dom_tube hd Q ε h).2 hv)
    exact (mul_le_mul hf hc (norm_nonneg _) (by linarith)).trans (le_of_eq (mul_comm _ _))
  · rw [norm_one, mul_one]; linarith

/-- Channel bound: non-`.z4` `.stop` entry (`.static` or `.u4E`) satisfies the (K5)/(U4)
exponential gap decay bound. -/
theorem entryTotal_stop_nonz4_le (w : Word d x.t) (c : List (Part d x.t))
    (η : D6.Sample L₀ p x) (v : ℂ) (B : P7.Occ x c → D8.Mask d) (j : P7.Occ x c)
    (hch : ((P7.ordered x c).get j).2.1.ch = .stop)
    (hz : ((P7.ordered x c).get j).2.1.term ≠ .z4) :
    let e := (P7.ordered x c).get j
    let g := D5.stopGap e.1.base e.2.1.pos
    ‖entryTotal L₀ p x w c hd η v B j‖ ≤
      2 * ((d : ℝ) - 1) * |D0.proj5 hd ε| * ((d : ℝ) ^ g)⁻¹ * Real.exp (ε / 128 * g) := by
  dsimp only
  have hna := not_mem_activeReaders_of_ne_z4 hd Q ε h p x w c η j hz
  rw [entryTotal, if_neg hna, mul_one]
  exact unitFixedRow_stop_le hd Q ε h p x w η ((P7.ordered x c).get j) hch hz

end EntryFactorization

/-! ## 3. Combined termwise bounds: unconditional `quiet` and conditional `pinned` -/

section TermBounds
variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d) (w : Word d x.t)
local notation "L₀" => (plan hd Q ε h)
local notation "K₀" => (D6.Grid L₀ p x)
local notation "C₀" => (D8.placements L₀ p x w)
local notation "S₀" => (Copies.signature hd Q ε h p x w)
local notation "W₀" => (Witness.wt (SCB25.permBare x.P w) (D0.base0 hd ε h)
  (SCB25.KBDTol.ρ (D0.tolerance hd ε h)))
local notation "a₀" => (Exists.choose (D0.activity hd ε h))
local notation "r₀" => (D0.tube hd ε h)
local notation "B₀" => (D0.base0 hd ε h)
local notation "b₀" => (Copies.divisor hd ε h)

/-- Full-mark reserve retaining `a₀ ^ (n - k)` on free marks. -/
def fullReserve (i : Fin (C₀).length) : ℝ :=
  let c := (C₀).get i
  let n := Copies.order (D8.uGrade c)
  let k := (S₀ i).val.card
  (a₀ ^ (n - k) / (B₀ ^ (1 + k) * b₀ ^ n)) * Real.exp ((D8.zGrade c : ℝ) * r₀)

lemma fullReserve_nonneg (i : Fin (C₀).length) : 0 ≤ fullReserve hd Q ε h p x w i := by
  have ha := (D0.activity hd ε h).choose_spec.1.le
  have hB := (zero_lt_one.trans_le (D0.base0_ge hd ε h)).le
  have hb := (Copies.divisor_pos hd ε h).le
  unfold fullReserve
  dsimp only
  positivity

open Classical in
/-- Sharpest combined coherent-placement term bound: collision-eliminated (no `Tail`,
no `wV`), full free-mark activity `a₀ ^ (n - k)`, general-placement replay factor
`(3 * replayUnit d) ^ degTotal (uGrade c)` (exposing `w4C d`), and unified `entryTotal`
product across all channels. -/
theorem coherent_term_bound (hx : OK (L₀).K ε p x) (hw : x.P.live w)
    (η : D6.Sample L₀ p x) (a : D7.Cover L₀ p x) {u : U3}
    (hu : ∀ j, ‖u j‖ ≤ (L₀).K.ρu) {z : ℂ} (hz : ‖z‖ ≤ Real.exp (L₀).K.ν) (v : ℂ)
    (θ : Fin x.t → Fin m) (i : Fin (C₀).length)
    (hm : ∀ t, P7.Coherent L₀ p x w ((C₀).get i) hd (Readers.atTail L₀ p x η a t)) :
    let c := (C₀).get i
    ∃ B, (∀ j, Readers.Concrete x w c hd Q ε h j (B j)) ∧
      ‖Fibre.raw hd Q ε h p x w η a u z v θ i / (W₀ (S₀ i) : ℂ)‖ ≤
        (if (P7.Matrix.darts x (P7.matrixRows x c)).Nodup then (1 : ℝ) else 0) *
          (fullReserve hd Q ε h p x w i *
            ((3 * replayUnit d) ^ degTotal (D8.uGrade c) *
              ((SCAn.A20.a20C (K₀).ε0) ^ (c.map (Outer.demands L₀ x w)).sum *
                Real.exp ((K₀).ε0 * (c.map (Outer.volume L₀ x w)).sum))) *
            ∏ j : P7.Occ x c, ‖entryTotal L₀ p x w c hd η v B j‖) := by
  dsimp only
  let c := (C₀).get i
  have hc : c ∈ C₀ := List.get_mem C₀ i
  obtain ⟨B, hB, havg⟩ := averagedRows_bound hd Q ε h p x w c hc η a v
  have ha := occurrence_full hd ε h Q p x w hx (x.P.sdl_bareLive_of_live w hw) hu hz i
  have hres : 0 ≤ fullReserve hd Q ε h p x w i := fullReserve_nonneg hd Q ε h p x w i
  have hout1 : ‖Readers.outer L₀ p x w c η a‖ ≤ (c.map (Outer.price L₀ p x w η.1)).prod :=
    Outer.bound L₀ p x w (Outer.eps_pos hd Q ε h p x)
      (Readers.atTail L₀ p x η a (P8.basePoint L₀ p x).2.2.2) c
  have hout2 := outer_price_prod_le hd Q ε h p x w hx.1 hc η.1
  dsimp only at hout2
  have hout : ‖Readers.outer L₀ p x w c η a‖ ≤
      (3 * replayUnit d) ^ degTotal (D8.uGrade c) *
        ((SCAn.A20.a20C (K₀).ε0) ^ (c.map (Outer.demands L₀ x w)).sum *
          Real.exp ((K₀).ε0 * (c.map (Outer.volume L₀ x w)).sum)) :=
    hout1.trans hout2
  have hsc := Copies.scalar_bound Q L₀ p x.P w hd θ c
  refine ⟨B, hB, ?_⟩
  rw [Fibre.raw, mul_div_right_comm, norm_mul]
  refine (mul_le_of_le_one_right (norm_nonneg _) hsc).trans ?_
  rw [Readers.core_eq p x w hd Q ε h hx hw η a u z v i hm, mul_div_right_comm, norm_mul, norm_mul]
  have hprod : ‖unitProduct L₀ p x w c hd η v B‖ =
      ∏ j : P7.Occ x c, ‖entryTotal L₀ p x w c hd η v B j‖ := by
    rw [unitProduct_eq_prod_entryTotal, norm_prod]
  rw [hprod] at havg
  refine (mul_le_mul ha (mul_le_mul hout havg (norm_nonneg _)
    ((norm_nonneg _).trans hout)) (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hres).trans ?_
  apply le_of_eq
  dsimp only [c, fullReserve]
  ring

open Classical in
/-- **Unconditional** termwise bound on every summand of the quiet directional background
`Fibre.optional` (needs neither `P7.MassAgreement` nor `Tail`/`wV`). -/
theorem quiet_term_bound (hx : OK (L₀).K ε p x) (hw : x.P.live w)
    (η : D6.Sample L₀ p x) (a : D7.Cover L₀ p x) {u : U3}
    (hu : ∀ j, ‖u j‖ ≤ (L₀).K.ρu) {z : ℂ} (hz : ‖z‖ ≤ Real.exp (L₀).K.ν) (v : ℂ)
    (θ : Fin x.t → Fin m) (i : Fin (C₀).length) (hq : Fibre.quiet x ((C₀).get i)) :
    let c := (C₀).get i
    ∃ B, (∀ j, Readers.Concrete x w c hd Q ε h j (B j)) ∧
      ‖Fibre.raw hd Q ε h p x w η a u z v θ i / (W₀ (S₀ i) : ℂ)‖ ≤
        (if (P7.Matrix.darts x (P7.matrixRows x c)).Nodup then (1 : ℝ) else 0) *
          (fullReserve hd Q ε h p x w i *
            ((3 * replayUnit d) ^ degTotal (D8.uGrade c) *
              ((SCAn.A20.a20C (K₀).ε0) ^ (c.map (Outer.demands L₀ x w)).sum *
                Real.exp ((K₀).ε0 * (c.map (Outer.volume L₀ x w)).sum))) *
            ∏ j : P7.Occ x c, ‖entryTotal L₀ p x w c hd η v B j‖) :=
  coherent_term_bound hd Q ε h p x w hx hw η a hu hz v θ i
    (fun _ => Fibre.consistent p x w _ L₀ hd hq _)

open Classical in
/-- Conditional termwise bound on every required placement (including `.O`, `.P`, `.wall`),
taking only `(hm : P7.MassAgreement L₀ p x)` (blocked solely by the `CA1V2_D5.window`
exterior-pin bug). -/
theorem pinned_term_bound (hx : OK (L₀).K ε p x) (hw : x.P.live w)
    (η : D6.Sample L₀ p x) (a : D7.Cover L₀ p x) {u : U3}
    (hu : ∀ j, ‖u j‖ ≤ (L₀).K.ρu) {z : ℂ} (hz : ‖z‖ ≤ Real.exp (L₀).K.ν) (v : ℂ)
    (θ : Fin x.t → Fin m) (i : Fin (C₀).length) (hm : P7.MassAgreement L₀ p x) :
    let c := (C₀).get i
    ∃ B, (∀ j, Readers.Concrete x w c hd Q ε h j (B j)) ∧
      ‖Fibre.raw hd Q ε h p x w η a u z v θ i / (W₀ (S₀ i) : ℂ)‖ ≤
        (if (P7.Matrix.darts x (P7.matrixRows x c)).Nodup then (1 : ℝ) else 0) *
          (fullReserve hd Q ε h p x w i *
            ((3 * replayUnit d) ^ degTotal (D8.uGrade c) *
              ((SCAn.A20.a20C (K₀).ε0) ^ (c.map (Outer.demands L₀ x w)).sum *
                Real.exp ((K₀).ε0 * (c.map (Outer.volume L₀ x w)).sum))) *
            ∏ j : P7.Occ x c, ‖entryTotal L₀ p x w c hd η v B j‖) := by
  have hg : 2 ≤ (L₀).block.g := le_trans (by decide : 2 ≤ 6) (le_max_left _ _)
  have hc := P7.coherent_of_mass L₀ p x w ((C₀).get i) hd hw hx.1 hg
    (P6.grid hd Q ε h p x).2.1.2.1 (P7.delta_le hd Q ε h) (List.get_mem C₀ i) hm
  exact coherent_term_bound hd Q ε h p x w hx hw η a hu hz v θ i (fun _ => hc _)

end TermBounds

end CritFPTAS.CA1V2J.P16.altAgy
end
