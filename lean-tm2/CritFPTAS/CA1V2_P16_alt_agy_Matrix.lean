import CritFPTAS.CA1V2_P16_Sparse
import CritFPTAS.CA1V2_P16_Quiet

/-!
# P16 (altAgy). Exact collision integration without `Tail` maximization

Integrate the private `Collisions` law inside `Readers.averagedRows`
before taking norms, for arbitrary `v : ℂ` and arbitrary cover sample
`a : D7.Cover`. This extends `P7.Matrix` from `v = 1` to general `v`,
cancels the factor `2` of the zero collision atom against the denominator
of `P7.Matrix.factor`, and eliminates all `occurrences` / `x.s`
dependence from the row bounds.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.altAgy
open Finset MeasureTheory AH ReadoutAsm CA2 SC.Phi SC.Words D8 P7 Readers
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

variable {d m : ℕ}

section UnitRows
variable (L : Plan d) (p : Par) (x : Instc d)

/-- Output channel with the collision multiplier `matrixW` stripped. -/
def unitOutput (η : D6.Sample L p x) (r : RowD) (D : SlotD x.V d)
    (pins : Mask d) (z : SC.Proj.Pos (d - 1)) (pm : Dart x → Bool)
    (R : (Dart x → Bool) → ℂ) : ℂ :=
  let y₀ := P7.Matrix.env L p x η (P7.Matrix.initial L p x)
  let K := D6.Grid L p x
  let y := zVD D z
  let T := (pins.filter fun γ => γ ≠ [] ∧ γ.dropLast = z).image (zVD D)
  let Qz := SC.Cover.incTags x.P.GS y
  let W := WqT K y T
  let f := fqT y
  let field := fun c : ℂ => @SCCube.k8Field (Dart x) _ ordVV Qz (fun _ => c) W f
  let u := cube L p x y₀
  let B := fun q e => SCCube.Bmat (fun _ : Unit => field (R pm)) () q e u
  let ρ := phase L p x y₀
  match r.ch with
  | .phys => SCCube.k8Rt Qz (fun _ => R pm) W f u
  | .aux =>
    let q := D4.undart x (r.phase.getD 0)
    (ρ q - 1) * B q q
  | .mat =>
    let (a, b) := r.matIO.getD (0, 0)
    let q := D4.undart x a
    let e := D4.undart x b
    let entry :=
      if e ∈ Qz then B q e
      else if ∃ γ ∈ pins, occEdgeD D γ = e ∧ arm x D γ = r.legs[1]? then
        let diff := R (Function.update pm e true) - R (Function.update pm e false)
        (-((deriv K.hProm (u e) : ℝ) : ℂ)) * field diff q u
      else 0
    ρ q * entry
  | _ => 0

def matScale (r : RowD) : ℂ := if r.ch = .mat then 2 else 1

private lemma matrixW_initial (η : D6.Sample L p x) (q : Dart x) :
    matrixW L p x (P7.Matrix.env L p x η (P7.Matrix.initial L p x)) q = 2 := by
  unfold matrixW
  rw [dif_pos (P7.Matrix.reserved L p x q)]
  simp [D7.W, D7.collisions, P7.Matrix.env, P7.Matrix.initial, wV, unitRoot]

private lemma output_initial (η : D6.Sample L p x) (r : RowD) (D : SlotD x.V d)
    (pins : Mask d) (z : SC.Proj.Pos (d - 1)) (pm : Dart x → Bool)
    (R : (Dart x → Bool) → ℂ) :
    output L p x (P7.Matrix.env L p x η (P7.Matrix.initial L p x)) r D pins z pm R =
      matScale r * unitOutput L p x η r D pins z pm R := by
  cases hr : r.ch <;> simp only [output, unitOutput, matScale, hr, reduceCtorEq, ↓reduceIte,
    one_mul]
  rw [matrixW_initial L p x η]
  ring

variable (w : Word d x.t)

/-- Depth evaluation with `matrixW` stripped. -/
def unitAtDepth (η : D6.Sample L p x) (I : IRec2 d) (r : RowD)
    (i : D6.Index d x.t) (n : ℕ) (s : Deform d) : ℂ :=
  let y₀ := P7.Matrix.env L p x η (P7.Matrix.initial L p x)
  let K := D6.Grid L p x
  let D := slot x w i n
  let draw := D6.observed x L p η
  let pm := status L p x w y₀ i
  let pins := terminals x K D s
  let st := D8.marks x D (pins ∪ terminals x K D none) pm
  match r.ch with
  | .fore =>
    let f := match s with
      | none => (D6.atDepth x w L draw i n : ℂ)
      | some (sp, v) =>
        if (D6.actual x w L draw.status).stat i then (D6.atDepth x w L draw i n : ℂ)
        else (D6.atDepth x w L draw i n : ℂ) -
          SCShort.z4DO_f K.Lblk K.bblk (T0D D) sp st (sigTD D draw.redraw) v
    vacancy L p x w y₀ r.pos * f
  | .stop => D8.link x K D s st draw.spin (D5.stopGap I.base r.pos)
  | _ =>
    ∑ z ∈ SC.Proj.nodes (layout x K D s),
      if arm x D z = some (D4.mainLeg r) then
        endpoint x w r fun g =>
          unitOutput L p x η r D pins z pm (heat x K D s pins draw.spin g z)
      else 0

lemma atDepth_initial (η : D6.Sample L p x) (I : IRec2 d) (r : RowD)
    (i : D6.Index d x.t) (n : ℕ) (s : Deform d) :
    D8.atDepth L p x w (P7.Matrix.env L p x η (P7.Matrix.initial L p x)) I r i n s =
      matScale r * unitAtDepth L p x w η I r i n s := by
  cases hr : r.ch with
  | fore =>
    simp only [D8.atDepth, unitAtDepth, matScale, hr, reduceCtorEq, ↓reduceIte, one_mul]
    rfl
  | stop => simp [D8.atDepth, unitAtDepth, matScale, hr, P7.Matrix.env]
  | phys | aux | mat =>
    simp only [D8.atDepth, unitAtDepth, hr, mul_sum]
    refine sum_congr rfl fun z _ => ?_
    split
    · cases he : r.alt with
      | none => simp only [endpoint, he, output_initial L p x η]; rfl
      | some u =>
        cases u
        simp only [endpoint, he, output_initial L p x η, mul_ite, mul_zero, mul_sub, mul_neg]
        rfl
    · rw [mul_zero]

/-- Pre-shortening row value with `matrixW` stripped. -/
def unitBefore (η : D6.Sample L p x) (I : IRec2 d) (r : RowD) (i : D6.Index d x.t) : ℂ :=
  let y₀ := P7.Matrix.env L p x η (P7.Matrix.initial L p x)
  let draw := D6.observed x L p η
  let rp := D6.actual x w L draw.status
  let R := rp.F.R i
  let ρ := D6.cap x w L rp i
  let A := fun n => unitAtDepth L p x w η I r i n none
  match r.ch with
  | .fore =>
    let f : ℝ := match r.term with
      | .static => D6.baseline x w L draw i
      | .shortJ => D6.shortJ x w L draw i
      | .n16A j => D6.incrementA x w L draw i j
      | .n16E j => D6.incrementE x w L draw i j
      | _ => 0
    vacancy L p x w y₀ r.pos * f
  | .stop =>
    let g := D5.stopGap I.base r.pos
    let k := SC.KID.RowSplitKind.u4 A ρ (first L p x w y₀ i g R g) R
    match r.term with
    | .u4E h j => if h = g ∧ j < R then k.termVal 0 (.u4E 0 j) else 0
    | .static => k.termVal 0 .static
    | _ => 0
  | _ =>
    if rp.short i then
      if r.term = .static then A ρ else 0
    else
      let S := (min (R : ℕ∞) (Geo3.capHi x.P.GS (D6.vertex x w) L.Cm r.pos)).toNat
      let g := SCStops.gOf 3 (r.traj + (r.alt.map Prod.fst).getD 0)
      let N := D4.lowRange L r
      let ℓ := first L p x w y₀ i g R (g + L.block.Dc)
      let k := SC.KID.RowSplitKind.u2 A ρ S ℓ N R
      match r.term with
      | .u2hi j => if N ≤ j ∧ j < R then k.termVal 0 r.term else 0
      | _ => k.termVal 0 r.term

lemma before_initial (η : D6.Sample L p x) (I : IRec2 d) (r : RowD) (i : D6.Index d x.t) :
    D8.before L p x w (P7.Matrix.env L p x η (P7.Matrix.initial L p x)) I r i =
      matScale r * unitBefore L p x w η I r i := by
  by_cases hm : r.ch = .mat
  · cases he : r.term <;>
      simp only [D8.before, unitBefore, hm, he, SC.KID.RowSplitKind.termVal,
        atDepth_initial L p x w η, mul_ite, mul_zero, mul_sub] <;> rfl
  · have h1 : matScale r = 1 := if_neg hm
    have ha (n : ℕ) : D8.atDepth L p x w (P7.Matrix.env L p x η (P7.Matrix.initial L p x))
        I r i n none = unitAtDepth L p x w η I r i n none := by
      rw [atDepth_initial L p x w η, h1, one_mul]
    rw [h1, one_mul]
    simp only [D8.before, unitBefore, ha]
    rfl

/-- Shortening change with `matrixW` stripped. -/
def unitChange (η : D6.Sample L p x) (a : Request x) (B : Mask d) (v : ℂ) : ℂ :=
  let f := unitAtDepth L p x a.path η a.recd a.inc.1 a.idx a.inc.1.rho
  f (some (stopped L x a B, v)) - f none

lemma change_initial (η : D6.Sample L p x) (a : Request x) (B : Mask d) (v : ℂ) :
    D8.change L p x (P7.Matrix.env L p x η (P7.Matrix.initial L p x)) a B v =
      matScale a.inc.1 * unitChange L p x η a B v := by
  simp only [D8.change, unitChange, atDepth_initial L p x _ η, mul_sub]

lemma change_scale (η : D6.Sample L p x) (t : Tail L p x) (a : Request x) (B : Mask d) (v : ℂ) :
    D8.change L p x (P7.Matrix.env L p x η t) a B v =
      P7.Matrix.ratio L p x t a.inc.1 *
        D8.change L p x (P7.Matrix.env L p x η (P7.Matrix.initial L p x)) a B v := by
  simp only [D8.change, P7.Matrix.depth_scale L p x η t, mul_sub]

/-! ## Scaling `stoppedRows` across `Tail` for arbitrary `a : D7.Cover` and `v : ℂ` -/

section TailElim
variable (c : List (Part d x.t)) (hd : 2 ≤ d)

private lemma active_env (η : D6.Sample L p x) (a : D7.Cover L p x) (t : Tail L p x)
    (e : Entry d) :
    Active L p x w hd (atTail L p x η a t) e ↔
      Active L p x w hd (P7.Matrix.env L p x η (P7.Matrix.initial L p x)) e := Iff.rfl

private lemma activeReaders_env (η : D6.Sample L p x) (a : D7.Cover L p x) (t : Tail L p x) :
    activeReaders L p x w c hd (atTail L p x η a t) =
      activeReaders L p x w c hd (P7.Matrix.env L p x η (P7.Matrix.initial L p x)) := rfl

private lemma atDepth_cover (η : D6.Sample L p x) (a : D7.Cover L p x) (t : Tail L p x)
    (I : IRec2 d) (r : RowD) (i : D6.Index d x.t) (n : ℕ) (s : Deform d) :
    D8.atDepth L p x w (atTail L p x η a t) I r i n s =
      D8.atDepth L p x w (P7.Matrix.env L p x η t) I r i n s := rfl

private lemma before_cover (η : D6.Sample L p x) (a : D7.Cover L p x) (t : Tail L p x)
    (I : IRec2 d) (r : RowD) (i : D6.Index d x.t) :
    D8.before L p x w (atTail L p x η a t) I r i =
      D8.before L p x w (P7.Matrix.env L p x η t) I r i := rfl

private lemma change_cover (η : D6.Sample L p x) (a : D7.Cover L p x) (t : Tail L p x)
    (q : Request x) (B : Mask d) (v : ℂ) :
    D8.change L p x (atTail L p x η a t) q B v =
      D8.change L p x (P7.Matrix.env L p x η t) q B v := rfl

open Classical in
def unitFixedRow (η : D6.Sample L p x) (e : Entry d) : ℂ :=
  match D6.index x e.1 e.2 with
  | none => 0
  | some i =>
    multiplier x w e.2 *
      (if e.2.1.term = .z4 then
        (if Active L p x w hd (P7.Matrix.env L p x η (P7.Matrix.initial L p x)) e then 1 else 0)
       else unitBefore L p x w η e.1 e.2.1 i)

def unitFixedProduct (η : D6.Sample L p x) : ℂ :=
  ∏ j : Occ x c, unitFixedRow L p x w hd η ((ordered x c).get j)

def unitStoppedRows (η : D6.Sample L p x) (v : ℂ) : ℂ :=
  unitFixedProduct L p x w c hd η *
    ∏ j ∈ activeReaders L p x w c hd (P7.Matrix.env L p x η (P7.Matrix.initial L p x)),
      ∑ B ∈ (roots L x (reader x w c hd j)).powerset,
        (stoppedProb L x (reader x w c hd j) (deliveries x w c) B : ℂ) *
        unitChange L p x η (reader x w c hd j) B v

def unitProduct (η : D6.Sample L p x) (v : ℂ) (B : Occ x c → Mask d) : ℂ :=
  unitFixedProduct L p x w c hd η *
    ∏ j ∈ activeReaders L p x w c hd (P7.Matrix.env L p x η (P7.Matrix.initial L p x)),
      unitChange L p x η (reader x w c hd j) (B j) v

open Classical in
private lemma entry_scale (η : D6.Sample L p x) (a : D7.Cover L p x) (t : Tail L p x)
    (e : Entry d) (v : ℂ) :
    (fixedRow L p x w hd (atTail L p x η a t) e *
      if Active L p x w hd (atTail L p x η a t) e then
        ∑ B ∈ (roots L x (ask x w hd e)).powerset,
          (stoppedProb L x (ask x w hd e) (deliveries x w c) B : ℂ) *
            D8.change L p x (atTail L p x η a t) (ask x w hd e) B v
      else 1) =
    P7.Matrix.ratio L p x t e.2.1 * matScale e.2.1 *
      (unitFixedRow L p x w hd η e *
        if Active L p x w hd (P7.Matrix.env L p x η (P7.Matrix.initial L p x)) e then
          ∑ B ∈ (roots L x (ask x w hd e)).powerset,
            (stoppedProb L x (ask x w hd e) (deliveries x w c) B : ℂ) *
              unitChange L p x η (ask x w hd e) B v
        else 1) := by
  have ha : Active L p x w hd (atTail L p x η a t) e ↔
      Active L p x w hd (P7.Matrix.env L p x η (P7.Matrix.initial L p x)) e := Iff.rfl
  cases hi : D6.index x e.1 e.2 with
  | none => simp [fixedRow, unitFixedRow, hi]
  | some i =>
    by_cases hz : e.2.1.term = .z4
    · by_cases hact : Active L p x w hd (P7.Matrix.env L p x η (P7.Matrix.initial L p x)) e
      · have hact' : Active L p x w hd (atTail L p x η a t) e := ha.mpr hact
        have heq (B : Mask d) :
            D8.change L p x (atTail L p x η a t) (ask x w hd e) B v =
              (P7.Matrix.ratio L p x t e.2.1 * matScale e.2.1) *
                unitChange L p x η (ask x w hd e) B v := by
          rw [change_cover, change_scale, change_initial, mul_assoc]
          rfl
        simp only [fixedRow, unitFixedRow, hi, hz, hact, hact', ↓reduceIte, mul_one,
          heq, ← mul_assoc, Finset.mul_sum]
        refine sum_congr rfl fun B _ => ?_
        ring
      · have hact' : ¬ Active L p x w hd (atTail L p x η a t) e := fun h => hact (ha.mp h)
        simp [fixedRow, unitFixedRow, hi, hz, hact, hact']
    · have hact : ¬ Active L p x w hd (P7.Matrix.env L p x η (P7.Matrix.initial L p x)) e :=
        fun h => hz h.2.1
      have hact' : ¬ Active L p x w hd (atTail L p x η a t) e := fun h => hact (ha.mp h)
      simp only [fixedRow, unitFixedRow, hi, hz, hact, hact', ↓reduceIte, mul_one,
        before_cover, P7.Matrix.before_scale L p x η t, before_initial L p x w η]
      ring

private lemma indexed_prod_list {α : Type} (l : List α) (f : α → ℂ) :
    (l.map f).prod = ∏ i : Fin l.length, f (l.get i) := by
  rw [← List.ofFn_getElem_eq_map, Fin.prod_ofFn]
  rfl

private lemma matScale_prod (rs : List RowD) :
    (rs.map matScale).prod = (2 : ℂ) ^ (P7.Matrix.darts x rs).length := by
  induction rs with
  | nil => simp [P7.Matrix.darts]
  | cons r rs ih =>
    by_cases hm : r.ch = .mat
    · simp only [List.map_cons, List.prod_cons, matScale, hm, ↓reduceIte,
        P7.Matrix.darts, List.filterMap_cons, List.length_cons, pow_succ', ih]
    · simp only [List.map_cons, List.prod_cons, matScale, hm, ↓reduceIte, one_mul,
        P7.Matrix.darts, List.filterMap_cons, ih]

theorem stoppedRows_scale (η : D6.Sample L p x) (a : D7.Cover L p x) (t : Tail L p x) (v : ℂ) :
    stoppedRows L p x w c hd (atTail L p x η a t) v =
      ((P7.matrixRows x c).map (P7.Matrix.ratio L p x t)).prod *
        (2 : ℂ) ^ (P7.Matrix.darts x (P7.matrixRows x c)).length *
          unitStoppedRows L p x w c hd η v := by
  classical
  have h1 : stoppedRows L p x w c hd (atTail L p x η a t) v =
      ∏ j : Occ x c,
        (fixedRow L p x w hd (atTail L p x η a t) ((ordered x c).get j) *
          if Active L p x w hd (atTail L p x η a t) ((ordered x c).get j) then
            ∑ B ∈ (roots L x (reader x w c hd j)).powerset,
              (stoppedProb L x (reader x w c hd j) (deliveries x w c) B : ℂ) *
                D8.change L p x (atTail L p x η a t) (reader x w c hd j) B v
          else 1) := by
    rw [prod_mul_distrib, stoppedRows, fixedProduct, activeReaders, prod_filter]
  have h2 : unitStoppedRows L p x w c hd η v =
      ∏ j : Occ x c,
        (unitFixedRow L p x w hd η ((ordered x c).get j) *
          if Active L p x w hd (P7.Matrix.env L p x η (P7.Matrix.initial L p x))
              ((ordered x c).get j) then
            ∑ B ∈ (roots L x (reader x w c hd j)).powerset,
              (stoppedProb L x (reader x w c hd j) (deliveries x w c) B : ℂ) *
                unitChange L p x η (reader x w c hd j) B v
          else 1) := by
    rw [prod_mul_distrib, unitStoppedRows, unitFixedProduct, activeReaders, prod_filter]
  rw [h1, h2]
  refine (prod_congr rfl fun j _ => entry_scale L p x w c hd η a t ((ordered x c).get j) v).trans ?_
  rw [prod_mul_distrib, prod_mul_distrib,
    ← indexed_prod_list (ordered x c) (fun e => P7.Matrix.ratio L p x t e.2.1),
    ← indexed_prod_list (ordered x c) (fun e => matScale e.2.1)]
  have hmap1 : ((ordered x c).map fun e => P7.Matrix.ratio L p x t e.2.1) =
      (P7.matrixRows x c).map (P7.Matrix.ratio L p x t) := by
    rw [P7.matrixRows, List.map_map]; rfl
  have hmap2 : ((ordered x c).map fun e => matScale e.2.1) =
      (P7.matrixRows x c).map matScale := by
    rw [P7.matrixRows, List.map_map]; rfl
  rw [hmap1, hmap2, matScale_prod x]
  rfl

end TailElim
end UnitRows

section Integrated
variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d) (w : Word d x.t)
local notation "L₀" => (plan hd Q ε h)
local notation "C₀" => (placements L₀ p x w)
local notation "S₀" => (Copies.signature hd Q ε h p x w)
local notation "W₀" => (Witness.wt (SCB25.permBare x.P w) (D0.base0 hd ε h)
  (SCB25.KBDTol.ρ (D0.tolerance hd ε h)))

open Classical in
/-- Exact `tailLaw` integration at arbitrary `v : ℂ` and `a : D7.Cover`:
the factor `2^(# matrix rows)` of the zero collision atom cancels the
denominator of `P7.Matrix.factor`, leaving the pure `{0, 1}` distinctness
indicator on matrix output darts and `unitStoppedRows` (independent of
`Tail`, `a`, and `occurrences` / `x.s`). -/
theorem averagedRows_eq (c : List (Part d x.t)) (hc : c ∈ C₀)
    (η : D6.Sample L₀ p x) (a : D7.Cover L₀ p x) (v : ℂ) :
    averagedRows p x w c hd Q ε h η a v =
      (if (P7.Matrix.darts x (P7.matrixRows x c)).Nodup then (1 : ℂ) else 0) *
        unitStoppedRows L₀ p x w c hd η v := by
  unfold averagedRows
  simp_rw [stoppedRows_scale L₀ p x w c hd η a _ v, mul_assoc]
  rw [integral_mul_const,
    P7.Matrix.integrate_ratio L₀ p x _ (P7.matrix_bound L₀ p x w hc),
    P7.Matrix.factor_eq L₀ p x]
  by_cases hn : (P7.Matrix.darts x (P7.matrixRows x c)).Nodup
  · rw [if_pos hn, if_pos hn, ← mul_assoc, one_div_mul_cancel (pow_ne_zero _ (by norm_num))]
  · rw [if_neg hn, if_neg hn, zero_mul, zero_mul]

/-- Choose one supported sparse mask per active reader on `unitStoppedRows`,
with no `Tail` sample and no `wV` factor. -/
theorem select_unit_mask (c : List (Part d x.t)) (η : D6.Sample L₀ p x) (v : ℂ) :
    ∃ B, (∀ j, Concrete x w c hd Q ε h j (B j)) ∧
      ‖unitStoppedRows L₀ p x w c hd η v‖ ≤ ‖unitProduct L₀ p x w c hd η v B‖ := by
  have hr : SCShort.ThDensOK (L₀).block.thDens := by
    obtain ⟨_,_,_,_,_,_,_,_,h1,h2,h3,h4,_⟩ := (P6.grid hd Q ε h p x).2.1
    exact ⟨h1,h2,h3,h4⟩
  let y₀ := P7.Matrix.env L₀ p x η (P7.Matrix.initial L₀ p x)
  have hmask (j : Occ x c) :
      ∃ B ∈ (roots L₀ x (reader x w c hd j)).powerset,
        stoppedProb L₀ x (reader x w c hd j) (deliveries x w c) B ≠ 0 ∧
        ‖∑ A ∈ (roots L₀ x (reader x w c hd j)).powerset,
          (stoppedProb L₀ x (reader x w c hd j) (deliveries x w c) A : ℂ) *
            unitChange L₀ p x η (reader x w c hd j) A v‖ ≤
        ‖unitChange L₀ p x η (reader x w c hd j) B v‖ := by
    obtain ⟨B, hB, hp, hm⟩ :=
      select_mask L₀ p x (reader x w c hd j) (deliveries x w c) hr y₀ v
    refine ⟨B, hB, hp, ?_⟩
    have hms : ‖matScale (reader x w c hd j).inc.1‖ ≠ 0 := by
      unfold matScale
      split <;> norm_num
    have hms_pos : 0 < ‖matScale (reader x w c hd j).inc.1‖ :=
      lt_of_le_of_ne (norm_nonneg _) hms.symm
    dsimp only [y₀] at hm
    simp_rw [change_initial L₀ p x η, mul_left_comm _ (matScale _), ← Finset.mul_sum,
      norm_mul] at hm
    exact le_of_mul_le_mul_left hm hms_pos
  choose B hB hp hm using hmask
  refine ⟨B, fun j => ⟨hB j, hp j, P8.sparse_stopped L₀ x (reader x w c hd j)
    (deliveries x w c) _ hd (P8.plan_decay hd Q ε h) hr (hp j)⟩, ?_⟩
  rw [unitStoppedRows, unitProduct, norm_mul, norm_mul, norm_prod, norm_prod]
  exact mul_le_mul_of_nonneg_left
    (prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun j _ => hm j)) (norm_nonneg _)

open Classical in
/-- `x.s`-independent bound on `averagedRows`: vanishes unless all matrix
output darts are pairwise distinct, and otherwise bounded by `unitProduct`
at one supported sparse mask per active reader. -/
theorem averagedRows_bound (c : List (Part d x.t)) (hc : c ∈ C₀)
    (η : D6.Sample L₀ p x) (a : D7.Cover L₀ p x) (v : ℂ) :
    ∃ B, (∀ j, Concrete x w c hd Q ε h j (B j)) ∧
      ‖averagedRows p x w c hd Q ε h η a v‖ ≤
        (if (P7.Matrix.darts x (P7.matrixRows x c)).Nodup then (1 : ℝ) else 0) *
          ‖unitProduct L₀ p x w c hd η v B‖ := by
  obtain ⟨B, hB, hm⟩ := select_unit_mask hd Q ε h p x w c η v
  refine ⟨B, hB, ?_⟩
  rw [averagedRows_eq hd Q ε h p x w c hc η a v, norm_mul]
  by_cases hn : (P7.Matrix.darts x (P7.matrixRows x c)).Nodup
  · simpa [hn] using hm
  · simp [hn]

open Classical in
/-- Required-coefficient bound with exact collision elimination (no `Tail`,
no `wV` factor, zero `x.s` dependence). -/
theorem pinned_of_coherent_nodup (hx : OK (L₀).K ε p x) (hw : x.P.live w)
    (η : D6.Sample L₀ p x) (a : D7.Cover L₀ p x) {u : U3}
    (hu : ∀ j, ‖u j‖ ≤ (L₀).K.ρu) {z : ℂ} (hz : ‖z‖ ≤ Real.exp (L₀).K.ν) (v : ℂ)
    (θ : Fin x.t → Fin m) (i : Fin (C₀).length)
    (hm : ∀ t, Coherent L₀ p x w ((C₀).get i) hd (atTail L₀ p x η a t)) :
    let l := (C₀).get i
    ∃ B, (∀ j, Concrete x w l hd Q ε h j (B j)) ∧
      ‖Fibre.raw hd Q ε h p x w η a u z v θ i / (W₀ (S₀ i) : ℂ)‖ ≤
        (if (P7.Matrix.darts x (P7.matrixRows x l)).Nodup then (1 : ℝ) else 0) *
          (reserve hd Q ε h p x w i * ((l.map (Outer.price L₀ p x w η.1)).prod *
            ‖unitProduct L₀ p x w l hd η v B‖)) := by
  dsimp only
  let l := (C₀).get i
  have hc : l ∈ C₀ := List.get_mem C₀ i
  obtain ⟨B, hB, havg⟩ := averagedRows_bound hd Q ε h p x w l hc η a v
  have ha : ‖mon (uGrade l) u * z ^ zGrade l / (W₀ (S₀ i) : ℂ)‖ ≤ reserve hd Q ε h p x w i :=
    Copies.occurrence hd ε h Q p x w hx (x.P.sdl_bareLive_of_live w hw) hu hz i
  have hres : 0 ≤ reserve hd Q ε h p x w i := (norm_nonneg _).trans ha
  have hout : ‖outer L₀ p x w l η a‖ ≤ (l.map (Outer.price L₀ p x w η.1)).prod :=
    Outer.bound L₀ p x w (Outer.eps_pos hd Q ε h p x)
      (atTail L₀ p x η a (P8.basePoint L₀ p x).2.2.2) l
  have hsc := Copies.scalar_bound Q L₀ p x.P w hd θ l
  refine ⟨B, hB, ?_⟩
  rw [Fibre.raw, mul_div_right_comm, norm_mul]
  refine (mul_le_of_le_one_right (norm_nonneg _) hsc).trans ?_
  rw [core_eq p x w hd Q ε h hx hw η a u z v i hm, mul_div_right_comm, norm_mul, norm_mul]
  refine (mul_le_mul ha (mul_le_mul hout havg (norm_nonneg _)
    ((norm_nonneg _).trans hout)) (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hres).trans ?_
  apply le_of_eq
  dsimp only [l]
  ring

open Classical in
/-- Unconditional `quiet` (directional, non-emitting) bound with exact
collision elimination: needs neither `P7.MassAgreement` nor `Tail`. -/
theorem quiet_nodup (hx : OK (L₀).K ε p x) (hw : x.P.live w)
    (η : D6.Sample L₀ p x) (a : D7.Cover L₀ p x) {u : U3}
    (hu : ∀ j, ‖u j‖ ≤ (L₀).K.ρu) {z : ℂ} (hz : ‖z‖ ≤ Real.exp (L₀).K.ν) (v : ℂ)
    (θ : Fin x.t → Fin m) (i : Fin (C₀).length) (hq : Fibre.quiet x ((C₀).get i)) :
    let l := (C₀).get i
    ∃ B, (∀ j, Concrete x w l hd Q ε h j (B j)) ∧
      ‖Fibre.raw hd Q ε h p x w η a u z v θ i / (W₀ (S₀ i) : ℂ)‖ ≤
        (if (P7.Matrix.darts x (P7.matrixRows x l)).Nodup then (1 : ℝ) else 0) *
          (reserve hd Q ε h p x w i * ((l.map (Outer.price L₀ p x w η.1)).prod *
            ‖unitProduct L₀ p x w l hd η v B‖)) :=
  pinned_of_coherent_nodup hd Q ε h p x w hx hw η a hu hz v θ i
    (fun _ => Fibre.consistent p x w _ L₀ hd hq _)

end Integrated

end CritFPTAS.CA1V2J.P16.altAgy
end
