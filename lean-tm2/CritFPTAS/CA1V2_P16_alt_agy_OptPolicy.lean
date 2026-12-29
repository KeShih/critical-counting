import CritFPTAS.CA1V2_P16_alt_agy_OptPred
import CritFPTAS.CA1V2_P16K_P3

/-!
# CA-1 v2, P16 (`altAgy`). Zero-Drift Predictor `rPred`, Exact Discrepancy, and 4-Way Partition

Builds on `CA1V2_P16_alt_agy_OptPred` to establish:

1. **Multiplier factorization & prefix-locality (`rawExactNoMul`, `rawExact_eq_slotMul_mul_noMul`,
   `rawExactNoMul_congr`, `validR2NoL3_pred_iff`)**:
   On any single-part predictable `.D` placement `[I]` from `P21.Occurrence.isolated L₀ p x`,
   `rawExact [I] = SCB25.slotMul d (rawSlot (letterAt w j)) I.recd.base.tslot * rawExactNoMul I`,
   where `rawExactNoMul I` depends ONLY on slots `< j` and `D6.observed x L₀ p η`.
2. **Zero-drift predictor (`emptyPredPlaced`, `rPred`, `linear_rPred_eq`)**:
   `P16.linear (rPred (Score.view η) a u z v) w = (∑ xI ∈ emptyPredPlaced w, rawExact [xI.2]).re`
   identically (zero drift, zero sample-view error).
3. **Exact permanent-collision discrepancy & 4-way partition of `CutOptComp`
   (`predOptComps`, `n16EOptComps`, `u4EOptComps`, `shortOrMultiOptComps`,
   `optComp_sum_partition`, `predOptComps_sub_linear_rPred`)**:
   - Bijects `predOptComps` with `(emptyPredPlaced w).filter (D4.obstacles ...)` via
     `P21.Gap.factor_fits` + `W2Blocks.empty_grouped_unique` + `Transport.internal`.
   - Proves `(∑ γ ∈ predOptComps, cutOptW γ).re - P16.linear (rPred ...) w =
     -(∑ xI ∈ (emptyPredPlaced w).filter (¬ D4.obstacles ...), rawExact [xI.2]).re`.
   - Partitions `∑ γ : CutOptComp, cutOptW γ` into four disjoint buckets.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.altAgy

open Finset MeasureTheory AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words D4 P21 P16
open AH.N.RD8S (slotL)
open CritFPTAS.CA1V2J.P16.altAgy.W2

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

/-! ## 1. `ValidR2NoL3` invariance and `rawExactNoMul` multiplier factorization -/

section RawExactNoMul
variable {d m : ℕ}

/-- When every row of `I.recd` has `q.1.tgt = none`, `D4.filterPair` is vacuously true on `[I]`,
hence `ValidR2NoL3` on `[I]` is completely independent of the word `w`. -/
lemma validR2NoL3_pred_iff (L : Plan d) (x : Instc d) (w w' : Word d x.t) (I : Part d x.t)
    (htgt : ∀ q ∈ D4.rows I.recd, q.1.tgt = none) :
    SC.KID.ValidR2NoL3 L.block (D4.placed [I]) (D4.filterPair L x w) univ ↔
      SC.KID.ValidR2NoL3 L.block (D4.placed [I]) (D4.filterPair L x w') univ := by
  have hfp : ∀ (u : Word d x.t) (a b : Fin [I].length),
      D4.filterPair L x u (D4.placed [I] a) (D4.placed [I] b) := fun u a b q hq h => by
    have ha : a = ⟨0, by simp⟩ := Fin.ext (Nat.lt_one_iff.mp a.isLt)
    subst ha
    change q ∈ D4.rows I.recd at hq
    rw [htgt q hq] at h
    cases h
  constructor <;>
    rintro ⟨h1, h2, h3, h4, _, h6, h7, h8, h9, h10, h11, h12⟩ <;>
    exact ⟨h1, h2, h3, h4, fun a _ b _ _ => hfp _ a b, h6, h7, h8, h9, h10, h11, h12⟩

/-- Row factor with the directional `.fore` slot multiplier stripped (retaining `.stop`
multipliers, which depend only on strictly earlier slots `< tmark`). -/
def unitFixedRowNoForeMul (L : Plan d) (p : Par) (x : Instc d) (w : Word d x.t)
    (_hd : 2 ≤ d) (η : D6.Sample L p x) (I : IRec2 d) (q : D4.Inc d) : ℂ :=
  match D6.index x I q with
  | none => 0
  | some idx =>
    (if q.1.ch = .fore then (1 : ℂ) else D8.multiplier x w q) *
      altAgy.unitBefore L p x w η I q.1 idx

/-- Exact single-part predictable weight with the terminal `.fore` `slotMul` factored out. -/
def rawExactNoMul (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
    (p : Par) (x : Instc d) (w : Word d x.t)
    (η : D6.Sample (plan hd Q ε h) p x) (a : D7.Cover (plan hd Q ε h) p x)
    (u : U3) (z : ℂ) (I : Part d x.t) : ℂ :=
  let L₀ := plan hd Q ε h
  let y := Readers.atTail L₀ p x η a (P8.basePoint L₀ p x).2.2.2
  mon (D8.uGrade [I]) u * z ^ D8.zGrade [I] *
    (D9.replay L₀ p x w y true I *
      D8.coverFactor L₀ p x w y I *
      ((D4.rows I.recd).map fun q => unitFixedRowNoForeMul L₀ p x w hd η I.recd q).prod) *
    ∏ k : Fin x.t, Copies.fixed Q (ReplayScale.owners L₀ p [I] k)

private lemma darts_nil_of_pred (x : Instc d) (I : Part d x.t)
    (hpred : ∀ q ∈ D4.rows I.recd, isPredRow q) :
    P7.Matrix.darts x (P7.matrixRows x [I]) = [] := by
  unfold P7.Matrix.darts P7.matrixRows P7.ordered
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_map,
    Function.comp_def, List.filterMap_eq_nil_iff]
  intro r hr
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hr
  have hnm : q.1.ch ≠ .mat := isPredRow_no_mat (hpred q hq)
  simp [hnm]

private lemma list_prod_fin_eq' {α : Type*} (l : List α) (f : α → ℂ) :
    (∏ j : Fin l.length, f (l.get j)) = (l.map f).prod := by
  rw [← List.ofFn_getElem_eq_map, Fin.prod_ofFn]
  rfl

/-- Exact factorization `rawExact [I] = slotMul * rawExactNoMul I` on any single-part predictable
`.D` placement from `finals L₀ p x ∅`. -/
theorem rawExact_eq_slotMul_mul_noMul (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
    (p : Par) (x : Instc d) (hr : 1 ≤ p.R) (w : Word d x.t)
    (η : D6.Sample (plan hd Q ε h) p x) (a : D7.Cover (plan hd Q ε h) p x)
    (u : U3) (z v : ℂ) (θ : Fin x.t → Fin m)
    {idx : P21.Path.Index d x.t} (hidx : idx ∈ P21.Path.indices (plan hd Q ε h) p x ∅)
    {I : Part d x.t} (hsp : [I] ∈ split (plan hd Q ε h) p x (P21.Path.replayAt (plan hd Q ε h) p x ∅ idx))
    (hdec : [I] ∈ D4.decorate (plan hd Q ε h) p x w [I.hist])
    (hpred : isPredPart (plan hd Q ε h) p x I)
    (hj : I.recd.base.tmark < x.t) :
    rawExact hd Q ε h p x w η a u z v θ [I] =
      SCB25.slotMul d (rawSlot (letterAt w ⟨I.recd.base.tmark, hj⟩)) I.recd.base.tslot *
        rawExactNoMul hd Q ε h p x w η a u z I := by
  classical
  let L₀ := plan hd Q ε h
  have hg : 2 ≤ L₀.block.g := le_trans (by decide : 2 ≤ 6) (le_max_left _ _)
  obtain ⟨b, v0, j, front, q_back, _, _, _, _, _, _, _, hItmark, _, hIrows, hfront, hqb, _⟩ :=
    pred_part_structure hd L₀ p x hr hg w hidx hsp hdec hpred
  have hopt : isOpt L₀ p x [I] := fun J hJ => (List.mem_singleton.mp hJ) ▸ hpred.1
  have hsc := copies_scalar_of_isOpt Q L₀ p x w θ hopt
  have hdarts : P7.Matrix.darts x (P7.matrixRows x [I]) = [] := darts_nil_of_pred x I hpred.2
  have hout : Readers.outer L₀ p x w [I] η a =
      D9.replay L₀ p x w (Readers.atTail L₀ p x η a (P8.basePoint L₀ p x).2.2.2) true I *
        D8.coverFactor L₀ p x w (Readers.atTail L₀ p x η a (P8.basePoint L₀ p x).2.2.2) I := by
    unfold Readers.outer
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    rw [replay_empty_classD_const hd L₀ p x hr hg hidx hsp hpred.1.1 w _]
  have hact_empty : P7.activeReaders L₀ p x w [I] hd
      (P7.Matrix.env L₀ p x η (P7.Matrix.initial L₀ p x)) = ∅ := by
    refine eq_empty_of_forall_notMem fun k hk => ?_
    have hact := (mem_filter.mp hk).2
    have hmem := List.get_mem (P7.ordered x [I]) k
    unfold P7.ordered at hmem
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_map] at hmem
    obtain ⟨q, hq, hqeq⟩ := hmem
    have hqz : ((P7.ordered x [I]).get k).2.1.term = .z4 := hact.2.1
    have hqz' : q.1.term = .z4 :=
      (congrArg (fun p : P7.Entry d => p.2.1.term) hqeq).trans hqz
    exact hpred.1.2.2.2 q hq hqz'
  have hus : altAgy.unitStoppedRows L₀ p x w [I] hd η v =
      SCB25.slotMul d (rawSlot (letterAt w ⟨I.recd.base.tmark, hj⟩)) I.recd.base.tslot *
        ((D4.rows I.recd).map fun q => unitFixedRowNoForeMul L₀ p x w hd η I.recd q).prod := by
    unfold altAgy.unitStoppedRows altAgy.unitFixedProduct
    rw [hact_empty, prod_empty, mul_one, list_prod_fin_eq']
    have hord : P7.ordered x [I] = (D4.rows I.recd).map (I.recd, ·) := by
      simp [P7.ordered]
    rw [hord, List.map_map, hIrows, List.map_append, List.map_append, List.prod_append,
      List.prod_append, List.map_singleton, List.map_singleton, List.prod_singleton,
      List.prod_singleton]
    have hfront_eq : (front.map ((altAgy.unitFixedRow L₀ p x w hd η) ∘ (I.recd, ·))).prod =
        (front.map fun q => unitFixedRowNoForeMul L₀ p x w hd η I.recd q).prod := by
      refine congrArg List.prod (List.map_congr_left fun q hq => ?_)
      obtain ⟨hch, hterm, _, _, _, _⟩ := hfront q hq
      have hne_z4 : q.1.term ≠ .z4 := by rw [hterm]; decide
      have hne_fore : q.1.ch ≠ .fore := by rw [hch]; decide
      unfold Function.comp altAgy.unitFixedRow unitFixedRowNoForeMul
      cases hi : D6.index x I.recd q with
      | none => rfl
      | some idx' => simp [hne_z4, hne_fore]
    have hqb_eq : altAgy.unitFixedRow L₀ p x w hd η (I.recd, q_back) =
        SCB25.slotMul d (rawSlot (letterAt w ⟨I.recd.base.tmark, hj⟩)) I.recd.base.tslot *
          unitFixedRowNoForeMul L₀ p x w hd η I.recd q_back := by
      obtain ⟨hch, hterm, hnm, _, hpos, hslot⟩ := hqb
      have hne_z4 : q_back.1.term ≠ .z4 := by
        rcases hterm with ht | ⟨_, _, ht⟩ <;> rw [ht] <;> simp
      have hmul := multiplier_eq_slotMul x w q_back ⟨I.recd.base.tmark, hj⟩ I.recd.base.tslot
        hnm (hpos.trans hItmark.symm) hslot
      unfold altAgy.unitFixedRow unitFixedRowNoForeMul
      cases hi : D6.index x I.recd q_back with
      | none => simp
      | some idx' => simp [hne_z4, hch, hmul]
    rw [hfront_eq]
    dsimp only [Function.comp]
    rw [hqb_eq]
    ring
  unfold rawExact rawExactNoMul
  rw [hsc, hdarts, if_pos List.nodup_nil, one_mul, hout, hus]
  ring

private lemma index_inr_eq (x : Instc d) (I : IRec2 d) (q : D4.Inc d)
    (i : ℕ) (hi : i < x.t) (s : Fin d)
    (hnm : q.2.nm = none) (hpos : q.1.pos = i) (hslot : q.1.slot = some s.val) :
    D6.index x I q = some (.inr (⟨i, Nat.lt_succ_of_lt hi⟩, s)) := by
  unfold D6.index D6.atFin
  rw [hslot, hnm, hpos]
  simp [Nat.lt_succ_of_lt hi, s.isLt]

/-- Prefix- and view-locality of `rawExactNoMul`: depends ONLY on slots `< I.recd.base.tmark`
and `D6.observed x L₀ p η`. -/
theorem rawExactNoMul_congr (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
    (p : Par) (x : Instc d) (hr : 1 ≤ p.R) {w w' : Word d x.t}
    {η η' : D6.Sample (plan hd Q ε h) p x} (a : D7.Cover (plan hd Q ε h) p x)
    (u : U3) (z : ℂ)
    {idx : P21.Path.Index d x.t} (hidx : idx ∈ P21.Path.indices (plan hd Q ε h) p x ∅)
    {I : Part d x.t} (hsp : [I] ∈ split (plan hd Q ε h) p x (P21.Path.replayAt (plan hd Q ε h) p x ∅ idx))
    (hdec : [I] ∈ D4.decorate (plan hd Q ε h) p x w [I.hist])
    (hpred : isPredPart (plan hd Q ε h) p x I)
    (hslots : ∀ k : Fin x.t, k.val < I.recd.base.tmark → slotL (letterAt w k) = slotL (letterAt w' k))
    (hobs : D6.observed x (plan hd Q ε h) p η = D6.observed x (plan hd Q ε h) p η') :
    rawExactNoMul hd Q ε h p x w η a u z I =
      rawExactNoMul hd Q ε h p x w' η' a u z I := by
  let L₀ := plan hd Q ε h
  have hg : 2 ≤ L₀.block.g := le_trans (by decide : 2 ≤ 6) (le_max_left _ _)
  obtain ⟨b, v0, j, front, q_back, _, _, _, _, hterm_I, hj0, hjt, hItmark, hpw, hIrows, hfront,
    hqb, _⟩ := pred_part_structure hd L₀ p x hr hg w hidx hsp hdec hpred
  have hv : ∀ m ≤ j, SCB25.bareVtx x.P w m = SCB25.bareVtx x.P w' m :=
    bareVtx_congr_of_slots x.P hjt.le fun k hk => hslots k (hItmark.symm ▸ hk)
  have hstr_le : ∀ i ∈ I.recd.base.strPiv, i ≤ I.recd.base.tmark := fun i hi => by
    have hlt : i < j := (List.pairwise_append.mp hpw).2.2 i hi j List.mem_cons_self
    omega
  have hfore_pos : ∀ q ∈ D4.rows I.recd, q.1.ch = .fore → q.1.pos = I.recd.base.tmark := by
    intro q hq hch
    rw [hIrows] at hq
    rcases List.mem_append.mp hq with hf | hb
    · rw [(hfront q hf).1] at hch; cases hch
    · rcases List.mem_singleton.mp hb with rfl
      exact hqb.2.2.2.2.1.trans hItmark.symm
  have hcov := (coverFactor_pred_congr hd Q ε h p x
    (y := Readers.atTail L₀ p x η a (P8.basePoint L₀ p x).2.2.2)
    (y' := Readers.atTail L₀ p x η' a (P8.basePoint L₀ p x).2.2.2)
    hpred rfl ⟨v0, hterm_I⟩ hstr_le hfore_pos
    (fun m hm => hv m (hItmark ▸ hm))).2
  have hrep : D9.replay L₀ p x w (Readers.atTail L₀ p x η a (P8.basePoint L₀ p x).2.2.2) true I =
      D9.replay L₀ p x w' (Readers.atTail L₀ p x η' a (P8.basePoint L₀ p x).2.2.2) true I := rfl
  have hrows_eq : ((D4.rows I.recd).map fun q => unitFixedRowNoForeMul L₀ p x w hd η I.recd q).prod =
      ((D4.rows I.recd).map fun q => unitFixedRowNoForeMul L₀ p x w' hd η' I.recd q).prod := by
    rw [hIrows, List.map_append, List.map_append, List.prod_append, List.prod_append,
      List.map_singleton, List.map_singleton, List.prod_singleton, List.prod_singleton]
    congr 1
    · refine congrArg List.prod (List.map_congr_left fun q hq => ?_)
      obtain ⟨hch, hterm, hnm, _, hpos_mem, hi, hslot⟩ := hfront q hq
      have hq_lt_j : q.1.pos < j :=
        (List.pairwise_append.mp hpw).2.2 q.1.pos hpos_mem j List.mem_cons_self
      -- Find the successor in `strPiv.zip (strPiv.tail ++ [tmark])` to bound `stopGap`
      have hgap_le : q.1.pos + D5.stopGap I.recd.base q.1.pos ≤ j := by
        have hex : ∃ b', (q.1.pos, b') ∈ I.recd.base.strPiv.zip
            (I.recd.base.strPiv.tail ++ [I.recd.base.tmark]) := by
          obtain ⟨k, hk, hk_eq⟩ := List.getElem_of_mem hpos_mem
          have hlen_r : (I.recd.base.strPiv.tail ++ [I.recd.base.tmark]).length =
              I.recd.base.strPiv.length := by
            cases hs : I.recd.base.strPiv with
            | nil => rw [hs] at hpos_mem; cases hpos_mem
            | cons _ _ => simp
          have hk_zip : k < (I.recd.base.strPiv.zip
              (I.recd.base.strPiv.tail ++ [I.recd.base.tmark])).length := by
            rw [List.length_zip, hlen_r, min_self]; exact hk
          refine ⟨(I.recd.base.strPiv.tail ++ [I.recd.base.tmark])[k]'(by omega), ?_⟩
          have hmem := List.getElem_mem hk_zip
          rwa [List.getElem_zip, hk_eq] at hmem
        obtain ⟨b', hb'⟩ := hex
        have hsg := stopGap_of_pairwise (hItmark.symm ▸ hpw) hb'
        omega
      set s_q := slotL (letterAt w ⟨q.1.pos, hi⟩)
      have hind := index_inr_eq x I.recd q q.1.pos hi s_q hnm rfl hslot
      have hmul_eq : D8.multiplier x w q = D8.multiplier x w' q := by
        have hsl_q : slotL (letterAt w ⟨q.1.pos, hi⟩) = slotL (letterAt w' ⟨q.1.pos, hi⟩) :=
          hslots ⟨q.1.pos, hi⟩ (hItmark.symm ▸ hq_lt_j)
        have hsc : slotChron w q.1.pos = slotChron w' q.1.pos := by
          unfold slotChron
          rw [dif_pos hi, dif_pos hi]
          exact congrArg some hsl_q
        unfold D8.multiplier D8.successor
        rw [hsc]
      have hub_eq := stop_static_pred_congr hd Q ε h p x I.recd q.1 ⟨q.1.pos, Nat.lt_succ_of_lt hi⟩
        s_q j hch hterm rfl hgap_le hv hobs
      unfold unitFixedRowNoForeMul
      rw [hind]
      dsimp only
      rw [hmul_eq]
      exact congrArg _ hub_eq
    · obtain ⟨hch, hterm, hnm, _, hpos, hslot⟩ := hqb
      set s := I.recd.base.tslot
      have hind := index_inr_eq x I.recd q_back j hjt s hnm hpos hslot
      have hfore := fore_dir_pred_congr hd Q ε h p x ⟨j, Nat.lt_succ_of_lt hjt⟩ s hv hobs
      have hspin : η.1 = η'.1 := congrArg D6.Draw.spin hobs
      have hvac : D8.vacancy L₀ p x w (P7.Matrix.env L₀ p x η (P7.Matrix.initial L₀ p x)) q_back.1.pos =
          D8.vacancy L₀ p x w' (P7.Matrix.env L₀ p x η' (P7.Matrix.initial L₀ p x)) q_back.1.pos := by
        unfold D8.vacancy
        change ((1 - spinV η.1 (SCB25.bareVtx x.P w q_back.1.pos) : ℝ) : ℂ) =
          ((1 - spinV η'.1 (SCB25.bareVtx x.P w' q_back.1.pos) : ℝ) : ℂ)
        rw [hspin, hpos, hv j le_rfl]
      unfold unitFixedRowNoForeMul altAgy.unitBefore
      rw [hind]
      dsimp only
      rw [if_pos hch, if_pos hch, one_mul, one_mul, hch]
      dsimp only
      rw [hvac]
      rcases hterm with ht | ⟨r, _, ht⟩
      · rw [ht]; exact congrArg _ (congrArg Complex.ofReal hfore.1)
      · rw [ht]; exact congrArg _ (congrArg Complex.ofReal (hfore.2 r))
  unfold rawExactNoMul
  dsimp only
  rw [hrep, hcov, hrows_eq]

end RawExactNoMul

/-! ## 2. Zero-drift predictor `rPred` on `emptyPredPlaced` -/

section Predictor
variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d)
local notation "L₀" => (plan hd Q ε h)

/-- All single-part predictable `.D` placements on the obstacle-free universe
`P21.Occurrence.isolated L₀ p x` compatible with `w` apart from `D4.obstacles (permanents x.P w)`. -/
def emptyPredPlaced (w : Word d x.t) : Finset (P21.Path.Index d x.t × Part d x.t) := by
  classical
  exact (P21.Occurrence.isolated L₀ p x).toFinset.filter fun z =>
    isPredPart L₀ p x z.2 ∧
    [z.2] ∈ D4.decorate L₀ p x w [z.2.hist] ∧
    WF4 (L₀).block x.t z.2.recd ∧
    SelfNarrow (D4.placed [z.2]) univ ∧
    SC.KID.ValidR2NoL3 (L₀).block (D4.placed [z.2]) (D4.filterPair L₀ x w) univ

lemma emptyPredPlaced_tmark_lt (hr : 1 ≤ p.R) (w : Word d x.t)
    {xI : P21.Path.Index d x.t × Part d x.t} (hxI : xI ∈ emptyPredPlaced hd Q ε h p x w) :
    xI.2.recd.base.tmark < x.t := by
  classical
  have hg : 2 ≤ (L₀).block.g := le_trans (by decide : 2 ≤ 6) (le_max_left _ _)
  obtain ⟨hiso, hpred, hdec, _, _, _⟩ := mem_filter.mp hxI
  obtain ⟨hidx, hsp⟩ := (P21.Occurrence.isolated_mem L₀ p x).mp (List.mem_toFinset.mp hiso)
  obtain ⟨_, _, j, _, _, _, _, _, _, _, _, hjt, hItmark, _, _, _, _, _⟩ :=
    pred_part_structure hd L₀ p x hr hg w hidx hsp hdec hpred
  exact hItmark ▸ hjt

/-- Membership in `emptyPredPlaced w` for a part with `tmark = j` depends ONLY on slots `< j`. -/
theorem emptyPredPlaced_prefix_iff (hr : 1 ≤ p.R) {w w' : Word d x.t}
    (xI : P21.Path.Index d x.t × Part d x.t)
    (hslots : ∀ k : Fin x.t, k.val < xI.2.recd.base.tmark →
      slotL (letterAt w k) = slotL (letterAt w' k)) :
    xI ∈ emptyPredPlaced hd Q ε h p x w ↔ xI ∈ emptyPredPlaced hd Q ε h p x w' := by
  classical
  have hg : 2 ≤ (L₀).block.g := le_trans (by decide : 2 ≤ 6) (le_max_left _ _)
  have himp : ∀ (w₁ w₂ : Word d x.t),
      (∀ k : Fin x.t, k.val < xI.2.recd.base.tmark → slotL (letterAt w₁ k) = slotL (letterAt w₂ k)) →
      xI ∈ emptyPredPlaced hd Q ε h p x w₁ → xI ∈ emptyPredPlaced hd Q ε h p x w₂ := by
    intro w₁ w₂ hsl hmem
    obtain ⟨hiso, hpred, hdec, hwf, hsn, hval⟩ := mem_filter.mp hmem
    obtain ⟨hidx, hsp⟩ := (P21.Occurrence.isolated_mem L₀ p x).mp (List.mem_toFinset.mp hiso)
    obtain ⟨_, _, _, front, q_back, _, _, _, _, _, _, _, _, _, hIrows, hfront, hqb, _⟩ :=
      pred_part_structure hd L₀ p x hr hg w₁ hidx hsp hdec hpred
    have htgt : ∀ q ∈ D4.rows xI.2.recd, q.1.tgt = none := by
      intro q hq
      rw [hIrows] at hq
      rcases List.mem_append.mp hq with hf | hb
      · exact (hfront q hf).2.2.2.1
      · rcases List.mem_singleton.mp hb with rfl; exact hqb.2.2.2.1
    refine mem_filter.mpr ⟨hiso, hpred,
      (pred_decorate_single_iff hd L₀ p x hr hg hidx hsp hpred hsl).mp hdec,
      hwf, hsn, (validR2NoL3_pred_iff L₀ x w₁ w₂ xI.2 htgt).mp hval⟩
  exact ⟨himp w w' hslots, himp w' w fun k hk => (hslots k hk).symm⟩

/-- **The zero-drift issuing-time predictable policy `rPred`**: at prefix `l` (of length `j`) and
slot `s`, sums `rawExactNoMul` over all `xI ∈ emptyPredPlaced (Predict.history l)` with
`tmark = l.length` and `tslot = s`, evaluated at `Predict.reference q`. -/
def rPred : Predict.Input hd Q ε h p x :=
  fun q a u z _v l s => by
    classical
    let wPref := Predict.history hd x.t (l.map rawSlot)
    let ηRef := Predict.reference hd Q ε h p x q
    exact ∑ xI ∈ (emptyPredPlaced hd Q ε h p x wPref).filter
        (fun xI => xI.2.recd.base.tmark = l.length ∧ xI.2.recd.base.tslot = s),
      rawExactNoMul hd Q ε h p x wPref ηRef a u z xI.2

/-- **Exact zero-drift identity**: for EVERY word `w`, sample `η`, cover `a`, and `(u, z, v, θ)`,
`P16.linear (rPred (Score.view η) a u z v) w` equals the exact real part of the sum of `rawExact`
over `emptyPredPlaced w`. -/
theorem linear_rPred_eq (hr : 1 ≤ p.R) (w : Word d x.t)
    (η : D6.Sample L₀ p x) (a : D7.Cover L₀ p x) (u : U3) (z v : ℂ) (θ : Fin x.t → Fin m) :
    P16.linear (rPred hd Q ε h p x (Score.view hd Q ε h p x η) a u z v) w =
      (∑ xI ∈ emptyPredPlaced hd Q ε h p x w,
        rawExact hd Q ε h p x w η a u z v θ [xI.2]).re := by
  classical
  rw [linear_eq_sum_slotMul]
  have hstep : ∀ j : Fin x.t,
      ∑ s : Fin d,
        SCB25.slotMul d (rawSlot (letterAt w j)) s *
          rPred hd Q ε h p x (Score.view hd Q ε h p x η) a u z v ((wordToList w).take j.val) s =
      ∑ s : Fin d,
        ∑ xI ∈ (emptyPredPlaced hd Q ε h p x w).filter
            (fun xI => xI.2.recd.base.tmark = j.val ∧ xI.2.recd.base.tslot = s),
          rawExact hd Q ε h p x w η a u z v θ [xI.2] := by
    intro j
    have hlen : ((wordToList w).take j.val).length = j.val := by
      rw [List.length_take, wordToList_length, min_eq_left j.isLt.le]
    set wPref := Predict.history hd x.t (((wordToList w).take j.val).map rawSlot)
    set ηRef := Predict.reference hd Q ε h p x (Score.view hd Q ε h p x η)
    have hsl : ∀ k : Fin x.t, k.val < j.val → slotL (letterAt wPref k) = slotL (letterAt w k) :=
      fun k hk => history_slotL_eq hd w j.val j.isLt.le k hk
    have hobs : D6.observed x L₀ p ηRef = D6.observed x L₀ p η :=
      observed_reference_view hd Q ε h p x η
    refine sum_congr rfl fun s _ => ?_
    unfold rPred
    dsimp only
    rw [Finset.mul_sum]
    refine Finset.sum_congr ?_ ?_
    · ext xI
      simp only [mem_filter, hlen]
      constructor
      · rintro ⟨hmem, htm, hts⟩
        have hmem' := (emptyPredPlaced_prefix_iff hd Q ε h p x hr xI
          (fun k hk => hsl k (htm ▸ hk))).mp hmem
        exact ⟨hmem', htm, hts⟩
      · rintro ⟨hmem, htm, hts⟩
        have hmem' := (emptyPredPlaced_prefix_iff hd Q ε h p x hr xI
          (fun k hk => hsl k (htm ▸ hk))).mpr hmem
        exact ⟨hmem', htm, hts⟩
    · intro xI hxI
      obtain ⟨hmem_w, htm, hts⟩ := mem_filter.mp hxI
      have hmem_pref := (emptyPredPlaced_prefix_iff hd Q ε h p x hr xI
        (fun k hk => hsl k (htm ▸ hk))).mpr hmem_w
      obtain ⟨hiso, hpred, hdec_pref, _, _, _⟩ := mem_filter.mp hmem_pref
      obtain ⟨hidx, hsp⟩ := (P21.Occurrence.isolated_mem L₀ p x).mp (List.mem_toFinset.mp hiso)
      have hdec_w := (mem_filter.mp hmem_w).2.2.1
      have hnoMul := rawExactNoMul_congr hd Q ε h p x hr a u z hidx hsp hdec_pref hpred
        (fun k hk => hsl k (htm ▸ hk)) hobs
      have hj_lt : xI.2.recd.base.tmark < x.t := htm ▸ j.isLt
      have hmul_eq := rawExact_eq_slotMul_mul_noMul hd Q ε h p x hr w η a u z v θ hidx hsp
        hdec_w hpred hj_lt
      have hfin_eq : (⟨xI.2.recd.base.tmark, hj_lt⟩ : Fin x.t) = j := Fin.ext htm
      rw [hnoMul, hmul_eq, hfin_eq, hts]
  have hre : (∑ j : Fin x.t,
      (∑ s : Fin d, SCB25.slotMul d (rawSlot (letterAt w j)) s *
        rPred hd Q ε h p x (Score.view hd Q ε h p x η) a u z v ((wordToList w).take j.val) s).re) =
      (∑ j : Fin x.t, ∑ s : Fin d,
        ∑ xI ∈ (emptyPredPlaced hd Q ε h p x w).filter
            (fun xI => xI.2.recd.base.tmark = j.val ∧ xI.2.recd.base.tslot = s),
          rawExact hd Q ε h p x w η a u z v θ [xI.2]).re := by
    rw [Complex.re_sum]
    exact sum_congr rfl fun j _ => congrArg Complex.re (hstep j)
  rw [hre]
  congr 1
  by_cases ht0 : x.t = 0
  · have hemp : emptyPredPlaced hd Q ε h p x w = ∅ := by
      refine eq_empty_of_forall_notMem fun xI hxI => ?_
      have := emptyPredPlaced_tmark_lt hd Q ε h p x hr w hxI
      omega
    rw [hemp, sum_empty]
    exact Finset.sum_eq_zero fun j _ => Fin.elim0 (ht0 ▸ j)
  · have htpos : 0 < x.t := Nat.pos_of_ne_zero ht0
    rw [← Finset.sum_product']
    symm
    let g : P21.Path.Index d x.t × Part d x.t → Fin x.t × Fin d := fun xI =>
      (if hj : xI.2.recd.base.tmark < x.t then ⟨xI.2.recd.base.tmark, hj⟩ else ⟨0, htpos⟩,
        xI.2.recd.base.tslot)
    have hfib := Finset.sum_fiberwise_of_maps_to (s := emptyPredPlaced hd Q ε h p x w)
      (t := (univ : Finset (Fin x.t)) ×ˢ (univ : Finset (Fin d)))
      (g := g) (f := fun xI => rawExact hd Q ε h p x w η a u z v θ [xI.2])
      (fun _ _ => mem_product.mpr ⟨mem_univ _, mem_univ _⟩)
    rw [← hfib]
    refine Finset.sum_congr rfl fun js _ => ?_
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext xI
    simp only [mem_filter]
    constructor
    · rintro ⟨hxI, hgx⟩
      have hlt := emptyPredPlaced_tmark_lt hd Q ε h p x hr w hxI
      have h1 : (⟨xI.2.recd.base.tmark, hlt⟩ : Fin x.t) = js.1 := by
        have := congrArg Prod.fst hgx
        simpa [g, hlt] using this
      have h2 : xI.2.recd.base.tslot = js.2 := congrArg Prod.snd hgx
      exact ⟨hxI, congrArg Fin.val h1, h2⟩
    · rintro ⟨hxI, htm, hts⟩
      have hlt := emptyPredPlaced_tmark_lt hd Q ε h p x hr w hxI
      refine ⟨hxI, Prod.ext ?_ hts⟩
      simp only [g, hlt, ↓reduceDIte]
      exact Fin.ext htm

end Predictor

/-! ## 3. 4-Way Partition of `CutOptComp` and Exact Permanent-Collision Discrepancy -/

section PartitionAndDiscrepancy
variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d) (w : Word d x.t)
local notation "L₀" => (plan hd Q ε h)

/-- Bucket 1: single-part predictable optional components (`isPredPart`). -/
def predOptComps : Finset (CutOptComp hd Q ε h p x w) := by
  classical
  exact univ.filter fun γ =>
    γ.1.1.2.length = 1 ∧ ∀ I ∈ γ.1.1.2, isPredPart L₀ p x I

/-- Bucket 2: single-part optional components with no short or `.u4E` rows and not predictable
(i.e. `.fore` `.n16E` terminal row, all `.stop` rows `.static`). -/
def n16EOptComps : Finset (CutOptComp hd Q ε h p x w) := by
  classical
  exact univ.filter fun γ =>
    γ.1.1.2.length = 1 ∧ ∀ I ∈ γ.1.1.2,
      ¬ isPredPart L₀ p x I ∧
      (∀ q ∈ D4.rows I.recd, D4.short q.1 = false) ∧
      (∀ q ∈ D4.rows I.recd, ∀ g r, q.1.term ≠ .u4E g r)

/-- Bucket 3: single-part optional components with no short rows and at least one `.u4E` row. -/
def u4EOptComps : Finset (CutOptComp hd Q ε h p x w) := by
  classical
  exact univ.filter fun γ =>
    γ.1.1.2.length = 1 ∧ ∀ I ∈ γ.1.1.2,
      (∀ q ∈ D4.rows I.recd, D4.short q.1 = false) ∧
      (∃ q ∈ D4.rows I.recd, ∃ g r, q.1.term = .u4E g r)

/-- Bucket 4: multi-part optional components (`length ≥ 2`) or single-part with a short row. -/
def shortOrMultiOptComps : Finset (CutOptComp hd Q ε h p x w) := by
  classical
  exact univ.filter fun γ =>
    2 ≤ γ.1.1.2.length ∨ ∃ I ∈ γ.1.1.2, ∃ q ∈ D4.rows I.recd, D4.short q.1 = true

lemma isPredRow_short_false {q : D4.Inc d} (hq : isPredRow q) : D4.short q.1 = false := by
  rcases hq.2.2 with ⟨hc, _⟩ | ⟨hc, _⟩ <;> simp [D4.short, hc]

lemma isPredRow_ne_u4E {q : D4.Inc d} (hq : isPredRow q) (g r : ℕ) : q.1.term ≠ .u4E g r := by
  rcases hq.2.2 with ⟨_, ht | ⟨_, ht⟩⟩ | ⟨_, ht⟩ <;> rw [ht] <;> simp

/-- Exact 4-way partition of any sum over `CutOptComp`. -/
theorem optComp_sum_partition {α : Type*} [AddCommMonoid α]
    (f : CutOptComp hd Q ε h p x w → α) :
    (∑ γ : CutOptComp hd Q ε h p x w, f γ) =
      (∑ γ ∈ predOptComps hd Q ε h p x w, f γ) +
      (∑ γ ∈ n16EOptComps hd Q ε h p x w, f γ) +
      (∑ γ ∈ u4EOptComps hd Q ε h p x w, f γ) +
      (∑ γ ∈ shortOrMultiOptComps hd Q ε h p x w, f γ) := by
  classical
  have h12 : Disjoint (predOptComps hd Q ε h p x w) (n16EOptComps hd Q ε h p x w) := by
    refine disjoint_left.mpr fun γ h1 h2 => ?_
    obtain ⟨_, hlen, hp1⟩ := mem_filter.mp h1
    obtain ⟨_, _, hp2⟩ := mem_filter.mp h2
    obtain ⟨I, hI⟩ := List.length_eq_one_iff.mp hlen
    exact (hp2 I (hI ▸ List.mem_cons_self)).1 (hp1 I (hI ▸ List.mem_cons_self))
  have h13 : Disjoint (predOptComps hd Q ε h p x w) (u4EOptComps hd Q ε h p x w) := by
    refine disjoint_left.mpr fun γ h1 h3 => ?_
    obtain ⟨_, hlen, hp1⟩ := mem_filter.mp h1
    obtain ⟨_, _, hp3⟩ := mem_filter.mp h3
    obtain ⟨I, hI⟩ := List.length_eq_one_iff.mp hlen
    obtain ⟨_, q, hq, g, r, hqu⟩ := hp3 I (hI ▸ List.mem_cons_self)
    exact isPredRow_ne_u4E ((hp1 I (hI ▸ List.mem_cons_self)).2 q hq) g r hqu
  have h23 : Disjoint (n16EOptComps hd Q ε h p x w) (u4EOptComps hd Q ε h p x w) := by
    refine disjoint_left.mpr fun γ h2 h3 => ?_
    obtain ⟨_, hlen, hp2⟩ := mem_filter.mp h2
    obtain ⟨_, _, hp3⟩ := mem_filter.mp h3
    obtain ⟨I, hI⟩ := List.length_eq_one_iff.mp hlen
    obtain ⟨_, q, hq, g, r, hqu⟩ := hp3 I (hI ▸ List.mem_cons_self)
    exact (hp2 I (hI ▸ List.mem_cons_self)).2.2 q hq g r hqu
  have h14 : Disjoint (predOptComps hd Q ε h p x w) (shortOrMultiOptComps hd Q ε h p x w) := by
    refine disjoint_left.mpr fun γ h1 h4 => ?_
    obtain ⟨_, hlen, hp1⟩ := mem_filter.mp h1
    obtain ⟨_, hp4⟩ := mem_filter.mp h4
    rcases hp4 with hge | ⟨I, hI, q, hq, hsh⟩
    · omega
    · have := isPredRow_short_false ((hp1 I hI).2 q hq); rw [hsh] at this; cases this
  have h24 : Disjoint (n16EOptComps hd Q ε h p x w) (shortOrMultiOptComps hd Q ε h p x w) := by
    refine disjoint_left.mpr fun γ h2 h4 => ?_
    obtain ⟨_, hlen, hp2⟩ := mem_filter.mp h2
    obtain ⟨_, hp4⟩ := mem_filter.mp h4
    rcases hp4 with hge | ⟨I, hI, q, hq, hsh⟩
    · omega
    · have := (hp2 I hI).2.1 q hq; rw [hsh] at this; cases this
  have h34 : Disjoint (u4EOptComps hd Q ε h p x w) (shortOrMultiOptComps hd Q ε h p x w) := by
    refine disjoint_left.mpr fun γ h3 h4 => ?_
    obtain ⟨_, hlen, hp3⟩ := mem_filter.mp h3
    obtain ⟨_, hp4⟩ := mem_filter.mp h4
    rcases hp4 with hge | ⟨I, hI, q, hq, hsh⟩
    · omega
    · have := (hp3 I hI).1 q hq; rw [hsh] at this; cases this
  have hunion :
      predOptComps hd Q ε h p x w ∪ n16EOptComps hd Q ε h p x w ∪
        u4EOptComps hd Q ε h p x w ∪ shortOrMultiOptComps hd Q ε h p x w = univ := by
    ext γ
    simp only [mem_union, mem_univ, iff_true]
    have hne : γ.1.1.2 ≠ [] := γ.2.2.1
    by_cases hlen : 2 ≤ γ.1.1.2.length
    · exact Or.inr (mem_filter.mpr ⟨mem_univ _, Or.inl hlen⟩)
    · have hlen1 : γ.1.1.2.length = 1 := by
        cases h2 : γ.1.1.2 with
        | nil => exact (hne h2).elim
        | cons I rest =>
          cases rest with
          | nil => rfl
          | cons J rest' => rw [h2] at hlen; simp at hlen
      obtain ⟨I, hIeq⟩ := List.length_eq_one_iff.mp hlen1
      by_cases hsh : ∃ q ∈ D4.rows I.recd, D4.short q.1 = true
      · exact Or.inr (mem_filter.mpr ⟨mem_univ _, Or.inr ⟨I, hIeq ▸ List.mem_cons_self, hsh⟩⟩)
      · have hno_sh : ∀ q ∈ D4.rows I.recd, D4.short q.1 = false := by
          intro q hq
          cases hs : D4.short q.1 with
          | false => rfl
          | true => exact (hsh ⟨q, hq, hs⟩).elim
        by_cases hu4 : ∃ q ∈ D4.rows I.recd, ∃ g r, q.1.term = .u4E g r
        · refine Or.inl (Or.inr (mem_filter.mpr ⟨mem_univ _, hlen1, fun J hJ => ?_⟩))
          rw [hIeq, List.mem_singleton] at hJ; subst hJ
          exact ⟨hno_sh, hu4⟩
        · push Not at hu4
          by_cases hpr : isPredPart L₀ p x I
          · refine Or.inl (Or.inl (Or.inl (mem_filter.mpr ⟨mem_univ _, hlen1, fun J hJ => ?_⟩)))
            rw [hIeq, List.mem_singleton] at hJ; subst hJ
            exact hpr
          · refine Or.inl (Or.inl (Or.inr (mem_filter.mpr ⟨mem_univ _, hlen1, fun J hJ => ?_⟩)))
            rw [hIeq, List.mem_singleton] at hJ; subst hJ
            exact ⟨hpr, hno_sh, hu4⟩
  rw [← hunion,
    sum_union (disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨h14, h24⟩, h34⟩),
    sum_union (disjoint_union_left.mpr ⟨h13, h23⟩),
    sum_union h12]

private def blockOfWork (work : List (Item d)) : D4.Block d :=
  ⟨SC.Phi.words work.dropLast, work.getLastD (Item.ob 0 0 [])⟩

private lemma words_map_wd_aux (xs : List (WWord d)) : SC.Phi.words (xs.map Item.wd) = xs := by
  induction xs with
  | nil => rfl
  | cons u xs _ => simp [SC.Phi.words]

private lemma getLastD_append_singleton_aux {α : Type*} (xs : List α) (a d0 : α) :
    (xs ++ [a]).getLastD d0 = a := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => simp [List.getLastD]

private lemma blockOfWork_restrictTo (g R : ℕ) (a : Replay d x.t) (B : D4.Block d) :
    blockOfWork (D4.restrictTo g R a B).work = B := by
  rcases B with ⟨st, tm⟩
  unfold blockOfWork D4.restrictTo D4.Block.work
  dsimp only
  rw [List.dropLast_append_of_ne_nil (by simp), List.dropLast_singleton, List.append_nil,
    words_map_wd_aux, getLastD_append_singleton_aux]

private lemma cutConnected_singleton {t : ℕ} (L : Plan d) (I : Part d t) : CutConnected L [I] := by
  refine ⟨List.cons_ne_nil I [], fun Q _ => ?_⟩
  cases hQI : Q I with
  | true => right; simp [hQI]
  | false => left; simp [hQI]

private lemma transport_part_self {t : ℕ} {a : Replay d t} {B : D4.Block d} {g R : ℕ} {I : Part d t}
    (h : I.hist = D4.restrictTo g R a B) : P21.Transport.part a I = I := by
  cases I
  dsimp only [P21.Transport.part] at h ⊢
  congr 1
  rw [h, P21.Transport.change_restrict]

open Classical in
/-- **Exact bijection between `predOptComps` and obstacle-passing `emptyPredPlaced`** and the
resulting exact zero-drift permanent-collision discrepancy formula:
`(∑ γ ∈ predOptComps, cutOptW γ).re - P16.linear (rPred ...) w =
  -(∑ xI ∈ (emptyPredPlaced w).filter (¬ D4.obstacles ...), rawExact [xI.2]).re`. -/
theorem predOptComps_sub_linear_rPred (hx : OK (L₀).K ε p x) (hw : x.P.live w)
    (η : D6.Sample L₀ p x) (a : D7.Cover L₀ p x) (u : U3) (z v : ℂ) (θ : Fin x.t → Fin m) :
    (∑ γ ∈ predOptComps hd Q ε h p x w, cutOptW hd Q ε h p x w η a u z v θ γ).re -
      P16.linear (rPred hd Q ε h p x (Score.view hd Q ε h p x η) a u z v) w =
    -(∑ xI ∈ (emptyPredPlaced hd Q ε h p x w).filter
        (fun xI => ¬ D4.obstacles (L₀).block (permanents x.P w) xI.2.recd),
      rawExact hd Q ε h p x w η a u z v θ [xI.2]).re := by
  classical
  have hr : 1 ≤ p.R := hx.1
  have hg : 2 ≤ (L₀).block.g := le_trans (by decide : 2 ≤ 6) (le_max_left _ _)
  let P := permanents x.P w
  obtain ⟨uEmpty⟩ := empty_grouped_unique hd Q ε h p x hx w hw
  -- For each non-wall block `b` cleared from `P`, choose ONE fixed equivalence
  -- `Grouped L₀ p x P [b] ≃ Grouped L₀ p x ∅ [b]` with `Slice.Cut` witness.
  let OkBlock (b : D4.Block d) : Prop :=
    D4.kind b.terminal ≠ .wall ∧ P21.Gap.Fits (L₀).block.g P [] b []
  have hfac : ∀ b : D4.Block d, OkBlock b →
      ∃ e : P21.Slice.Grouped L₀ p x P [b] ≃ P21.Slice.Grouped L₀ p x ∅ [b],
        ∀ gP, P21.Slice.Cut L₀ p x P b gP.val uEmpty.default.val (e gP).val := by
    intro b hb
    obtain ⟨er, hcut⟩ := P21.Gap.factor_fits (L := L₀) (p := p) (x := x) (w := w)
      (U := []) (V := []) (B := b) hd hr hg hb.1 hb.2
    let e0 : P21.Slice.Grouped L₀ p x P ([] ++ []) × P21.Slice.Grouped L₀ p x ∅ [b] ≃
        P21.Slice.Grouped L₀ p x ∅ [b] :=
      ⟨fun pr => pr.2, fun g => (uEmpty.default, g),
        fun ⟨a, g⟩ => Prod.ext (uEmpty.uniq a).symm rfl, fun _ => rfl⟩
    refine ⟨er.trans e0, fun gP => ?_⟩
    have heq1 : (er gP).1 = uEmpty.default := uEmpty.uniq _
    have hcut' := hcut gP
    rw [heq1] at hcut'
    exact hcut'
  -- Step 1: exact bijection between `predOptComps` and `(emptyPredPlaced w).filter (D4.obstacles ...)`
  have hsum_eq :
      ∑ γ ∈ predOptComps hd Q ε h p x w, cutOptW hd Q ε h p x w η a u z v θ γ =
      ∑ xI ∈ (emptyPredPlaced hd Q ε h p x w).filter
          (fun xI => D4.obstacles (L₀).block P xI.2.recd),
        rawExact hd Q ε h p x w η a u z v θ [xI.2] := by
    -- Helper: extract block, `Grouped`, `OkBlock` from `γ ∈ predOptComps`
    have hγ_data : ∀ γ ∈ predOptComps hd Q ε h p x w,
        ∃ (I : Part d x.t) (gP : P21.Slice.Grouped L₀ p x P [blockOfWork I.hist.work]),
          γ.1.1.2 = [I] ∧ gP.val = γ.1.1.1 ∧
          I.hist = D4.restrictTo (L₀).block.g p.R (P21.Path.replayAt L₀ p x P gP.val)
            (blockOfWork I.hist.work) ∧
          OkBlock (blockOfWork I.hist.work) := by
      intro γ hγ
      obtain ⟨_, hlen, hpr⟩ := mem_filter.mp hγ
      obtain ⟨I, hIeq⟩ := List.length_eq_one_iff.mp hlen
      have hpl := (P21.Occurrence.placed_mem L₀ p x w).mp γ.1.2
      rw [hIeq] at hpl
      obtain ⟨⟨hiP, hspP⟩, hcomp⟩ := hpl
      obtain ⟨bs, hbs, hlay⟩ := P21.Occurrence.layout_of_split (P3.perm_bound x w) hiP hspP
      have hbs1 : bs.length = 1 := by
        have := congrArg List.length hlay
        simp only [List.length_map] at this
        exact this.symm
      obtain ⟨b, rfl⟩ := List.length_eq_one_iff.mp hbs1
      have hhist : I.hist = D4.restrictTo (L₀).block.g p.R (P21.Path.replayAt L₀ p x P γ.1.1.1) b :=
        (List.cons.inj hlay).1
      have hbw : blockOfWork I.hist.work = b := by
        rw [hhist, blockOfWork_restrictTo]
      have hdec : [I] ∈ D4.decorate L₀ p x w [I.hist] := (hcomp.resolve_left (by simp)).1
      have hval : D4.valid L₀ x w [I] := (hcomp.resolve_left (by simp)).2
      obtain ⟨hf, hl, htk, _, _, _⟩ := P21.Extraction.shape hdec List.mem_cons_self hhist
      have hpredI : isPredPart L₀ p x I := hpr I (hIeq ▸ List.mem_cons_self)
      have hnw : I.recd.base.tkind ≠ .wall := by rw [hpredI.1.1]; decide
      have hnw_b : D4.kind b.terminal ≠ .wall := htk ▸ hnw
      have hobsI := hval.1 I List.mem_cons_self
      have hcl := W2.clear_of_ne_wall hg hf hl hnw hobsI.1 hobsI.2
      refine ⟨I, ⟨γ.1.1.1, hiP, hbw.symm ▸ hbs⟩, hIeq, rfl, hbw.symm ▸ hhist, ?_⟩
      rw [hbw]
      exact ⟨hnw_b, hcl, by simp, by simp⟩
    -- Helper: extract `Grouped`, `OkBlock` from `xI ∈ (emptyPredPlaced w).filter (D4.obstacles ...)`
    have hxI_data : ∀ xI ∈ (emptyPredPlaced hd Q ε h p x w).filter
          (fun xI => D4.obstacles (L₀).block P xI.2.recd),
        ∃ g0 : P21.Slice.Grouped L₀ p x ∅ [blockOfWork xI.2.hist.work],
          g0.val = xI.1 ∧
          xI.2.hist = D4.restrictTo (L₀).block.g p.R (P21.Path.replayAt L₀ p x ∅ g0.val)
            (blockOfWork xI.2.hist.work) ∧
          OkBlock (blockOfWork xI.2.hist.work) := by
      intro xI hxI
      obtain ⟨hmem, hobs⟩ := mem_filter.mp hxI
      obtain ⟨hiso, hpred, hdec, hwf, _, _⟩ := mem_filter.mp hmem
      obtain ⟨hidx, hsp⟩ := (P21.Occurrence.isolated_mem L₀ p x).mp (List.mem_toFinset.mp hiso)
      obtain ⟨bs, hbs, hlay⟩ := P21.Occurrence.layout_of_split
        (fun n hn => by simp at hn) hidx hsp
      have hbs1 : bs.length = 1 := by
        have := congrArg List.length hlay
        simp only [List.length_map] at this
        exact this.symm
      obtain ⟨b, rfl⟩ := List.length_eq_one_iff.mp hbs1
      have hhist : xI.2.hist = D4.restrictTo (L₀).block.g p.R (P21.Path.replayAt L₀ p x ∅ xI.1) b :=
        (List.cons.inj hlay).1
      have hbw : blockOfWork xI.2.hist.work = b := by rw [hhist, blockOfWork_restrictTo]
      obtain ⟨hf, hl, htk, _, _, _⟩ := P21.Extraction.shape hdec List.mem_cons_self hhist
      have hnw : xI.2.recd.base.tkind ≠ .wall := by rw [hpred.1.1]; decide
      have hnw_b : D4.kind b.terminal ≠ .wall := htk ▸ hnw
      have hcl := W2.clear_of_ne_wall hg hf hl hnw hwf hobs
      refine ⟨⟨xI.1, hidx, hbw.symm ▸ hbs⟩, rfl, hbw.symm ▸ hhist, ?_⟩
      rw [hbw]
      exact ⟨hnw_b, hcl, by simp, by simp⟩
    -- Define the forward map `Φ` on `γ ∈ predOptComps`
    let Φ : ∀ γ ∈ predOptComps hd Q ε h p x w, P21.Path.Index d x.t × Part d x.t :=
      fun γ hγ =>
        let hd1 := hγ_data γ hγ
        let I := hd1.choose
        let gP := hd1.choose_spec.choose
        let hok := hd1.choose_spec.choose_spec.2.2.2
        let e := (hfac (blockOfWork I.hist.work) hok).choose
        let g0 := e gP
        (g0.val, P21.Transport.part (P21.Path.replayAt L₀ p x ∅ g0.val) I)
    refine Finset.sum_bij Φ ?_ ?_ ?_ ?_
    · -- Maps into `(emptyPredPlaced w).filter (D4.obstacles ...)`
      intro γ hγ
      dsimp only [Φ]
      let I := (hγ_data γ hγ).choose
      let gP := (hγ_data γ hγ).choose_spec.choose
      obtain ⟨hIeq, hgPval, hhist, hok⟩ := (hγ_data γ hγ).choose_spec.choose_spec
      let b := blockOfWork I.hist.work
      let e := (hfac b hok).choose
      have hcut := (hfac b hok).choose_spec gP
      let g0 := e gP
      let aP := P21.Path.replayAt L₀ p x P gP.val
      let u0 := P21.Path.replayAt L₀ p x ∅ g0.val
      obtain ⟨hct, heqH⟩ := W2.histEquiv_of_cut_internal hd Q L₀ p x hr hg w θ hok.1 hok.2
        gP uEmpty.default g0 hcut
      have hpe : altAgy.PartEquiv L₀ p x w I (P21.Transport.part u0 I) :=
        (W2.PartEquiv.of_changeTape hhist hct heqH).toSites
      have hpl := (P21.Occurrence.placed_mem L₀ p x w).mp γ.1.2
      rw [hIeq] at hpl
      have hcomp := hpl.2
      have hdecP : [I] ∈ D4.decorate L₀ p x w [I.hist] := (hcomp.resolve_left (by simp)).1
      have hvalP : D4.valid L₀ x w [I] := (hcomp.resolve_left (by simp)).2
      have hI0_hist : (P21.Transport.part u0 I).hist = D4.restrictTo (L₀).block.g p.R u0 b := by
        change P21.Transport.changeTape u0 I.hist = _; rw [hhist]; exact hct
      have hdec0 : [P21.Transport.part u0 I] ∈ D4.decorate L₀ p x w [(P21.Transport.part u0 I).hist] := by
        have hd0 := P21.Transport.decorate L₀ p x w u0 hdecP
        simpa [P21.Transport.part] using hd0
      have hval0 : D4.valid L₀ x w [P21.Transport.part u0 I] := by
        have hv0 := (P21.Transport.valid L₀ x w u0).mpr hvalP
        simpa using hv0
      have hlay0 : P21.Occurrence.Layout L₀ p u0 [b] [P21.Transport.part u0 I] := by
        unfold P21.Occurrence.Layout; simp [hI0_hist]
      have hsp0 : [P21.Transport.part u0 I] ∈ split L₀ p x u0 :=
        P21.Occurrence.split_of_nonempty (fun n hn => by simp at hn) g0 hlay0 (by simp)
          (mem_biUnion.mpr ⟨w, mem_univ _, List.mem_toFinset.mpr (by simpa using hdec0)⟩)
      have hiso0 : (g0.val, P21.Transport.part u0 I) ∈ P21.Occurrence.isolated L₀ p x :=
        (P21.Occurrence.isolated_mem L₀ p x).mpr ⟨g0.property.1, hsp0⟩
      have hpredI : isPredPart L₀ p x I := (mem_filter.mp hγ).2.2 I (hIeq ▸ List.mem_cons_self)
      have hpred0 : isPredPart L₀ p x (P21.Transport.part u0 I) :=
        (isPredPart_of_partEquiv hpe).mp hpredI
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨List.mem_toFinset.mpr hiso0, hpred0, hdec0,
        (hval0.1 _ List.mem_cons_self).1, hval0.2.1, hval0.2.2⟩,
        (hval0.1 _ List.mem_cons_self).2⟩
    · -- Injective
      intro γ₁ hγ₁ γ₂ hγ₂ heqΦ
      dsimp only [Φ] at heqΦ
      let I₁ := (hγ_data γ₁ hγ₁).choose
      let gP₁ := (hγ_data γ₁ hγ₁).choose_spec.choose
      obtain ⟨hIeq₁, hgPval₁, hhist₁, hok₁⟩ := (hγ_data γ₁ hγ₁).choose_spec.choose_spec
      let I₂ := (hγ_data γ₂ hγ₂).choose
      let gP₂ := (hγ_data γ₂ hγ₂).choose_spec.choose
      obtain ⟨hIeq₂, hgPval₂, hhist₂, hok₂⟩ := (hγ_data γ₂ hγ₂).choose_spec.choose_spec
      have hbw_eq : blockOfWork I₁.hist.work = blockOfWork I₂.hist.work := by
        have hpart := congrArg Prod.snd heqΦ
        have hwork := congrArg (fun J : Part d x.t => blockOfWork J.hist.work) hpart
        exact hwork
      have hgP_eq : gP₁.val = gP₂.val := by
        have h0eq : ((hfac (blockOfWork I₁.hist.work) hok₁).choose gP₁).val =
            ((hfac (blockOfWork I₂.hist.work) hok₂).choose gP₂).val := congrArg Prod.fst heqΦ
        have heq_inj : ∀ {b₁ b₂ : D4.Block d} (hb : b₁ = b₂) (h1 : OkBlock b₁) (h2 : OkBlock b₂)
            (x₁ : P21.Slice.Grouped L₀ p x P [b₁]) (x₂ : P21.Slice.Grouped L₀ p x P [b₂]),
            ((hfac b₁ h1).choose x₁).val = ((hfac b₂ h2).choose x₂).val → x₁.val = x₂.val := by
          intro b₁ b₂ hb h1 h2 x₁ x₂ h
          subst hb
          exact congrArg Subtype.val ((hfac b₁ h1).choose.injective (Subtype.ext h))
        exact heq_inj hbw_eq hok₁ hok₂ gP₁ gP₂ h0eq
      have hidx_eq : γ₁.1.1.1 = γ₂.1.1.1 := hgPval₁.symm.trans (hgP_eq.trans hgPval₂)
      have hI_eq : I₁ = I₂ := by
        have hpart : P21.Transport.part (P21.Path.replayAt L₀ p x ∅
              ((hfac (blockOfWork I₁.hist.work) hok₁).choose gP₁).val) I₁ =
            P21.Transport.part (P21.Path.replayAt L₀ p x ∅
              ((hfac (blockOfWork I₂.hist.work) hok₂).choose gP₂).val) I₂ :=
          congrArg Prod.snd heqΦ
        let aP := P21.Path.replayAt L₀ p x P gP₁.val
        have h1 : P21.Transport.part aP (P21.Transport.part (P21.Path.replayAt L₀ p x ∅
            ((hfac (blockOfWork I₁.hist.work) hok₁).choose gP₁).val) I₁) = I₁ := by
          rw [P21.Transport.twice_part]
          exact transport_part_self hhist₁
        have h2 : P21.Transport.part aP (P21.Transport.part (P21.Path.replayAt L₀ p x ∅
            ((hfac (blockOfWork I₂.hist.work) hok₂).choose gP₂).val) I₂) = I₂ := by
          rw [P21.Transport.twice_part]
          have haP : aP = P21.Path.replayAt L₀ p x P gP₂.val :=
            congrArg (P21.Path.replayAt L₀ p x P) hgP_eq
          rw [haP]
          exact transport_part_self hhist₂
        rw [← h1, hpart, h2]
      exact Subtype.ext (Subtype.ext (Prod.ext hidx_eq
        (hIeq₁.trans ((congrArg (fun J => [J]) hI_eq).trans hIeq₂.symm))))
    · -- Surjective
      intro xI hxI
      obtain ⟨g0, hg0val, hhist0, hok⟩ := hxI_data xI hxI
      let b := blockOfWork xI.2.hist.work
      let e := (hfac b hok).choose
      let gP := e.symm g0
      have hegP : e gP = g0 := e.apply_symm_apply g0
      have hcut := (hfac b hok).choose_spec gP
      let aP := P21.Path.replayAt L₀ p x P gP.val
      let u0 := P21.Path.replayAt L₀ p x ∅ g0.val
      have ⟨hct, heqH⟩ := W2.histEquiv_of_cut_internal hd Q L₀ p x hr hg w θ hok.1 hok.2
        gP uEmpty.default (e gP) hcut
      rw [hegP] at hct heqH
      have hct_rev : P21.Transport.changeTape aP (D4.restrictTo (L₀).block.g p.R u0 b) =
          D4.restrictTo (L₀).block.g p.R aP b := by
        rw [← hct, P21.Transport.twice, P21.Transport.change_restrict]
      let I := P21.Transport.part aP xI.2
      have hI_hist : I.hist = D4.restrictTo (L₀).block.g p.R aP b := by
        change P21.Transport.changeTape aP xI.2.hist = _
        rw [hhist0]
        exact hct_rev
      have hpe : altAgy.PartEquiv L₀ p x w xI.2 I :=
        (W2.PartEquiv.of_changeTape hhist0 hct_rev heqH.symm).toSites
      obtain ⟨hmem, hobs⟩ := mem_filter.mp hxI
      obtain ⟨_, hpred0, hdec0, hwf0, hsn0, hval0⟩ := mem_filter.mp hmem
      have hdecP : [I] ∈ D4.decorate L₀ p x w [I.hist] := by
        have := P21.Transport.decorate L₀ p x w aP hdec0
        simpa [I, P21.Transport.part] using this
      have hvalP : D4.valid L₀ x w [I] := by
        have hv0 : D4.valid L₀ x w [xI.2] :=
          ⟨fun J hJ => (List.mem_singleton.mp hJ) ▸ ⟨hwf0, hobs⟩, hsn0, hval0⟩
        have := (P21.Transport.valid L₀ x w aP).mpr hv0
        simpa [I] using this
      have hcompP : compatible L₀ p x w [I] := Or.inr ⟨hdecP, hvalP⟩
      have hlayP : P21.Occurrence.Layout L₀ p aP [b] [I] := by
        unfold P21.Occurrence.Layout; simp [hI_hist]
      have hspP : [I] ∈ split L₀ p x aP :=
        P21.Occurrence.split_of_compatible hd hr hg gP hlayP hcompP
      have hplP : (gP.val, [I]) ∈ P21.Occurrence.placed L₀ p x w :=
        (P21.Occurrence.placed_mem L₀ p x w).mpr ⟨⟨gP.property.1, hspP⟩, hcompP⟩
      have hpredP : isPredPart L₀ p x I := (isPredPart_of_partEquiv hpe).mp hpred0
      let γ : CutOptComp hd Q ε h p x w :=
        ⟨⟨(gP.val, [I]), hplP⟩, fun J hJ => (List.mem_singleton.mp hJ) ▸ hpredP.1,
          cutConnected_singleton L₀ I⟩
      have hγ_mem : γ ∈ predOptComps hd Q ε h p x w :=
        mem_filter.mpr ⟨mem_univ _, rfl, fun J hJ => (List.mem_singleton.mp hJ) ▸ hpredP⟩
      refine ⟨γ, hγ_mem, ?_⟩
      -- Show `Φ γ hγ_mem = xI`
      dsimp only [Φ]
      let I' := (hγ_data γ hγ_mem).choose
      let gP' := (hγ_data γ hγ_mem).choose_spec.choose
      obtain ⟨hIeq', hgPval', _, hok'⟩ := (hγ_data γ hγ_mem).choose_spec.choose_spec
      have hII' : I' = I := (List.cons.inj hIeq').1.symm
      have hb' : blockOfWork I'.hist.work = b := by
        rw [hII', hI_hist, blockOfWork_restrictTo]
      have hg0_eq : ((hfac (blockOfWork I'.hist.work) hok').choose gP').val = xI.1 := by
        have heq_apply : ∀ {b' : D4.Block d} (hb : b' = b) (h' : OkBlock b')
            (x' : P21.Slice.Grouped L₀ p x P [b']),
            x'.val = gP.val → ((hfac b' h').choose x').val = xI.1 := by
          intro b' hb h' x' hx'
          subst hb
          have : x' = gP := Subtype.ext hx'
          rw [this]
          exact (congrArg Subtype.val hegP).trans hg0val
        exact heq_apply hb' hok' gP' hgPval'
      refine Prod.ext hg0_eq ?_
      dsimp only
      rw [hg0_eq]
      change P21.Transport.part (P21.Path.replayAt L₀ p x ∅ xI.1) I' = xI.2
      rw [hII', ← hg0val]
      change P21.Transport.part u0 (P21.Transport.part aP xI.2) = xI.2
      rw [P21.Transport.twice_part]
      exact transport_part_self hhist0
    · -- Values match
      intro γ hγ
      dsimp only [Φ, cutOptW]
      let I := (hγ_data γ hγ).choose
      let gP := (hγ_data γ hγ).choose_spec.choose
      obtain ⟨hIeq, _, hhist, hok⟩ := (hγ_data γ hγ).choose_spec.choose_spec
      let b := blockOfWork I.hist.work
      let e := (hfac b hok).choose
      have hcut := (hfac b hok).choose_spec gP
      let g0 := e gP
      let aP := P21.Path.replayAt L₀ p x P gP.val
      let u0 := P21.Path.replayAt L₀ p x ∅ g0.val
      obtain ⟨hct, heqH⟩ := W2.histEquiv_of_cut_internal hd Q L₀ p x hr hg w θ hok.1 hok.2
        gP uEmpty.default g0 hcut
      have hpe : altAgy.PartEquiv L₀ p x w I (P21.Transport.part u0 I) :=
        (W2.PartEquiv.of_changeTape hhist hct heqH).toSites
      exact (congrArg (rawExact hd Q ε h p x w η a u z v θ) hIeq).trans
        (listForall2_rawExact hd Q ε h p x w η a u z v θ (.cons hpe .nil))
  rw [hsum_eq, linear_rPred_eq hd Q ε h p x hr w η a u z v θ]
  have hsplit := Finset.sum_filter_add_sum_filter_not (emptyPredPlaced hd Q ε h p x w)
    (fun xI => D4.obstacles (L₀).block P xI.2.recd)
    (fun xI => rawExact hd Q ε h p x w η a u z v θ [xI.2])
  have hre := congrArg Complex.re hsplit
  rw [Complex.add_re] at hre
  linarith

end PartitionAndDiscrepancy

end CritFPTAS.CA1V2J.P16.altAgy
end
