import CritFPTAS.MSARunN_mixUVM_val
import CritFPTAS.MSARunN_jtermQM_time
import CritFPTAS.CITNM_coreM_time_le
import CritFPTAS.lopercN_lmoPercM_time_le
import CritFPTAS.lopercN_extract_bits
import CritFPTAS.KLAPrimTime
import CritFPTAS.IntegT4KDF
import CriticalCounting.Walks.Cost.HCLevelBase
import CriticalCounting.Walks.Cost.HCArith
import CriticalCounting.Walks.Cost.IsingBase

/-! RUN-M T6 uses T5 and the hypotheses CN-M1 and CN-M2 (MSARunNodes.lean:31,39,273). -/

set_option linter.unusedSectionVars false
set_option maxHeartbeats 400000

namespace CritFPTAS.MSARun

open CriticalCounting.Ising.Cost
open CriticalCounting.Ising.Cost.TimeM
open CriticalCounting.Walks.Cost (tabF tabF_time_le readF_time_le flatMapL flatMapL_val
  flatMapL_time flatMapL_time_le hc_mapL_time_le mapL_time_le_mem hc_sum_map_le_mul
  sizeQ_sumL_le sumL_time_sz sumSz val_bind' time_bind' pure_v mulQ_v mulQ_time)
open CritFPTAS.KEnum
open CritFPTAS.LOPerc.N (lmoT_tabM_le exB_P1)

set_option quotPrecheck false in
local notation "U_citNM_val" =>
  (∀ {d : ℕ} (p : Prec) (ceK : ℕ) {V : Type} [Fintype V] [DecidableEq V]
    (P : DirectedProblem V d) (𝔗 : PublicTable V d) (sE : SuppEnum 𝔗)
    (lawM : Fin 𝔗.k → ℕ → Option V → V → Letter d → List V → TimeM ℚ)
    (hL : ∀ i j p c ℓ T, (lawM i j p c ℓ T).val = 𝔗.law i j p c ℓ T) (h : ℕ) (η : ℚ),
    (CITNM.citNM p (Fintype.card V) ceK P 𝔗 sE lawM h η).val = CITN.citN p V P 𝔗 sE h η)

set_option quotPrecheck false in
local notation "U_citNM_time" =>
  (∀ {d : ℕ}, ∀ kθ kp : ℕ, ∃ C : ℕ, ∀ (kc ceK cL N : ℕ) (V : Type) [Fintype V]
    [DecidableEq V] (P : DirectedProblem V d) (𝔗 : PublicTable V d) (sE : SuppEnum 𝔗)
    (lawM : Fin 𝔗.k → ℕ → Option V → V → Letter d → List V → TimeM ℚ) (h : ℕ) (η : ℚ)
    (K Ns mm B : ℕ), 0 < η → CITNM.LawHonest 𝔗 lawM cL →
    (∀ i j p c ℓ, (sE.L i j p c ℓ).length ≤ N) → TabBound 𝔗 K Ns mm B →
      (CITNM.citNM ⟨kθ, kp, kc⟩ (Fintype.card V) ceK P 𝔗 sE lawM h η).time ≤
        (ceK + 1) *
          (Fintype.card V + tabW d K Ns mm B + (N + 1) ^ 𝔗.k + h + sizeQ η + ⌈η⁻¹⌉₊ + cL + 2) ^ C)

variable {d : ℕ} {V : Type} [Fintype V] [DecidableEq V]

/-- Materializing two diagonal blocks and the two vectors (MSARunContactM.lean:301). -/
private def bsumCost (R : ℕ) :=
  let m := R * (R * (R * (2 * R) + R + 1) + R + 1 + 1) + 1
  let v := R * (R + 1) + 1
  m + (m + (3 + (v + v)))

private theorem bsumM_bounds (a b : ObjRepT V d) {R : ℕ} (hr : a.r + b.r ≤ R)
    (hl : a.ent.length + b.ent.length ≤ R) :
    (bsumM a b).val.r = a.r + b.r ∧
    (bsumM a b).val.ent.length = a.ent.length + b.ent.length ∧
    (bsumM a b).time ≤ bsumCost R := by
  have hav (u : Fin a.r → ℚ) (v : Fin b.r → ℚ) :
      (appendVM u v).time ≤ R * (R + 1) + 1 := by
    unfold appendVM
    refine (tabF_time_le _ (c := R) ?_).trans
      (Nat.add_le_add (Nat.mul_le_mul_right _ hr) le_rfl)
    intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp [readF] <;> omega
  refine ⟨rfl, ?_, ?_⟩
  · simp [bsumM, catM]
  simp only [bsumM, time_bind, time_pure, add_zero, catM, flatMapL_time,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_cons, List.length_nil]
  unfold bsumCost
  refine Nat.add_le_add ?_ (Nat.add_le_add ?_ (Nat.add_le_add (by decide)
    (Nat.add_le_add (hav a.f b.f) (hav a.e b.e))))
  all_goals
    refine (hc_mapL_time_le _ (c := R * (R * (2 * R) + R + 1) + R + 1)
      (fun e => ?_) _).trans (Nat.add_le_add (Nat.mul_le_mul_right _ (by omega)) le_rfl)
    simp only [time_bind, time_pure, add_zero]
    first | unfold blk₁M | unfold blk₂M
    refine lmoT_tabM_le _ _ hr fun i => lmoT_tabM_le _ _ hr fun j => ?_
    refine Fin.addCases (fun k => ?_) (fun k => ?_) i <;>
      refine Fin.addCases (fun l => ?_) (fun l => ?_) j <;> simp
    all_goals omega

private theorem objSumLM_bounds (os : List (ObjRepT V d)) {S R : ℕ}
    (hs : ∀ o ∈ os, o.r ≤ S ∧ o.ent.length ≤ S) (hr : os.length * S ≤ R) :
    (objSumLM os).val.r ≤ os.length * S ∧
    (objSumLM os).val.ent.length ≤ os.length * S ∧
    (objSumLM os).time ≤ os.length * bsumCost R := by
  induction os with
  | nil => simp [objSumLM, ObjRepT.zero]
  | cons o os ih =>
    rw [List.length_cons, Nat.succ_mul] at hr
    obtain ⟨ha, hb⟩ := hs o List.mem_cons_self
    obtain ⟨hu, hv, hw⟩ := ih (fun y hy => hs y (List.mem_cons_of_mem _ hy)) (by omega)
    obtain ⟨er, el, ht⟩ := bsumM_bounds o (objSumLM os).val (R := R) (by omega) (by omega)
    simp only [objSumLM, time_bind, val_bind, List.length_cons, Nat.succ_mul, er, el]
    exact ⟨by omega, by omega, Nat.add_le_add hw ht⟩

/-- The zero-price run still materializes every entry and every final coordinate (MSARunContactM.lean:344). -/
private theorem jtermQM_dims (Hcv : U_citNM_val) (p : Prec) (ceK : ℕ)
    (P : DirectedProblem V d) (rt : ℕ) (tabs : ℕ → PublicTable V d)
    (sEs : (t : ℕ) → SuppEnum (tabs t))
    (lawT : ℕ → Option V → V → Letter d → List V → TimeM ℚ)
    (hT : ∀ t' (i : Fin (tabs t').k) j q c ℓ T, (lawT i.val q c ℓ T).val = (tabs t').law i j q c ℓ T)
    (hk : ∀ t' t'', (tabs t').k = (tabs t'').k) (t tK h : ℕ) (cp : CPRepT V d)
    (s₀ : ℕ) (ℓs : Letter d) (useStep : Bool) (sp : KeyL d rt → Letter d → ℚ) (σ η : ℚ) :
    let run := fun ce => jtermQM p (Fintype.card V) ce P rt tabs sEs lawT t tK h cp s₀ ℓs
      useStep sp σ η
    (run ceK).val.r ≤ (run 0).time ∧ (run ceK).val.ent.length ≤ (run 0).time := by
  have hc (ce : ℕ) := Hcv p ce P _
    (ContactAsm.seAppend (sEs t) (ContactAsm.seAppend (ContactAsm.seSubst (sEs tK) s₀ ℓs)
      (ContactAsm.seBall P (rt + 2))))
    (fun i j q c ℓ T => jLawM P lawT (tabs t).k (rt + 2) s₀ ℓs i.val j q c ℓ T)
    (jLawM_val_proof P tabs lawT hT hk t tK (rt + 2) s₀ ℓs) h η
  let entries := fun o : ObjRepT V d => o.ent.length
  intro run
  change (run ceK).val.r ≤ (run 0).time ∧ entries (run ceK).val ≤ (run 0).time
  unfold run
  simp only [jtermQM, val_bind', time_bind', hc, apply_ite TimeM.val, apply_ite TimeM.time]
  -- Simplify the inner values before exposing the dependent entry lists.
  split <;> simp only [kronObjM, val_bind', pure_v, time_bind', time_pure, mapL_val, mapL_time]
  · simp only [foldLastM, val_bind', pure_v, time_bind', time_pure]
    simp only [smulQM, val_bind', pure_v, time_bind', time_pure, tabF, entries, List.length_map]
    constructor <;> omega
  · simp only [smulQM, val_bind', pure_v, time_bind', time_pure, tabF, entries, List.length_map]
    constructor <;> omega

/-- Size and magnitude bounds needed for T5 and the common accuracy (MSARunContactM.lean:365). -/
private def specBound (R : ℕ) (s : TSpec V d) : Prop :=
  s.cp.size ≤ R ∧ s.h ≤ R ∧ s.s₀ ≤ R ∧ sizeQ s.σ ≤ R + R ∧ |s.σ| ≤ ↑(R * R)

private def blockBound (R L T : ℕ) (m : TimeM (List (TSpec V d))) : Prop :=
  m.time ≤ T ∧ m.val.length ≤ L ∧ ∀ s ∈ m.val, specBound R s

private def blockCost (R : ℕ) :=
  2 * (5 * R + 3 + (R + 1 + (R * (R + R + 2 * (R + R + 1) ^ 2 + 1) + 1)) + 1) + 1

private theorem blockM_bounds {Lv ρ R : ℕ} (x : LPair V d Lv) (s : ℕ)
    (hx : x.1.size + x.2.size + 8 ≤ R) (hs : s ≤ R) (hl : Lv ≤ R) (hρ : ρ + 1 ≤ R)
    (hg : ∀ i : Fin Lv, (x.1 i).gauge ≤ ρ ∧ (x.2 i).gauge ≤ ρ)
    (mk : Bool → CPRepT V d → ℚ → TimeM (TSpec V d))
    (hm : ∀ c (cp : CPRepT V d) a, cp.size ≤ R → sizeQ a ≤ R → |a| ≤ (R : ℚ) →
      (mk c cp a).time ≤ 2 * (R + R + 1) ^ 2 ∧ specBound R (mk c cp a).val) :
    blockBound R (2 * R) (blockCost R) (blockM x s mk) := by
  have hmix (c : Bool) : (kMixM x c s).time ≤ 5 * R + 3 ∧
      (kMixM x c s).val.size ≤ R ∧ (kMixM x c s).val.gauge ≤ R := by
    constructor
    · have hsz := size_le_self s
      have hlz := size_le_self Lv
      simp only [kMixM, Costfix.checkedM_eq, time_bind', eqN_time, sizeN]
      split
      · simp only [time_pure, Nat.size_zero]; omega
      · cases c <;> by_cases h : s < Lv <;> simp [h, ltN, sizeN, readF] <;> omega
    · have he : (kMixM x c s).val = I4.KMix x c s := by
        cases c <;> by_cases h : s < Lv <;> simp [kMixM, Costfix.checkedM_eq, eqN, I4.KMix, h, readF, apply_ite TimeM.val]
      rw [he]
      refine ⟨(I4.KMix_size_le x c s).trans hx, (I4.KMix_gauge_le (x := x) hg c s).trans ?_⟩
      exact_mod_cast hρ
  have hlen (c : Bool) := (MixRepT.len_le_size _).trans (hmix c).2.1
  have hmk (c : Bool) (j : Fin (kMixM x c s).val.len) :=
    hm c _ _ ((I4.comp_size_le_mix (kMixM x c s).val j).trans (hmix c).2.1)
      ((I4.sizeQ_coef_le_mix (kMixM x c s).val j).trans (hmix c).2.1)
      ((Finset.single_le_sum (f := fun i => |(kMixM x c s).val.coef i|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ j)).trans (hmix c).2.2)
  refine ⟨?_, ?_, ?_⟩
  · unfold blockM blockCost
    refine flatMapL_time_le _ (fun c => ?_) _
    simp only [time_bind, mapL_val, val_pure, List.map_id']
    refine Nat.add_le_add (hmix c).1 (Nat.add_le_add ?_ ?_)
    · rw [mapL_time]
      simpa using hlen c
    · refine (hc_mapL_time_le _ (c := R + R + 2 * (R + R + 1) ^ 2) (fun j => ?_) _).trans ?_
      · simp only [time_bind, readF, val_charge, time_charge]
        have hj := j.isLt.trans_le (hlen c)
        rw [Nat.add_assoc R R]
        exact Nat.add_le_add hj (Nat.add_le_add hj (hmk c j).1)
      · rw [List.length_finRange]
        exact Nat.add_le_add (Nat.mul_le_mul_right _ (hlen c)) le_rfl
  · simp only [blockM, flatMapL_val, val_bind, mapL_val, List.length_flatMap, List.map_map,
      Function.comp_def, List.length_map, List.length_finRange]
    exact hc_sum_map_le_mul _ _ (fun c _ => hlen c)
  · intro u hu
    simp only [blockM, flatMapL_val, List.mem_flatMap, val_bind, mapL_val, List.mem_map,
      readF, val_charge] at hu
    obtain ⟨c, _, j, _, rfl⟩ := hu
    exact (hmk c j).2

private theorem letterBlocks {R : ℕ} (f : Letter d → TimeM (List (TSpec V d)))
    (hf : ∀ ℓ, blockBound R (2 * R) (blockCost R) (f ℓ)) :
    blockBound R ((lettersQ d).length * (2 * R))
      ((lettersQ d).length * (blockCost R + 1) + 1) (flatMapL f (lettersQ d)) := by
  refine ⟨flatMapL_time_le _ (fun ℓ => (hf ℓ).1) _, ?_, ?_⟩
  · rw [flatMapL_val, List.length_flatMap]
    exact hc_sum_map_le_mul _ _ (fun ℓ _ => (hf ℓ).2.1)
  · intro s hs
    rw [flatMapL_val, List.mem_flatMap] at hs
    obtain ⟨ℓ, _, h⟩ := hs
    exact (hf ℓ).2.2 _ h

private def specCount (d R : ℕ) := 3 * (2 * R) + 2 * ((lettersQ d).length * (2 * R))

private def specCost (d R : ℕ) :=
  3 * blockCost R + 2 * ((lettersQ d).length * (blockCost R + 1) + 1) + 6 +
    (lettersQM d).time + 2 * (R + 1 + (R + R + 1) ^ 2 + 5 * R + 5) + 3 * (R + 2) +
      2 * (R + R + 1) ^ 2

private theorem joinBlocks {R : ℕ} (a b u c v : TimeM (List (TSpec V d)))
    (ha : blockBound R (2 * R) (blockCost R) a)
    (hb : blockBound R (2 * R) (blockCost R) b)
    (hu : blockBound R ((lettersQ d).length * (2 * R))
      ((lettersQ d).length * (blockCost R + 1) + 1) u)
    (hc : blockBound R (2 * R) (blockCost R) c)
    (hv : blockBound R ((lettersQ d).length * (2 * R))
      ((lettersQ d).length * (blockCost R + 1) + 1) v) :
    let z := catM [a.val, b.val, u.val, c.val, v.val]
    a.time + b.time + u.time + c.time + v.time + z.time ≤
      3 * blockCost R + 2 * ((lettersQ d).length * (blockCost R + 1) + 1) + 6 ∧
    z.val.length ≤ specCount d R ∧ ∀ s ∈ z.val, specBound R s := by
  obtain ⟨ta, la, ma⟩ := ha
  obtain ⟨tb, lb, mb⟩ := hb
  obtain ⟨tu, lu, mu⟩ := hu
  obtain ⟨tc, lc, mc⟩ := hc
  obtain ⟨tv, lv, mv⟩ := hv
  simp only [catM, flatMapL_time, flatMapL_val, val_pure, time_pure, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil, List.flatMap_cons, List.flatMap_nil,
    List.length_cons, List.length_nil, List.length_append, List.mem_append, List.not_mem_nil,
    or_false, specCount]
  refine ⟨by omega, by omega, ?_⟩
  rintro s (h|h|h|h|h)
  exacts [ma s h, mb s h, mu s h, mc s h, mv s h]

private theorem termSpecsM_bounds {rt Lv ρ R : ℕ} (tab : LocalTable d rt) (hd : 2 ≤ d)
    (P : DirectedProblem V d) (x : LPair V d Lv) (t : ℕ) (cmp : Bool)
    (hx : x.1.size + x.2.size + 8 ≤ R) (ht : t + 1 ≤ R) (hl : Lv ≤ R) (hρ : ρ + 1 ≤ R)
    (hn : P.S.card ≤ R) (hbits : I4.SGam d + I4.SKap tab ≤ R)
    (hk : 2 * I4.Kmax tab ≤ (R : ℚ)) (hf : Nat.size d.factorial + 1 ≤ R)
    (h2 : sizeQ (-2) ≤ R)
    (hg : ∀ i : Fin Lv, (x.1 i).gauge ≤ ρ ∧ (x.2 i).gauge ≤ ρ) :
    blockBound R (specCount d R) (specCost d R) (termSpecsM (locC tab) hd P.S.card x t cmp) := by
  have ha : (gamAM d P.S.card cmp t).val = I4.gamA P cmp t := by
    simp [gamAM, ltN, eqN, castQ, divQ, I4.gamA, apply_ite TimeM.val]
  have hb : (gamBM d P.S.card t).val = I4.gamB P t := by
    by_cases h : 1 ≤ t <;> by_cases h' : t - 1 < P.S.card <;>
      simp [gamBM, subN, castQ, divQ, I4.gamB, h, h']
  have st := size_le_self t
  have sm := size_le_self (t - 1)
  have sn := size_le_self P.S.card
  have sq := Nat.pow_le_pow_left (show sizeQ (-2) + (Nat.size d.factorial + 1) + 1 ≤
    R + R + 1 by omega) 2
  have ta : (gamAM d P.S.card cmp t).time ≤ R + 1 + (R + R + 1) ^ 2 + 5 * R + 5 := by
    simp only [gamAM, time_bind, eqN, ltN, time_charge, sizeN]
    split <;> simp [divQ, castQ, sizeN, sizeQ_natCast] <;> omega
  have tb : (gamBM d P.S.card t).time ≤ R + 1 + (R + R + 1) ^ 2 + 5 * R + 5 := by
    simp only [gamBM, time_bind, leN_time, ltN_time, subN, val_charge, time_charge, sizeN]
    split <;> simp [divQ, castQ, sizeN, sizeQ_natCast] <;> omega
  have hd1 : 1 ≤ d := by omega
  have hs (g k : ℚ) (sg : sizeQ g ≤ I4.SGam d) (sk : sizeQ k ≤ I4.SKap tab)
      (ag : |g| ≤ 2) (ak : |k| ≤ I4.Kmax tab) :
      (sizeQ g + sizeQ k + 1) ^ 2 ≤ (R + R + 1) ^ 2 ∧
      sizeQ (g * k) ≤ R ∧ |g * k| ≤ (R : ℚ) := by
    refine ⟨Nat.pow_le_pow_left (by omega) _, (sizeQ_mul_le _ _).trans (by omega), ?_⟩
    rw [abs_mul]
    exact (mul_le_mul ag ak (abs_nonneg _) (by norm_num)).trans hk
  have A := hs _ _ (I4.sizeQ_gamA_le P cmp t) (I4.sizeQ_Kmax_le tab)
    (I4.abs_gamA_le P cmp t) (I4.abs_Kmax_le tab hd1)
  have B := hs _ _ (I4.sizeQ_gamB_le P t) (I4.sizeQ_Kmax_le tab)
    (I4.abs_gamB_le P t) (I4.abs_Kmax_le tab hd1)
  have D (c : Bool) := hs _ _ (I4.sizeQ_gamA_le P cmp t) (I4.sizeQ_Q0_le tab cmp c)
    (I4.abs_gamA_le P cmp t) (I4.abs_Q0_le tab hd1 cmp c)
  have one (s h s₀ : ℕ) (ℓ : Letter d) (step : Bool) (sel : Bool → SpecSel d) (g : ℚ)
      (hs : s ≤ R) (hh : h ≤ R) (hs₀ : s₀ ≤ R) (bg : sizeQ g ≤ R ∧ |g| ≤ (R : ℚ)) :
      blockBound R (2 * R) (blockCost R) (blockM x s (fun c cp a => do
        let σ ← mulQ g a
        pure ⟨s, h, cp, s₀, ℓ, step, sel c, σ⟩)) := by
    apply blockM_bounds x s hx hs hl hρ hg
    intro c cp a hp sa aa
    simp only [time_bind, val_bind, mulQ, val_charge, time_charge, val_pure, time_pure,
      add_zero, specBound, abs_mul, Nat.cast_mul]
    exact ⟨(Nat.pow_le_pow_left (Nat.add_le_add (Nat.add_le_add bg.1 sa) le_rfl) 2).trans
      (by omega), hp, hh, hs₀, (sizeQ_mul_le _ _).trans (Nat.add_le_add bg.1 sa),
      mul_le_mul bg.2 aa (abs_nonneg _) (by positivity)⟩
  have firstBlock : blockBound R (2 * R) (blockCost R) (blockM x t (fun c cp a => do
      let g ← mulQ (I4.gamA P cmp t) (I4.Q0 d cmp c)
      let σ ← mulQ g a
      pure ⟨t, t, cp, t, ContactAsm.ell0 hd, false, .zero, σ⟩)) := by
    apply blockM_bounds x t hx (by omega) hl hρ hg
    intro c cp a hp sa aa
    obtain ⟨tc, sc, ac⟩ := D c
    simp only [time_bind, val_bind, mulQ, val_charge, time_charge, val_pure, time_pure,
      add_zero, specBound, Nat.cast_mul]
    rw [two_mul ((R + R + 1) ^ 2), abs_mul]
    exact ⟨Nat.add_le_add tc (Nat.pow_le_pow_left (by omega) _), hp, by omega, by omega,
      (sizeQ_mul_le _ _).trans (Nat.add_le_add sc sa),
      mul_le_mul ac aa (abs_nonneg _) (by positivity)⟩
  have hj := joinBlocks _ _ _ _ _ firstBlock
    (one t (t + 1) t (ContactAsm.ell0 hd) false SpecSel.a1 _ (by omega) ht (by omega) A.2)
    (letterBlocks _ (fun ℓ => one (t + 1) (t + 1) t ℓ true (SpecSel.a2 ℓ) _ ht ht (by omega) A.2))
    (one (t - 1) t (t - 1) (ContactAsm.ell0 hd) false SpecSel.b0 _ (by omega) (by omega) (by omega) B.2)
    (letterBlocks _ (fun ℓ => one (t - 1 + 1) t (t - 1) ℓ true (SpecSel.b1 ℓ) _
      (by omega) (by omega) (by omega) B.2))
  simp only [blockBound, termSpecsM, val_bind', time_bind', ha, hb, lettersQM_val, addN, subN,
    val_charge, time_charge, sizeN, mulQ_v, mulQ_time, locC, specCost]
  refine ⟨?_, hj.2⟩
  have := A.1
  have := B.1
  have := hj.1
  have : Nat.size 1 ≤ 1 := size_le_self _
  omega

/-- Cost, bit size and inverse accuracy for the common division (MSARunContactM.lean:451). -/
private def prepBound (R L : ℕ) :=
  let s := sumSz L (R + R)
  let b := 2 * (s + 2) + 1
  L * (2 * (R + R + 2) ^ 2 + (2 * s + 1) ^ 2) + (s + 2 + 1) ^ 2 +
    (R + b + 1) ^ 2 + (R + b) + (L * (R * R) + 1) * R

private theorem prep_bounds {R L : ℕ} (ts : List (TSpec V d))
    (hl : ts.length ≤ L) (hs : ∀ s ∈ ts, specBound R s)
    (η : ℚ) (hη : 0 < η) (he : sizeQ η ≤ R) (hi : ⌈η⁻¹⌉₊ ≤ R) :
    let st := sumL (fun s => CITNM.absQM s.σ) ts
    let den := addQ st.val 1
    let a := divQ η den.val
    0 < a.val ∧ st.time + den.time + a.time + sizeQ a.val + ⌈a.val⁻¹⌉₊ ≤ prepBound R L := by
  let f := fun s : TSpec V d => CITNM.absQM s.σ
  let st := sumL f ts
  have hsize (s) (h : s ∈ ts) : sizeQ (f s).val ≤ R + R := by
    have hσ := (hs s h).2.2.2.1
    rw [show (f s).val = |s.σ| from absQM_val' _]
    rcases le_total 0 s.σ with hp | hn
    · rwa [abs_of_nonneg hp]
    · rwa [abs_of_nonpos hn, sizeQ_neg]
  have htime (s) (h : s ∈ ts) : (f s).time ≤ 2 * (R + R + 2) ^ 2 := by
    exact (CITNM.absQM_time_le _).trans (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (Nat.add_le_add_right (hs s h).2.2.2.1 _) _))
  have ht := sumL_time_sz f ts hl htime hsize
  have hb := sizeQ_sumL_le f ts hsize hl
  have hv : st.val = (ts.map fun s => |s.σ|).sum := by
    simp only [st, f, sumL_val, absQM_val']
  have hp : 0 ≤ st.val := by
    rw [hv]
    apply List.sum_nonneg
    intro z hz
    obtain ⟨s, _, rfl⟩ := List.mem_map.mp hz
    exact abs_nonneg _
  have hu : st.val ≤ ↑(L * (R * R)) := by
    rw [hv]
    refine (List.sum_le_card_nsmul _ (↑(R * R) : ℚ) (fun z hz => ?_)).trans ?_
    · obtain ⟨s, h, rfl⟩ := List.mem_map.mp hz
      exact (hs s h).2.2.2.2
    · rw [List.length_map, nsmul_eq_mul, Nat.cast_mul L]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hl) (by positivity)
  have hd : sizeQ (st.val + 1) ≤ 2 * (sumSz L (R + R) + 2) + 1 := by
    refine (sizeQ_add_le _ _).trans ?_
    rw [sizeQ_one]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.add_le_add_right hb 2)) _
  have hinv : ⌈(η / (st.val + 1))⁻¹⌉₊ ≤ (L * (R * R) + 1) * R := by
    refine Nat.ceil_le.2 ?_
    rw [inv_div, div_eq_mul_inv, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    exact mul_le_mul (add_le_add hu le_rfl) ((Nat.le_ceil _).trans (by exact_mod_cast hi))
      (by positivity) (by positivity)
  simp only [addQ, divQ, val_charge, time_charge, sizeQ_one, prepBound]
  exact ⟨div_pos hη (by change 0 < st.val + 1; positivity),
    Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add ht
      (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.add_le_add_right hb 2) 1) 2))
      (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.add_le_add he hd) 1) 2))
      ((sizeQ_div_le _ _).trans (Nat.add_le_add he hd))) hinv⟩


/-- Use the zero-price dimension bound when materializing block matrices (MSARunContactM.lean:454). -/
private theorem map_and_sum {L J ce : ℕ} (ts : List (TSpec V d))
    (run : TSpec V d → TimeM (ObjRepT V d)) (hl : ts.length ≤ L)
    (h : ∀ s ∈ ts, (run s).time ≤ (ce + 1) * J ∧ (run s).val.r ≤ J ∧
      (run s).val.ent.length ≤ J) :
    (mapL run ts).time + (objSumLM (mapL run ts).val).time ≤
      (ce + 1) * (L * (J + 1) + 1 + L * bsumCost (L * J)) := by
  have hn : (mapL run ts).val.length ≤ L := by simpa only [mapL_val, List.length_map] using hl
  have ho := objSumLM_bounds (mapL run ts).val (S := J) (R := L * J) (fun o ho => by
    rw [mapL_val] at ho
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ho
    exact (h s hs).2) (Nat.mul_le_mul_right _ hn)
  rw [Nat.mul_add (ce + 1)]
  refine Nat.add_le_add ?_ ((ho.2.2.trans (Nat.mul_le_mul_right _ hn)).trans
    (Nat.le_mul_of_pos_left _ (Nat.succ_pos ce)))
  refine (mapL_time_le_mem run ts (fun s hs => (h s hs).1)).trans ?_
  rw [Nat.mul_add (ce + 1), Nat.mul_left_comm (ce + 1) L, Nat.mul_add (ce + 1) J]
  exact Nat.add_le_add (Nat.mul_le_mul hl (Nat.add_le_add_left (by omega) _)) (by omega)

/-- Polynomial budget for one component (MSARunContactM.lean:446). -/
private def componentCost (d a R : ℕ) :=
  let L := specCount d R
  let U := prepBound R L
  let J := (6 * R + U + 2) ^ a
  specCost d R + U + (L * (J + 1) + 1 + L * bsumCost (L * J))

private theorem component_poly (d a b : ℕ) : exB_P1 (fun z => componentCost d a (z + b)) := by
  have pR := exB_P1.var.add (exB_P1.const b)
  have pL : exB_P1 (fun z => specCount d (z + b)) := by
    unfold specCount
    repeat' (first
      | with_reducible exact pR
      | with_reducible apply exB_P1.add
      | with_reducible apply exB_P1.mul
      | with_reducible apply exB_P1.const)
  have pU : exB_P1 (fun z => prepBound (z + b) (specCount d (z + b))) := by
    unfold prepBound sumSz
    repeat' (first
      | with_reducible exact pL | with_reducible exact pR
      | with_reducible apply exB_P1.add | with_reducible apply exB_P1.mul
      | with_reducible apply exB_P1.pow | with_reducible apply exB_P1.size
      | with_reducible apply exB_P1.const)
  unfold componentCost specCost blockCost bsumCost
  repeat' (first
    | with_reducible exact pU | with_reducible exact pL | with_reducible exact pR
    | with_reducible apply exB_P1.add | with_reducible apply exB_P1.mul
    | with_reducible apply exB_P1.pow | with_reducible apply exB_P1.const)

/-- Time of both contact components (MSARunNodes.lean:292). -/
theorem contactQEM_time_proof (Hcv : U_citNM_val) (Hct : U_citNM_time) {rt : ℕ}
    (tab : LocalTable d rt) (hd : 2 ≤ d) (kθ kp : ℕ) : ∃ C : ℕ, ∀ (kc ceK cL N K Ns mm B : ℕ)
      (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d)
      (tabs : ℕ → PublicTable V d) (sEs : (t : ℕ) → SuppEnum (tabs t))
      (lawT : ℕ → Option V → V → Letter d → List V → TimeM ℚ) (Lv : ℕ) (x : LPair V d Lv)
      (t : ℕ) (η : ℚ) (ρ : ℕ), 0 < η →
      (∀ t' (i : Fin (tabs t').k) j q c ℓ T, (lawT i.val q c ℓ T).val = (tabs t').law i j q c ℓ T ∧
        (lawT i.val q c ℓ T).time ≤ cL) →
      (∀ t' t'', (tabs t').k = (tabs t'').k) →
      (∀ t' i j q c ℓ, ((sEs t').L i j q c ℓ).length ≤ N) →
      (∀ t', TabBound (tabs t') K Ns mm B) →
      (∀ t' : Fin Lv, (x.1 t').gauge ≤ ρ ∧ (x.2 t').gauge ≤ ρ) →
      (contactQEM ⟨kθ, kp, kc⟩ (Fintype.card V) ceK (locC tab) hd P.S.card P tabs sEs lawT x t
          η).time ≤
        (ceK + 1) * (Fintype.card V + tabW d K Ns mm B + (N + 2) ^ (2 * K + 2) + x.1.size +
          x.2.size + ρ + Lv + t + sizeQ η + ⌈η⁻¹⌉₊ + cL + 2) ^ C := by
  obtain ⟨a, ha⟩ := jtermQM_time_proof Hcv Hct tab kθ kp
  let b := 8 + I4.SGam d + I4.SKap tab + ⌈2 * I4.Kmax tab⌉₊ +
    Nat.size d.factorial + 1 + sizeQ (-2)
  have hp := component_poly d a b
  obtain ⟨C, hC⟩ := hp.add hp
  refine ⟨C, ?_⟩
  intro kc ceK cL N K Ns mm B V _ _ P tabs sEs lawT Lv x t η ρ hη hT hk hlen htb hg
  let p : Prec := ⟨kθ, kp, kc⟩
  let Z := Fintype.card V + tabW d K Ns mm B + (N + 2) ^ (2 * K + 2) + x.1.size +
    x.2.size + ρ + Lv + t + sizeQ η + ⌈η⁻¹⌉₊ + cL
  let R := Z + b
  let L := specCount d R
  let U := prepBound R L
  let J := (6 * R + U + 2) ^ a
  have base : Z + 8 ≤ R := by unfold R b; omega
  have hn : P.S.card ≤ R := (Finset.card_le_univ _).trans (by unfold Z at base; omega)
  have hK : 2 * I4.Kmax tab ≤ (R : ℚ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr
    (by unfold R b; omega))
  have component (cmp : Bool) :
      (compQM p (Fintype.card V) ceK (locC tab) hd P.S.card P tabs sEs lawT x t η cmp).time ≤
        (ceK + 1) * componentCost d a R := by
    let specs := termSpecsM (locC tab) hd P.S.card x t cmp
    have hb : blockBound R L (specCost d R) specs := by
      unfold Z at base
      exact termSpecsM_bounds tab hd P x t cmp (by omega) (by omega) (by omega) (by omega) hn
        (by unfold R b; omega) hK (by unfold R b; omega) (by unfold R b; omega) hg
    obtain ⟨hspec, hl, hs⟩ := hb
    let st := sumL (fun s : TSpec V d => CITNM.absQM s.σ) specs.val
    let den := addQ st.val 1
    let q := divQ η den.val
    have hq : 0 < q.val ∧ st.time + den.time + q.time + sizeQ q.val + ⌈q.val⁻¹⌉₊ ≤ U := by
      unfold Z at base
      exact prep_bounds specs.val hl hs η hη (by omega) (by omega)
    let run := fun ce (s : TSpec V d) => jtermQM p (Fintype.card V) ce P rt tabs sEs lawT t
      s.tK s.h s.cp s.s₀ s.ℓs s.useStep ((locC tab).spec cmp s.sel) s.σ q.val
    have term (ce : ℕ) (s) (hm : s ∈ specs.val) : (run ce s).time ≤ (ce + 1) * J := by
      refine (ha kc ce cL N K Ns mm B V P tabs sEs lawT t s.tK s.h s.cp s.s₀ s.ℓs s.useStep
        cmp s.sel s.σ q.val hq.1 hT hk hlen htb).trans (Nat.mul_le_mul_left _ ?_)
      apply Nat.pow_le_pow_left
      obtain ⟨hcp, hh, hs₀, hσ, _⟩ := hs s hm
      have := hq.2
      unfold Z at base
      omega
    have hout := map_and_sum (J := J) (ce := ceK) specs.val (run ceK) hl fun s hm => by
      have hz : (run 0 s).time ≤ J := by simpa only [zero_add, one_mul] using term 0 s hm
      have hdims := jtermQM_dims Hcv p ceK P rt tabs sEs lawT
        (fun v i j r c ℓ T => (hT v i j r c ℓ T).1) hk t s.tK s.h s.cp s.s₀ s.ℓs s.useStep
        ((locC tab).spec cmp s.sel) s.σ q.val
      exact ⟨term ceK s hm, hdims.1.trans hz, hdims.2.trans hz⟩
    have hpre : specs.time + (st.time + den.time + q.time) ≤ specCost d R + U :=
      Nat.add_le_add hspec (((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)).trans hq.2)
    have htotal := Nat.add_le_add (hpre.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos ceK))) hout
    rw [← Nat.mul_add, Nat.add_assoc specs.time, Nat.add_assoc (st.time + den.time),
      Nat.add_assoc st.time den.time] at htotal
    simp only [compQM, time_bind']
    exact htotal
  simp only [contactQEM, time_bind', time_pure, add_zero]
  refine (Nat.add_le_add (component true) (component false)).trans ?_
  rw [← Nat.mul_add]
  exact Nat.mul_le_mul_left _ (hC Z)

end CritFPTAS.MSARun
