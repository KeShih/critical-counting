import CritFPTAS.MSARunDefs
import CritFPTAS.MSATabN_tabRowM_val
import CritFPTAS.MSATabN_tabRowM_time
import CritFPTAS.MSATabN_tabLawM_time
import CritFPTAS.MSATabN_tabEnum_length
import CritFPTAS.MSATabN_tableRes_tabQ
import CritFPTAS.lopercN_extract_bits
import Batteries.Tactic.OpenPrivate

/-! RUN-M T3 uses TM-TIME rows (MSARunNodes.lean:58,263). -/

namespace CritFPTAS.MSARun

open CriticalCounting.Ising.Cost CriticalCounting.Ising.Cost.TimeM
open CriticalCounting.Walks.Cost (flatMapL flatMapL_val flatMapL_time_le hc_mapL_time_le foldlL
  hc_sum_map_le_mul)
open CritFPTAS.KEnum
open CritFPTAS.MSA (MSAConsts TabParams)
open MSA.FPTASInputQ
open MSATab
open LOPerc.N (exB_P1)

open private ballLM_val from CritFPTAS.MSATabN_tabRowM_val
open private ballLM_time from CritFPTAS.MSATabN_tabRowM_time
open private Zb Y_le_Zb exp_le_Zb Zb_pow_eq from CritFPTAS.MSATabN_tabLawM_time
open private revTableC_res reqTableC_res shiftTableC_TupleLenLE from CritFPTAS.MSATabN_tableRes_tabQ

set_option quotPrecheck false in
local notation "U_tabRowM_time" =>
  (∀ {d : ℕ} (tp : TabParams), ∃ C : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V]
    (P : DirectedProblem V d) (n : ℕ) (q : ℚ) (p : Option V) (c : V) (ℓ : Letter d),
    (MSATab.tabRowM tp P n q p c ℓ).time ≤
      (Fintype.card V + n + sizeQ q + 2) ^ C * (d + 2) ^ (C * MSATab.kOf tp n q))

variable {d : ℕ}

/-- Bounds for the charged comparison in MSARunDefs.lean:194. -/
private theorem maxNM_bounds {a b B : ℕ} (ha : a ≤ B) (hb : b ≤ B) :
    (maxNM a b).time ≤ 2 * B + 1 ∧ (maxNM a b).val ≤ B := by
  have hsa : sizeN a ≤ a := size_le_self a
  have hsb : sizeN b ≤ b := size_le_self b
  simp only [maxNM, time_bind, val_bind, ltN_time]
  split <;> simp only [time_pure, val_pure] <;> omega

/-- A running maximum with a bound on each visited entry (MSARunDefs.lean:199,216–223). -/
private theorem scanMax_bounds {α : Type} (f : α → TimeM ℕ) {B T M : ℕ} (l : List α)
    (hl : l.length ≤ M) (hf : ∀ x ∈ l, (f x).time ≤ T ∧ (f x).val ≤ B) :
    let r := foldlL (fun a x => do let b ← f x; maxNM a b) 0 l
    r.time ≤ M * (T + 2 * B + 2) + 1 ∧ r.val ≤ B := by
  let step := fun a x => do let b ← f x; maxNM a b
  suffices h : ∀ a, a ≤ B → (foldlL step a l).time ≤ l.length * (T + 2 * B + 2) + 1 ∧
      (foldlL step a l).val ≤ B from
    ⟨(h 0 (Nat.zero_le _)).1.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ hl) _),
      (h 0 (Nat.zero_le _)).2⟩
  clear hl
  induction l with
  | nil => intro a ha; exact ⟨by simp [foldlL], ha⟩
  | cons x xs ih =>
    intro a ha
    obtain ⟨ht, hv⟩ := hf x List.mem_cons_self
    obtain ⟨hc, hb⟩ := maxNM_bounds ha hv
    obtain ⟨hr, hs⟩ := ih (fun y hy => hf y (List.mem_cons_of_mem _ hy)) (step a x).val hb
    refine ⟨?_, hs⟩
    have hstep : (step a x).time ≤ T + 2 * B + 1 := by
      simp only [step, time_bind]
      omega
    simp only [foldlL, time_bind, time_charge, List.length_cons]
    rw [Nat.succ_mul]
    omega

/-- Uniform tuple bound without accuracy or degree assumptions (MSATabDefs.lean:464). -/
private theorem tabTuple_bound {V : Type} [Fintype V] [DecidableEq V]
    (tp : TabParams) (P : DirectedProblem V d) (n : ℕ) (q : ℚ) {B : ℕ}
    (hH : tp.CH * kOf tp n q + 1 ≤ B) (hQ : tp.CQ * kOf tp n q + 1 ≤ B)
    (h₁ : (d + 2) ^ tp.r₁ ≤ B) (hR : (d + 2) ^ (tp.R + 1) ≤ B) :
    (tabQ tp V P 0 n q 0).tab.TupleLenLE B := by
  let H := tp.CH * kOf tp n q
  let Q := tp.CQ * kOf tp n q
  obtain ⟨_, hr⟩ := revTableC_res d tp.κ tp.c
  obtain ⟨-, tr, sr, br⟩ := hr P H
  obtain ⟨-, tq, sq, bq⟩ := reqTableC_res P tp.B Q
  have ball := ContactAsm.N.ballReadQ_TupleLenLE (@ContactAsm.ballL_sub_final d) P
  have x := tr.mono hH
  have y := tq.mono hQ
  have base : (readBaseC P H tp.κ tp.c tp.B Q tp.r₁).TupleLenLE B :=
    AH.TupleLenLE_append_same (AH.TupleLenLE_append_same (AH.TupleLenLE_append_same
      (AH.TupleLenLE_append_same (AH.TupleLenLE_append_same x y) y) y) y) ((ball _).mono h₁)
  have sd := PublicTable.SuppCardLE_append _ _ (PublicTable.SuppCardLE_append _ _
    (PublicTable.SuppCardLE_append _ _ (PublicTable.SuppCardLE_append _ _
      (PublicTable.SuppCardLE_append _ _ sr sq) sq) sq) sq)
    (ContactAsm.N.ballReadQ_SuppCardLE P tp.r₁)
  have bd := PublicTable.LawBitsLE_append _ _ (PublicTable.LawBitsLE_append _ _
    (PublicTable.LawBitsLE_append _ _ (PublicTable.LawBitsLE_append _ _
      (PublicTable.LawBitsLE_append _ _ br bq) bq) bq) bq)
    (ContactAsm.N.ballReadQ_LawBitsLE P tp.r₁)
  have dummy := (AH.dummyTable_res P _ base sd bd).2.1
  have read := AH.TupleLenLE_append_same base dummy
  have shifted := shiftTableC_TupleLenLE P _ read
  have z := (ball _).mono hR
  exact AH.TupleLenLE_append_same (AH.TupleLenLE_append_same read z)
    (AH.TupleLenLE_append_same (AH.TupleLenLE_append_same (AH.TupleLenLE_append_same read shifted) z) z)

set_option maxHeartbeats 800000 in
/-- Collection and scan costs from uniform bounds on all rows and balls (MSARunDefs.lean:208). -/
private theorem matTabsM_bound :
    ∃ A : ℕ, ∀ (B : ℕ) (tp : TabParams) (Rb : ℕ) (V : Type) [Fintype V] [DecidableEq V]
      (P : DirectedProblem V d) (vs : List V) (n : ℕ) (q : ℚ),
      vs.length + 1 ≤ B → (lettersQM d).time ≤ B → (lettersQM d).val.length ≤ B →
      (∀ p c ℓ, (tabRowM tp P n q p c ℓ).time ≤ B ∧
        (tabRowM tp P n q p c ℓ).val.length ≤ B ∧
        ∀ L ∈ (tabRowM tp P n q p c ℓ).val, L.length ≤ B ∧ ∀ T ∈ L, T.length ≤ B) →
      (∀ p c, (ballLM P Rb p c).time ≤ B ∧ (ballLM P Rb p c).val.length ≤ B) →
      (matTabsM tp P vs n q Rb).time + (matTabsM tp P vs n q Rb).val.1.1 +
        (matTabsM tp P vs n q Rb).val.1.2 ≤ (B + 2) ^ A := by
  let loop := fun m t : ℕ => m * (t + 1) + 1
  let scan := fun b m t : ℕ => m * (t + 2 * b + 2) + 1
  have cost : exB_P1 (fun b =>
      let rc := loop b (loop b (loop b b))
      let bc := loop b (loop b b)
      let kt := scan b (b * (b * b)) (b + 1)
      let mr := scan b (b * (b * b)) (scan b b (scan b b (b + 1)))
      let mb := scan b (b * b) (b + 1)
      (b + (b + (3 + (rc + (bc + (kt + (mr + (mb + (2 * b + 1))))))))) + b + b) := by
    dsimp only [loop, scan]
    repeat' (first
      | with_reducible exact exB_P1.var
      | with_reducible apply exB_P1.add
      | with_reducible apply exB_P1.mul
      | with_reducible apply exB_P1.const)
  obtain ⟨A, hA⟩ := cost
  refine ⟨A, ?_⟩
  intro B tp Rb V _ _ P vs n q hv ht hl hr hb
  let ls := (lettersQM d).val
  let os := mapL (fun v => pure (some v)) vs
  let opts := catM [[none], os.val]
  have hos : os.time ≤ B := by simpa [os, mapL_time] using hv
  have hopts : opts.val.length ≤ B := by
    simpa [opts, catM, flatMapL_val, os, mapL_val, add_comm] using hv
  have hvs : vs.length ≤ B := by omega
  have inc {m t : ℕ} (hm : m ≤ B) : loop m t ≤ loop B t :=
    Nat.add_le_add_right (Nat.mul_le_mul_right _ hm) _
  let rows := flatMapL (fun p => flatMapL (fun c =>
    mapL (tabRowM tp P n q p c) ls) vs) opts.val
  let balls := flatMapL (fun p => mapL (ballLM P Rb p) vs) opts.val
  have tr : rows.time ≤ loop B (loop B (loop B B)) := by
    refine (flatMapL_time_le _ (c := loop B (loop B B)) ?_ _).trans (inc hopts)
    intro p
    refine (flatMapL_time_le _ (c := loop B B) ?_ _).trans (inc hvs)
    intro c
    exact (hc_mapL_time_le _ (fun ℓ => (hr p c ℓ).1) _).trans (inc hl)
  have tb : balls.time ≤ loop B (loop B B) := by
    refine (flatMapL_time_le _ (c := loop B B) ?_ _).trans (inc hopts)
    intro p
    exact (hc_mapL_time_le _ (fun c => (hb p c).1) _).trans (inc hvs)
  have lr : rows.val.length ≤ B * (B * B) := by
    simp only [rows, flatMapL_val, mapL_val, List.length_flatMap]
    refine (hc_sum_map_le_mul _ _ (c := B * B) ?_).trans (Nat.mul_le_mul_right _ hopts)
    intro p _
    refine (hc_sum_map_le_mul _ _ (c := B) ?_).trans (Nat.mul_le_mul_right _ hvs)
    intro c _
    simpa only [List.length_map] using hl
  have lb : balls.val.length ≤ B * B := by
    simp only [balls, flatMapL_val, mapL_val, List.length_flatMap]
    refine (hc_sum_map_le_mul _ _ (c := B) ?_).trans (Nat.mul_le_mul_right _ hopts)
    intro p _
    simpa only [List.length_map] using hvs
  have rows_ok : ∀ r ∈ rows.val, r.length ≤ B ∧
      ∀ L ∈ r, L.length ≤ B ∧ ∀ T ∈ L, T.length ≤ B := by
    simp only [rows, flatMapL_val, mapL_val, List.mem_flatMap, List.mem_map]
    rintro _ ⟨p, -, c, -, ℓ, -, rfl⟩
    exact (hr p c ℓ).2
  have len {α : Type} (L : List α) (h : L.length ≤ B) :
      (lengthL L).time ≤ B + 1 ∧ (lengthL L).val ≤ B := ⟨Nat.add_le_add_right h 1, h⟩
  have kt := scanMax_bounds lengthL rows.val lr (fun r h => len r (rows_ok r h).1)
  have mb := scanMax_bounds lengthL balls.val lb (B := B) (T := B + 1) (by
    simp only [balls, flatMapL_val, mapL_val, List.mem_flatMap, List.mem_map]
    rintro _ ⟨p, -, c, -, rfl⟩
    exact len _ (hb p c).2)
  let inner := fun row : List (List (List V)) =>
    foldlL (fun a L => do let b ← maxLenM L; maxNM a b) 0 row
  have mr := scanMax_bounds inner rows.val lr (B := B) (T := scan B B (scan B B (B + 1))) (by
    intro r h
    obtain ⟨hrl, hL⟩ := rows_ok r h
    refine scanMax_bounds maxLenM r hrl (T := scan B B (B + 1)) ?_
    intro L h
    obtain ⟨hl, ht⟩ := hL L h
    exact scanMax_bounds lengthL L hl (fun T h => len T (ht T h)))
  have mm := maxNM_bounds mr.2 mb.2
  refine le_trans ?_ (hA B)
  simp only [matTabsM, time_bind, val_bind, time_pure, val_pure, Nat.add_zero]
  have scans := Nat.add_le_add kt.1 (Nat.add_le_add mr.1 (Nat.add_le_add mb.1 mm.1))
  have tables := Nat.add_le_add tr (Nat.add_le_add tb scans)
  have time := Nat.add_le_add ht (Nat.add_le_add hos
    (Nat.add_le_add (show opts.time ≤ 3 from le_rfl) tables))
  exact Nat.add_le_add (Nat.add_le_add time kt.2) mm.2

set_option maxHeartbeats 800000 in
/-- TABLE-M materialization time and the two returned maxima (MSARunNodes.lean:263). -/
theorem matTabsM_time_proof (Hrow : U_tabRowM_time) (tp : TabParams) (Rb : ℕ) :
    ∃ C : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (vs : List V)
      (n : ℕ) (q : ℚ),
      (matTabsM tp P vs n q Rb).time + (matTabsM tp P vs n q Rb).val.1.1 +
          (matTabsM tp P vs n q Rb).val.1.2 ≤
        (Fintype.card V + vs.length + n + sizeQ q + 2) ^ C * (d + 2) ^ (C * MSATab.kOf tp n q) := by
  obtain ⟨R, hrow⟩ := @Hrow d tp
  obtain ⟨E, henum⟩ := tabEnum_length_proof (d := d) tp
  obtain ⟨A, hA⟩ := matTabsM_bound (d := d)
  let fixed := (lettersQM d).time + (lettersQM d).val.length + (27 + 12 * nL d) +
    (d + 2) ^ tp.r₁ + (d + 2) ^ (tp.R + 1) + (d + 2) ^ Rb
  let ball := (44 * Rb + 10) * (d + 2) ^ (2 * Rb)
  let budget := fun z : ℕ => fixed + z + (tp.CH * z + 1) + (tp.CQ * z + 1) +
    z ^ R + E * z ^ E + ball * (z ^ (2 * d + 6)) ^ 2
  have poly : exB_P1 budget := by
    unfold budget
    repeat' (first
      | with_reducible exact exB_P1.var
      | with_reducible apply exB_P1.add
      | with_reducible apply exB_P1.mul
      | with_reducible apply exB_P1.pow
      | with_reducible apply exB_P1.const)
  obtain ⟨C, hC⟩ := (poly.add (exB_P1.const 2)).pow A
  refine ⟨2 * C, ?_⟩
  intro V _ _ P vs n q
  -- Include all positions in vs, even when the same vertex occurs repeatedly.
  let Z := Zb d tp (V ⊕ Fin vs.length) n q
  have hY : Fintype.card V + vs.length + n + sizeQ q + 2 ≤ Z := by
    simpa only [Fintype.card_sum, Fintype.card_fin] using
      Y_le_Zb d tp (V ⊕ Fin vs.length) n q
  have he : (d + 2) ^ kOf tp n q ≤ Z := exp_le_Zb d tp (V ⊕ Fin vs.length) n q
  have hk : kOf tp n q ≤ Z := (KEnum2.N.le_pow_self (by omega : 2 ≤ d + 2) _).trans he
  have hZ : Z + 2 ≤ Z ^ 2 := by nlinarith only [show 2 ≤ Z by omega]
  have hz (a : ℕ) : Z ^ a =
      (Fintype.card V + vs.length + n + sizeQ q + 2) ^ a * (d + 2) ^ (a * kOf tp n q) := by
    simpa only [Fintype.card_sum, Fintype.card_fin] using
      Zb_pow_eq d tp (V ⊕ Fin vs.length) n q a
  rw [← hz, pow_mul]
  refine le_trans ?_ ((hC Z).trans (Nat.pow_le_pow_left hZ C))
  let B := budget Z
  have hf : fixed ≤ B := by unfold B budget; omega
  have hH : tp.CH * kOf tp n q + 1 ≤ B :=
    (Nat.add_le_add_right (Nat.mul_le_mul_left tp.CH hk) 1).trans (by unfold B budget; omega)
  have hQ : tp.CQ * kOf tp n q + 1 ≤ B :=
    (Nat.add_le_add_right (Nat.mul_le_mul_left tp.CQ hk) 1).trans (by unfold B budget; omega)
  have ht := tabTuple_bound tp P n q hH hQ (by unfold fixed at hf; omega)
    (by unfold fixed at hf; omega)
  refine hA B tp Rb V P vs n q (by unfold B budget; omega)
    (by unfold fixed at hf; omega) (by unfold fixed at hf; omega) ?_ ?_
  · intro p c ℓ
    refine ⟨(hrow V P n q p c ℓ).trans (le_trans ?_ (show Z ^ R ≤ B by unfold B budget; omega)), ?_⟩
    · rw [hz]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _)
    rw [tabRowM_val_proof tp V P 0 n q 0 p c ℓ]
    refine ⟨by rw [List.length_ofFn, tabQ_k_eq]; unfold fixed at hf; omega, ?_⟩
    intro L hL
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hL
    refine ⟨(henum V P 0 n q 0 i p c ℓ).trans ?_, fun T hT => ht i 0 p c ℓ T ?_⟩
    · rw [Nat.mul_comm E (kOf tp n q), pow_mul]
      exact (Nat.mul_le_mul_left E (Nat.pow_le_pow_left he E)).trans (by unfold B budget; omega)
    · exact ((tabQ tp V P 0 n q 0).enum.mem_iff i 0 p c ℓ T).1 hT
  · intro p c
    refine ⟨(ballLM_time P Rb p c).trans ?_, ?_⟩
    · have hg := KEnum2.N.gT_le_pow V d Z (by omega)
      exact (Nat.mul_le_mul_left ball (Nat.pow_le_pow_left hg 2)).trans (by unfold B budget; omega)
    · rw [ballLM_val]
      exact (ContactAsm.N.ballL_length_le (@ContactAsm.ballL_sub_final d) P Rb p c).trans
        (by unfold fixed at hf; omega)

#print axioms matTabsM_time_proof

end CritFPTAS.MSARun
