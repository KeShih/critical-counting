import CritFPTAS.MSARunN_jLawM_val
import CritFPTAS.MSARunN_schedM_val
import CritFPTAS.MSATabN_tabLawM_time

/-! RUN-M T5 uses CN-M1 and CN-M2 (MSARunNodes.lean:31,39). -/

set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

namespace CritFPTAS.MSARun

open CriticalCounting.Ising.Cost CriticalCounting.Ising.Cost.TimeM
open CriticalCounting.Walks.Cost
open CriticalCounting.Walks.Solve (readM readV tabM tabM_val readM_val readV_val)
open CritFPTAS.KEnum
open CritFPTAS.MSA (MSAConsts TabParams)
open MSA.FPTASInputQ
open LOPerc.N (exB_P1 lmoT_tabM_le)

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

variable {d : ℕ}

local macro "jt_poly" : tactic => `(tactic|
  repeat' (first
    | with_reducible exact exB_P1.var
    | with_reducible apply exB_P1.add
    | with_reducible apply exB_P1.mul
    | with_reducible apply exB_P1.pow
    | with_reducible apply exB_P1.size
    | with_reducible apply exB_P1.const))

namespace JT

open CritFPTAS.EngA (gT slotM slotM_time memSM_time)
open CritFPTAS.ContactAsm

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The trial at index 12 of TABLE-M executes the ball callback (MSATabMirror.lean:412). -/
private theorem ball_cost (rt : ℕ) : ∃ C : ℕ, ∀ {V : Type} [Fintype V] [DecidableEq V]
    (P : DirectedProblem V d) (p : Option V) (c : V) (_ : Letter d) (T : List V),
    (MSATab.ballLawM P (rt + 2) p c T).time ≤ (Fintype.card V + 3) ^ C := by
  let tp : TabParams := ⟨0, 0, 0, 0, rt + 1, 0, 0, 0, 0, [], []⟩
  obtain ⟨C, hC⟩ := MSATab.tabLawM_time_bounded (d := d) tp
  refine ⟨C, ?_⟩
  intro V _ _ P p c ℓ T
  have h := hC V P 0 0 12 (by omega) p c ℓ T
  refine le_trans (b := (MSATab.tabLawM tp P 0 0 12 p c ℓ T).time) ?_ ?_
  · simp only [MSATab.tabLawM, time_bind, ltN_val, subN, addN, val_charge, eqN_val,
      show ¬ (12 : ℕ) < 12 by omega, Nat.sub_self, decide_false, decide_true,
      Bool.false_eq_true, ↓reduceIte, tp, show rt + 1 + 1 = rt + 2 by rfl]
    omega
  · simpa [MSATab.kOf, tp, sizeQ_zero] using h

private theorem law_cost (P : DirectedProblem V d)
    (lawT : ℕ → Option V → V → Letter d → List V → TimeM ℚ)
    (k R s i j L A : ℕ) (p : Option V) (c : V) (ℓ ℓs : Letter d) (T : List V)
    (ht : ∀ i < k, ∀ a, (lawT i p c a T).time ≤ L)
    (hb : (MSATab.ballLawM P R p c T).time ≤ A) :
    (jLawM P lawT k R s ℓs i j p c ℓ T).time ≤ 3 * (i + k + 1) + s + 1 + L + A := by
  have hi : sizeN i ≤ i := size_le_self _
  have hk : sizeN k ≤ k := size_le_self _
  have hi' : sizeN (i - k) ≤ i - k := size_le_self _
  have hs : sizeN s ≤ s := size_le_self _
  simp only [jLawM, apply_ite TimeM.time, time_bind, ltN_time, ltN_val, decide_eq_true_eq, subN, val_charge,
    time_charge, eqC_time]
  split
  · have := ht i (by assumption) ℓ
    omega
  · split
    · have := ht (i - k) (by assumption) ℓs
      have := ht (i - k) (by assumption) ℓ
      split <;> omega
    · omega

private theorem joint_length (P : DirectedProblem V d) (R s N : ℕ) (ℓs : Letter d)
    {U W : PublicTable V d} (u : SuppEnum U) (w : SuppEnum W)
    (hu : ∀ i t p c ℓ, (u.L i t p c ℓ).length ≤ N)
    (hw : ∀ i t p c ℓ, (w.L i t p c ℓ).length ≤ N) :
    ∀ i t p c ℓ, ((seAppend u (seAppend (seSubst w s ℓs) (seBall P R))).L i t p c ℓ).length
      ≤ N + 1 := by
  have app {A B : PublicTable V d} {a : SuppEnum A} {b : SuppEnum B}
      (h₁ : ∀ i t p c ℓ, (a.L i t p c ℓ).length ≤ N + 1)
      (h₂ : ∀ i t p c ℓ, (b.L i t p c ℓ).length ≤ N + 1) :
      ∀ i t p c ℓ, ((seAppend a b).L i t p c ℓ).length ≤ N + 1 := by
    intro i
    refine Fin.addCases (fun j t p c ℓ => ?_) (fun j t p c ℓ => ?_) i
    · simpa [seAppend] using h₁ j t p c ℓ
    · simpa [seAppend] using h₂ j t p c ℓ
  exact app (fun i t p c ℓ => (hu i t p c ℓ).trans (Nat.le_succ _))
    (app (fun i t p c ℓ => (hw i t p c (if t = s then ℓs else ℓ)).trans (Nat.le_succ _))
      (fun _ _ _ _ _ => Nat.succ_le_succ (Nat.zero_le _)))

/-- The extra ball trial costs a fixed power of the enumeration bound (IntegT4KDB.lean:229). -/
private theorem joint_table (P : DirectedProblem V d) (R s N : ℕ) (ℓs : Letter d)
    {U W : PublicTable V d} {K Ns mm B X : ℕ}
    (hu : TabBound U K Ns mm B) (hw : TabBound W K Ns mm B) (hkw : W.k = U.k)
    (ht : tabW d K Ns mm B ≤ X) (hn : (N + 2) ^ (2 * K + 2) ≤ X) :
    ∃ K' Ns' mm' B' : ℕ,
      TabBound (U.append ((I4.substTab W s ℓs).append (ballReadQ P R))) K' Ns' mm' B' ∧
      tabW d K' Ns' mm' B' ≤ (X + 2) ^ (3 + qEff d ^ (d + 2) ^ R) + X := by
  by_cases hz : U.k = 0
  · obtain ⟨k, n, m, b, h, h'⟩ := tabBound_jointQ_final P R P.root ℓs
      (k₀ := 0) (by omega : U.k ≤ 0) (by omega : W.k ≤ 0) hu hw s ℓs
    refine ⟨k, n, m, b, h, h'.trans ?_⟩
    simp only [mul_zero, zero_add, one_mul]
    exact (Nat.pow_le_pow_left (Nat.add_le_add_right ht 2) _).trans (Nat.le_add_right _ _)
  have hk := hu.1
  have hN : 1 ≤ Ns := I4.one_le_of_SuppCardLE hu.2.1 (by omega) P.root ℓs
  let D := (d + 2) ^ R
  let q := qEff d
  have hq : 1 ≤ q := I4.qEff_pos d
  refine ⟨2 * K + 1, Ns, mm + D, B, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · change U.k + (W.k + 1) ≤ _
    omega
  · refine I4.SuppCardLE_mono' (PublicTable.SuppCardLE_append _ _ hu.2.1
      (PublicTable.SuppCardLE_append _ _ (I4.substTab_SuppCardLE hw.2.1 s ℓs)
        (ContactAsm.N.ballReadQ_SuppCardLE P R))) ?_
    omega
  · have hh := PublicTable.TupleLenLE_append _ _ hu.2.2.1
      (PublicTable.TupleLenLE_append _ _ (I4.substTab_TupleLenLE hw.2.2.1 s ℓs)
        (ContactAsm.N.ballReadQ_TupleLenLE (@ballL_sub_final d) P R))
    exact fun i j p c ℓ T hT => (hh i j p c ℓ T hT).trans (by unfold D; omega)
  · simpa using PublicTable.LawBitsLE_append _ _ hu.2.2.2
      (PublicTable.LawBitsLE_append _ _ (I4.substTab_LawBitsLE hw.2.2.2 s ℓs)
        (ContactAsm.N.ballReadQ_LawBitsLE P R))
  · unfold tabW at ht ⊢
    refine Nat.add_le_add ?_ (by omega)
    have hqD := KEnum2.N.le_pow_self (show 2 ≤ N + 2 by omega) (q ^ D)
    have h3 : 2 * K + 1 ≤ K * 3 := by omega
    calc
      _ ≤ Ns ^ (K * 3) * q ^ (K * mm * 3 + D * (2 * K + 2)) :=
        Nat.mul_le_mul (Nat.pow_le_pow_right hN h3)
          (Nat.pow_le_pow_right hq (by
            have := Nat.mul_le_mul_right mm h3
            have := Nat.mul_le_mul_left D (show 2 * K + 1 ≤ 2 * K + 2 by omega)
            nlinarith))
      _ = (Ns ^ K * q ^ (K * mm)) ^ 3 * (q ^ D) ^ (2 * K + 2) := by
        rw [pow_add, pow_mul Ns, pow_mul q (K * mm), pow_mul q D, mul_pow, mul_assoc]
      _ ≤ (X + 2) ^ 3 * ((N + 2) ^ (q ^ D)) ^ (2 * K + 2) := Nat.mul_le_mul
        (Nat.pow_le_pow_left (by unfold q; omega) _) (Nat.pow_le_pow_left hqD _)
      _ = (X + 2) ^ 3 * ((N + 2) ^ (2 * K + 2)) ^ (q ^ D) := by
        rw [← pow_mul, ← pow_mul, mul_comm (q ^ D)]
      _ ≤ _ := by
        rw [pow_add (X + 2) 3]
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)


/-- CN-G6's explicit estimate also works for degree one (citnN_citN_size.lean:404). -/
private theorem cit_cost (Hcv : U_citNM_val) (Hct : U_citNM_time) (kθ kp : ℕ) :
    ∃ C : ℕ, ∀ (kc ce L N X : ℕ) {V : Type} [Fintype V] [DecidableEq V]
      (P : DirectedProblem V d) (A : PublicTable V d) (u : SuppEnum A)
      (law : Fin A.k → ℕ → Option V → V → Letter d → List V → TimeM ℚ)
      (h : ℕ) (η : ℚ) {K Ns mm B : ℕ}, 0 < η → CITNM.LawHonest A law L →
      (∀ i j q c ℓ, (u.L i j q c ℓ).length ≤ N) → TabBound A K Ns mm B →
      Fintype.card V ≤ X → tabW d K Ns mm B ≤ X → (N + 1) ^ A.k ≤ X →
      h ≤ X → sizeQ η ≤ X → ⌈η⁻¹⌉₊ ≤ X → L ≤ X →
      let m := CITNM.citNM ⟨kθ, kp, kc⟩ (Fintype.card V) ce P A u law h η
      m.time ≤ (ce + 1) * (X + 2) ^ C ∧ m.val.size ≤ (X + 2) ^ C := by
  obtain ⟨a, ha⟩ := @Hct d kθ kp
  let Y (X : ℕ) := 64 * (X + 2) ^ 2 * (X + 1) * (X + 1)
  let M (X : ℕ) := (8 * (X + 1) * (2 * Y X) ^ (((kθ + 1) * (4 * kp + kθ + 9)) * 5) *
    Y X ^ ((2 * kp + 4) * 2)) ^ 2 + 1
  let Z (X : ℕ) := ((X + 1) * X + 1) * M X + (X + 1) * X * Fintype.card (Letter d) *
    (X + 1) + X + Y X + 2
  have hb : exB_P1 (fun X => (X + X + X + X + X + X + X + 2) ^ a + Z X ^ 13) := by
    unfold Z M Y
    jt_poly
  obtain ⟨C, hC⟩ := hb
  refine ⟨C, ?_⟩
  intro kc ce L N X V _ _ P A u law h η K Ns mm B hη hl hlen htb hn hw he hh hq hi hL
  have hcx := hC X
  dsimp only
  constructor
  · refine (ha kc ce L N V P A u law h η K Ns mm B hη hl hlen htb).trans
      (Nat.mul_le_mul_left _ (le_trans ?_ hcx))
    refine le_trans ?_ (Nat.le_add_right _ _)
    exact Nat.pow_le_pow_left (by omega) _
  · rw [Hcv _ _ _ _ _ _ (fun i j q c ℓ T => (hl i j q c ℓ T).1)]
    have hx : CITN.Xb (Fintype.card V) h η ≤ Y X := by
      unfold CITN.Xb Y
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_left (Nat.add_le_add_right hn 2) 2)) (Nat.succ_le_succ hh))
        (Nat.succ_le_succ hi)
    have hx1 : 0 < CITN.Xb (Fintype.card V) h η := by
      unfold CITN.Xb
      exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _)
        (pow_pos (Nat.succ_pos _) _)) (Nat.succ_pos _)) (Nat.succ_pos _)
    have hm : (CITN.mkPar ⟨kθ, kp, kc⟩ (Fintype.card V) h η).Mc ≤ M X := by
      refine (CITN.N.citN_size_Mcen_le ⟨kθ, kp, kc⟩ (CITN.Xb (Fintype.card V) h η) h
        hx1).trans ?_
      exact Nat.succ_le_succ (Nat.pow_le_pow_left (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.succ_le_succ hh))
          (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hx) _))
        (Nat.pow_le_pow_left hx _)) 2)
    have hn' := Nat.mul_le_mul (Nat.succ_le_succ hn) hn
    have hr : Fintype.card (CITN.WSt V) * (CITN.mkPar ⟨kθ, kp, kc⟩ (Fintype.card V) h η).Mc
        ≤ ((X + 1) * X + 1) * M X := by
      rw [CITN.N.citN_size_card_WSt]
      exact Nat.mul_le_mul (Nat.succ_le_succ hn') hm
    have hk : (Fintype.card V + 1) * Fintype.card V * Fintype.card (Letter d) *
        (tabW d K Ns mm B + 1) ≤ (X + 1) * X * Fintype.card (Letter d) * (X + 1) :=
      Nat.mul_le_mul (Nat.mul_le_mul_right _ hn') (Nat.succ_le_succ hw)
    refine (CITN.N.citN_size_le_poly _ P A u h η htb (Z X) (Z X) (Z X) (Z X) (Z X)
      (by unfold Z; omega) (by unfold Z; omega) (by unfold Z; omega) (by unfold Z; omega)
      (by unfold Z; omega)).trans ?_
    exact (CITN.N.citN_size_final_poly _ (by unfold Z; omega)).trans
      ((Nat.le_add_left _ _).trans hcx)


private theorem slices {α : Type} {Z : ℕ} (k : ℕ) (l : List α) (hk : k ≤ Z) :
    (takeM k l).time ≤ k * (Z + 2) ∧ (dropM k l).time ≤ k * (Z + 2) := by
  induction k generalizing l with
  | zero => simp [takeM, dropM]
  | succ k ih =>
    cases l with
    | nil => simp [takeM, dropM]
    | cons x l =>
      have := ih l (by omega)
      have h : sizeN (k + 1) ≤ k + 1 := size_le_self _
      have h' : sizeN 1 ≤ 1 := size_le_self _
      simp only [takeM, dropM, time_bind, time_pure, subN, time_charge, Nat.succ_mul]
      omega

private def scan (Z : ℕ) :=
  Z + (Z * (3 * Z + 1 + 1) + 1 + (Z * ((Z * (Z + Z + 1 + 1) + 1 +
    (Z * (Z + 1) + 1) + (Z * (Z + 1) + 1)) + 1) + 1))

private theorem in_cost (P : DirectedProblem V d) (o : TrialReport V d) (z : V)
    {Z : ℕ} (hd : d ≤ Z) (hg : gT V d ≤ Z) (ho : o.length ≤ Z) :
    (inRM P o z).time ≤ scan Z := by
  simp only [scan, inRM, time_bind, time_pure, add_zero, memSM_time]
  refine Nat.add_le_add hg (Nat.add_le_add
    ((anyL_time_le _ (c := 3 * Z + 1) (fun _ => ?_) o).trans (by gcongr))
    ((anyL_time_le _ (c := Z * (Z + Z + 1 + 1) + 1 + (Z * (Z + 1) + 1) +
      (Z * (Z + 1) + 1)) (fun e => ?_) o).trans (by gcongr)))
  · rw [eqC_time, CITNM.ceT]
    gcongr
  rcases e with ⟨v, _ | m⟩
  · exact Nat.zero_le _
  let js := filterL (fun j : Fin d => ltN j.val m.2.2.val) (List.finRange d)
  have hj : js.val.length ≤ Z := by
    simp only [js, filterL_val]
    exact (List.length_filter_le _ _).trans (by simpa using hd)
  have hjt : js.time ≤ Z * (Z + Z + 1 + 1) + 1 := by
    refine (filterL_time_le _ (c := Z + Z + 1) (fun j => ?_) _).trans ?_
    · rw [ltN_time]
      exact Nat.add_le_add_right (Nat.add_le_add ((size_le_self _).trans (j.isLt.le.trans hd))
        ((size_le_self _).trans (m.2.2.isLt.le.trans hd))) _
    · rw [List.length_finRange]
      gcongr
  have hl : (CITNM.earlierLM P m.1 v m.2).val.length ≤ Z := by
    simp only [CITNM.earlierLM, val_bind, flatMapL_val]
    refine le_trans ?_ hj
    change (List.flatMap _ js.val).length ≤ js.val.length
    generalize js.val = l
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [List.flatMap_cons, List.length_append, List.length_cons]
      refine (Nat.add_le_add (show _ ≤ 1 from ?_) ih).trans (by omega)
      split <;> simp
  simp only [time_bind]
  refine Nat.add_le_add ?_ ((anyL_time_le _ (c := Z) (fun y =>
    (eqC_time _ _ _).le.trans hg) _).trans (by gcongr))
  rw [CITNM.earlierLM, time_bind]
  refine Nat.add_le_add hjt ((flatMapL_time_le _ (c := Z) (fun j => ?_) _).trans ?_)
  · simp only [time_bind, slotM_time]
    split <;> simpa using hg
  · exact Nat.add_le_add_right (Nat.mul_le_mul_right _ hj) _

private theorem path_cost (P : DirectedProblem V d) (o : TrialReport V d)
    {Z : ℕ} (hd : d ≤ Z) (hg : gT V d ≤ Z) (ho : o.length ≤ Z)
    (v : V) (p : Option V) (js : List (Fin d)) :
    (seenM P o v p js).time ≤ js.length * (Z + scan Z) := by
  induction js generalizing v p with
  | nil => simp [seenM]
  | cons j rest ih =>
    rw [seenM.eq_def, time_bind, slotM_time, List.length_cons, Nat.succ_mul]
    split
    · cases rest <;> simp only [time_pure] <;> omega
    · rename_i u _
      rw [time_bind]
      have hi := in_cost P o u hd hg ho
      have hr := ih u (some v)
      split
      · omega
      · cases rest <;> simp only [time_pure] <;> omega

private def decode (Z : ℕ) :=
  Z * (Z * (Z + scan Z) + 1) + 1 + (Z * (0 + 1) + 1 +
    (Z * (Z * (Z + 1) + 1 + 1) + 1 + (Z + (Z * (Z + scan Z + 1) + 1))))

private theorem decode_cost (P : DirectedProblem V d) (rt : ℕ) (p : Option V)
    (cur : V) (o : TrialReport V d) {Z : ℕ} (hd : d ≤ Z) (hg : gT V d ≤ Z)
    (ho : o.length ≤ Z) (hr : rt ≤ Z) (hp : (spathsL d rt).length ≤ Z)
    (hl : (lettersQM d).time ≤ Z) (hn : (lettersQM d).val.length ≤ Z) :
    (decKeyM P rt p cur o).time ≤ decode Z := by
  let ss := (mapL (fun s : SlotPath d rt => seenM P o cur p (List.ofFn s.2)) (spathsL d rt)).val
  have hs : ss.length ≤ Z := by simpa [ss, mapL_val] using hp
  simp only [decKeyM, decode, time_bind, time_pure, add_zero]
  refine Nat.add_le_add ((hc_mapL_time_le _ (c := Z * (Z + scan Z)) (fun s => ?_) _).trans
    (by gcongr)) (Nat.add_le_add ((hc_mapL_time_le _ (c := 0) (fun _ => le_rfl) _).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ hs) _)) (Nat.add_le_add
      ((flatMapL_time_le _ (c := Z * (Z + 1) + 1) (fun a => ?_) _).trans
        (Nat.add_le_add_right (Nat.mul_le_mul_right _ hs) _))
      (Nat.add_le_add hl ((hc_mapL_time_le _ (c := Z + scan Z) (fun ℓ => ?_) _).trans
        (by gcongr)))))
  · refine (path_cost P o hd hg ho _ _ _).trans (Nat.mul_le_mul_right _ ?_)
    rw [List.length_ofFn]
    have := s.1.isLt
    omega
  · refine (hc_mapL_time_le _ (c := Z) (fun b => ?_) _).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_right _ hs) _)
    unfold sameM
    split
    · exact (eqC_time _ _ _).le.trans hg
    · exact Nat.zero_le _
  · simp only [time_bind, slotM_time]
    refine Nat.add_le_add hg ?_
    split
    · exact Nat.zero_le _
    · exact in_cost P o _ hd hg ho


private theorem spec_bits {rt : ℕ} (tab : LocalTable d rt) (cmp : Bool) (sel : SpecSel d)
    (key : KeyL d rt) (a : Letter d) :
    sizeQ ((locC tab).spec cmp sel key a) ≤ I4.SB tab + 1 := by
  have b (c : Bool) (ℓ : Letter d) := I4.sizeQ_le_SB tab (cmp, c, ℓ, keyOfL rt key, a)
  cases sel with
  | zero => exact I4.sizeQ_zero'.le.trans (Nat.le_add_left _ _)
  | a1 c => have := b c a; dsimp only [locC, specOf] at *; omega
  | a2 ℓ c => have := b c ℓ; dsimp only [locC, specOf] at *; omega
  | b0 c => have := b c a; dsimp only [locC, specOf] at *; omega
  | b1 ℓ c => have := b c ℓ; dsimp only [locC, specOf] at *; omega

private def squareCost (Z c : ℕ) := Z * (Z * c + Z + 1) + Z + 1

private theorem one_cost {r Z : ℕ} (hr : r ≤ Z) :
    (oneMatM r).time ≤ squareCost Z (Z + Z + 1) := by
  unfold oneMatM squareCost
  refine lmoT_tabM_le _ _ hr fun i => lmoT_tabM_le _ _ hr fun j => ?_
  simp only [time_bind, eqN_time, apply_ite TimeM.time, time_pure, ite_self, add_zero]
  exact Nat.add_le_add_right (Nat.add_le_add ((size_le_self _).trans (i.isLt.le.trans hr))
    ((size_le_self _).trans (j.isLt.le.trans hr))) _

private theorem smat_cost {r Z : ℕ} (hr : r ≤ Z) (q : ℚ) (A : Matrix (Fin r) (Fin r) ℚ)
    (hq : sizeQ q ≤ Z) (ha : ∀ i j, sizeQ (A i j) ≤ Z + 2) :
    (smulMatM q A).time ≤ squareCost Z (Z + Z + (Z + (Z + 2) + 1) ^ 2) := by
  unfold smulMatM squareCost
  refine lmoT_tabM_le _ _ hr fun i => lmoT_tabM_le _ _ hr fun j => ?_
  simp only [time_bind, KLA.readM_time, readM_val, mulQ, time_charge]
  exact Nat.add_le_add (by omega)
    (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.add_le_add hq (ha i j)) _) _)

private def lookup (Z : ℕ) := Z * (Z + 2) + Z + 1 + squareCost Z 0

private theorem lookup_cost (ce : ℕ) (cp : CPRepT V d) (k : ℕ)
    (l : List (TrialReport V d)) (j : ℕ) (p : Option V) (cur : V) (ℓ : Letter d)
    {Z : ℕ} (hk : k ≤ Z) (hc : cp.size ≤ Z) :
    (do
      let tk ← takeM k l
      KLA.matM ce cp (j, p, cur, ℓ, tk)).time ≤ (ce + 1) * lookup Z := by
  have hr := cp.r_le_size.trans hc
  have ht := ((slices k l hk).1).trans (Nat.mul_le_mul_right _ hk)
  have hf (κ : TKey V d) :
      (KLA.matM ce cp κ).time ≤ Z * (ce + 1) + 1 + squareCost Z 0 := by
    rw [KLA.matM, time_bind]
    refine Nat.add_le_add ((findL_time_le _ (c := ce) (fun _ => (eqC_time _ _ _).le) _).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_right _ (cp.len_ent_le_size.trans hc)) _)) ?_
    split
    · exact Nat.zero_le _
    · unfold KLA.zeroMatM squareCost
      exact lmoT_tabM_le _ _ hr fun _ => lmoT_tabM_le _ _ hr fun _ => le_rfl
  rw [time_bind]
  refine (Nat.add_le_add ht (hf _)).trans ?_
  unfold lookup
  rw [Nat.succ_mul ce, Nat.mul_succ Z ce]
  have := Nat.mul_le_mul_left ce (show Z ≤ Z * (Z + 2) + Z + 1 + squareCost Z 0 by omega)
  rw [Nat.mul_comm ce Z] at this
  omega

private theorem picked {k : ℕ} {l : List (TrialReport V d)} {Z : ℕ}
    (hl : ∀ o ∈ l, o.length ≤ Z) :
    (getL (dropM k l).val 0 []).val.length ≤ Z := by
  rw [dropM_val, getL, val_charge]
  cases h : l.drop k with
  | nil => exact Nat.zero_le _
  | cons x xs =>
    exact hl x (List.mem_of_mem_drop (by rw [h]; simp : x ∈ l.drop k))

private def schedCost (Z : ℕ) :=
  (Z + Z + 1) + (Z + Z + 1) + Z * (Z + 2) + 1 + decode Z + lookup Z +
    squareCost Z (Z + Z + 1) + squareCost Z (Z + Z + (Z + (Z + 2) + 1) ^ 2)

private theorem sched_cost (ce : ℕ) (P : DirectedProblem V d) (rt k : ℕ) (cp : CPRepT V d)
    (s : ℕ) (ℓs : Letter d) (useStep : Bool) (sp : KeyL d rt → Letter d → ℚ)
    (j : ℕ) (p : Option V) (cur : V) (ℓ : Letter d) (l : List (TrialReport V d))
    {Z : ℕ} (hc : cp.size ≤ Z) (hs : s ≤ Z) (hk : k ≤ Z) (hj : j ≤ Z)
    (hl : ∀ o ∈ l, o.length ≤ Z) (hb : ∀ key a, sizeQ (sp key a) ≤ Z)
    (hd : ∀ o : TrialReport V d, o.length ≤ Z → (decKeyM P rt p cur o).time ≤ decode Z) :
    let m := schedM ce P rt k cp s ℓs useStep sp j p cur ℓ l
    m.time ≤ (ce + 1) * schedCost Z ∧ ∀ i i', sizeQ (m.val i i') ≤ Z + (Z + 2) := by
  have hr := cp.r_le_size.trans hc
  have hu := one_cost hr
  have ht : sizeN j + sizeN s + 1 ≤ Z + Z + 1 :=
    Nat.add_le_add_right (Nat.add_le_add ((size_le_self _).trans hj) ((size_le_self _).trans hs)) _
  have hm (κ : TKey V d) (i i' : Fin cp.r) : sizeQ ((KLA.matM ce cp κ).val i i') ≤ Z + 2 := by
    rw [KLA.matM_val]
    have := I4.sizeQ_mat_le cp κ i i'
    omega
  have ho (i i' : Fin cp.r) : sizeQ ((oneMatM cp.r).val i i') ≤ Z + 2 := by
    rw [oneMatM_val]
    exact (I4.sizeQ_one_apply i i').trans (Nat.le_add_left _ _)
  have ha : (ce + 1) * schedCost Z =
      (Z + Z + 1) + (Z + Z + 1) + Z * (Z + 2) + 1 + decode Z + (ce + 1) * lookup Z +
        squareCost Z (Z + Z + 1) + squareCost Z (Z + Z + (Z + (Z + 2) + 1) ^ 2) +
        ce * ((Z + Z + 1) + (Z + Z + 1) + Z * (Z + 2) + 1 + decode Z +
          squareCost Z (Z + Z + 1) + squareCost Z (Z + Z + (Z + (Z + 2) + 1) ^ 2)) := by
    unfold schedCost
    simp only [Nat.succ_mul, Nat.mul_add]
    omega
  dsimp only [schedM]
  rw [ha, time_bind, val_bind, ltN_time]
  split
  · constructor
    · have := lookup_cost ce cp k l j p cur ℓ hk hc
      omega
    · exact fun i i' => (hm _ i i').trans (Nat.le_add_left _ _)
  rw [time_bind, val_bind, eqN_time]
  split
  · let o := (getL (dropM k l).val 0 []).val
    let q := sp (decKeyM P rt p cur o).val ℓ
    let A := if useStep then (do
        let tk ← takeM k l
        KLA.matM ce cp (j, p, cur, ℓs, tk))
      else oneMatM cp.r
    have hA : A.time ≤ (ce + 1) * lookup Z + squareCost Z (Z + Z + 1) ∧
        ∀ i i', sizeQ (A.val i i') ≤ Z + 2 := by
      unfold A
      split
      · exact ⟨(lookup_cost ce cp k l j p cur ℓs hk hc).trans (Nat.le_add_right _ _), hm _⟩
      · exact ⟨hu.trans (Nat.le_add_left _ _), ho⟩
    have hq : sizeQ q ≤ Z := hb _ _
    constructor
    · suffices sizeN j + sizeN s + 1 + (sizeN j + sizeN s + 1 +
        ((dropM k l).time + (1 + ((decKeyM P rt p cur o).time +
          (A.time + (smulMatM q A.val).time))))) ≤ (ce + 1) * schedCost Z by
        cases useStep <;> simpa only [ha, A, q, o, time_bind, val_bind, getL, time_charge,
          Bool.false_eq_true, ↓reduceIte, Nat.zero_add, Nat.add_assoc] using this
      have h1 := ((slices k l hk).2).trans (Nat.mul_le_mul_right _ hk)
      have h2 := hd o (picked hl)
      have h3 := smat_cost hr q A.val hq hA.2
      rw [ha]
      omega
    · intro i i'
      have hsize : sizeQ ((smulMatM q A.val).val i i') ≤ Z + (Z + 2) := by
        rw [smulMatM_val, Matrix.smul_apply, smul_eq_mul]
        exact (sizeQ_mul_le _ _).trans (Nat.add_le_add hq (hA.2 i i'))
      cases useStep <;> simpa only [A, q, o, val_bind, Bool.false_eq_true, ↓reduceIte] using hsize
  · exact ⟨by omega, fun i i' => (ho i i').trans (Nat.le_add_left _ _)⟩

private def vecCost (Z : ℕ) := Z * Z * (Z + (Z + (Z + Z + 1) ^ 2)) + Z * Z + 1

private theorem vec_cost {R r Z : ℕ} (f : Fin R → ℚ) (u : Fin r → ℚ)
    (hR : R ≤ Z) (hr : r ≤ Z) (hf : ∀ i, sizeQ (f i) ≤ Z) (hu : ∀ i, sizeQ (u i) ≤ Z) :
    (kronVM f u).time ≤ vecCost Z := by
  unfold kronVM vecCost
  refine lmoT_tabM_le _ _ (Nat.mul_le_mul hR hr) fun x => ?_
  simp only [time_bind, KLA.readV_time, readV_val, mulQ, time_charge]
  exact Nat.add_le_add (show (finProdFinEquiv.symm x : Fin R × Fin r).1.val + 1 ≤ Z from le_trans (finProdFinEquiv.symm x : Fin R × Fin r).1.isLt hR)
    (Nat.add_le_add (show (finProdFinEquiv.symm x : Fin R × Fin r).2.val + 1 ≤ Z from le_trans (finProdFinEquiv.symm x : Fin R × Fin r).2.isLt hr)
      (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.add_le_add (hf _) (hu _)) _) _))

private def kronCost (Z : ℕ) :=
  squareCost (Z * Z) (Z + Z + (Z + Z + (Z + (Z + (Z + 2)) + 1) ^ 2))

private theorem kron_cost {R r Z : ℕ} (f : Matrix (Fin R) (Fin R) ℚ)
    (u : Matrix (Fin r) (Fin r) ℚ) (hR : R ≤ Z) (hr : r ≤ Z)
    (hf : ∀ i j, sizeQ (f i j) ≤ Z) (hu : ∀ i j, sizeQ (u i j) ≤ Z + (Z + 2)) :
    (kronQM f u).time ≤ kronCost Z := by
  unfold kronQM kronCost squareCost
  have hp := Nat.mul_le_mul hR hr
  refine lmoT_tabM_le _ _ hp fun x => lmoT_tabM_le _ _ hp fun y => ?_
  simp only [time_bind, KLA.readM_time, readM_val, mulQ, time_charge]
  have h1 := (finProdFinEquiv.symm x : Fin R × Fin r).1.isLt
  have h2 := (finProdFinEquiv.symm x : Fin R × Fin r).2.isLt
  have h3 := (finProdFinEquiv.symm y : Fin R × Fin r).1.isLt
  have h4 := (finProdFinEquiv.symm y : Fin R × Fin r).2.isLt
  exact Nat.add_le_add (by omega) (Nat.add_le_add (by omega)
    (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.add_le_add (hf _ _) (hu _ _)) _) _))

private def objCost (Z : ℕ) :=
  Z * (Z * (Z + 2) + (Z * (Z + 2) + schedCost Z + kronCost Z) + 1) + 1 +
    (vecCost Z + vecCost Z)

private def widthBits (Z : ℕ) := Z * Z + Z + (Z + (Z + 2))

private def Bounded (o : ObjRepT V d) (Y : ℕ) : Prop :=
  o.r ≤ Y ∧ o.ent.length ≤ Y ∧ (∀ i, sizeQ (o.e i) ≤ Y) ∧
    ∀ e ∈ o.ent, e.1.1 ≤ Y ∧ ∀ i j, sizeQ (e.2 i j) ≤ Y

private theorem obj_cost (ce k : ℕ) (cp : CPRepT V d) (o : ObjRepT V d)
    (am : TKey V d → TimeM (Matrix (Fin cp.r) (Fin cp.r) ℚ)) {Z : ℕ}
    (hk : k ≤ Z) (hc : cp.size ≤ Z) (ho : o.size ≤ Z)
    (ha : ∀ κ : TKey V d, κ.size ≤ Z →
      (am κ).time ≤ Z * (Z + 2) + (ce + 1) * schedCost Z ∧
      ∀ i j, sizeQ ((am κ).val i j) ≤ Z + (Z + 2)) :
    (kronObjM am k cp.u cp.v o).time ≤ (ce + 1) * objCost Z ∧
    Bounded (kronObjM am k cp.u cp.v o).val (widthBits Z) := by
  have hr := cp.r_le_size.trans hc
  have hR := o.r_le_size.trans ho
  have hn := o.len_le_size.trans ho
  have huv (i : Fin cp.r) : sizeQ (cp.u i) + sizeQ (cp.v i) ≤ Z := by
    refine le_trans ?_ hc
    exact (Finset.single_le_sum (f := fun j => sizeQ (cp.u j) + sizeQ (cp.v j))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans (Nat.le_add_left _ _)
  have hfe (i : Fin o.r) := (o.sizeQ_f_add_e_le i).trans ho
  have he (e) (h : e ∈ o.ent) := (o.entry_le_size h).trans ho
  constructor
  · simp only [kronObjM, time_bind, time_pure, add_zero]
    have hf := vec_cost o.f cp.u hR hr (fun i => (Nat.le_add_right _ _).trans (hfe i))
      (fun i => (Nat.le_add_right _ _).trans (huv i))
    have hv := vec_cost o.e cp.v hR hr (fun i => (Nat.le_add_left _ _).trans (hfe i))
      (fun i => (Nat.le_add_left _ _).trans (huv i))
    let A := Z * (Z + 2)
    let C := A + (A + schedCost Z + kronCost Z)
    have hb : Z * ((ce + 1) * C + 1) + 1 + (vecCost Z + vecCost Z) ≤
        (ce + 1) * objCost Z := by
      change _ ≤ (ce + 1) * (Z * (C + 1) + 1 + (vecCost Z + vecCost Z))
      conv_rhs =>
        rw [Nat.mul_add, Nat.mul_add (ce + 1), Nat.mul_left_comm (ce + 1) Z,
          Nat.mul_succ (ce + 1) C, Nat.mul_one]
      exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left Z
        (Nat.add_le_add_left (by omega) _)) (by omega)) (Nat.le_mul_of_pos_left _ (by omega))
    refine le_trans (Nat.add_le_add ((mapL_time_le_mem _ _ (c := (ce + 1) * C)
      (fun e h => ?_)).trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ hn) _))
        (Nat.add_le_add hf hv)) hb
    simp only [time_bind, time_pure, add_zero]
    have ht := ((slices k e.1.2.2.2.2 hk).1).trans (Nat.mul_le_mul_right _ hk)
    have hm := ha e.1 ((Nat.le_add_right _ _).trans (he e h))
    have hu := kron_cost e.2 (am e.1).val hR hr
      (fun i j => (o.sizeQ_entry_le h i j).trans ho) hm.2
    have hs : ce * schedCost Z ≤ ce * C := Nat.mul_le_mul_left _ (by unfold C; omega)
    simp only [Nat.succ_mul] at hm ⊢
    unfold C A at *
    omega
  · simp only [Bounded, kronObjM, val_bind, val_pure, mapL_val, List.length_map]
    have hrr := Nat.mul_le_mul hR hr
    unfold widthBits
    refine ⟨by omega, by omega, fun i => ?_, fun e h => ?_⟩
    · simp only [kronVM, tabM_val, val_bind, readV_val, mulQ, val_charge]
      refine (sizeQ_mul_le _ _).trans ?_
      have := hfe (finProdFinEquiv.symm i : Fin o.r × Fin cp.r).1
      have := huv (finProdFinEquiv.symm i : Fin o.r × Fin cp.r).2
      omega
    · obtain ⟨a, h', rfl⟩ := List.mem_map.mp h
      have hkey : a.1.size ≤ Z := (Nat.le_add_right _ _).trans (he a h')
      have hb := (ha a.1 hkey).2
      refine ⟨?_, fun x y => ?_⟩
      · change a.1.1 ≤ _
        unfold TKey.size at hkey
        omega
      · simp only [kronQM, tabM_val, val_bind, readM_val, mulQ, val_charge]
        exact (sizeQ_mul_le _ _).trans ((Nat.add_le_add
          ((o.sizeQ_entry_le h' _ _).trans ho) (hb _ _)).trans (by omega))


private def foldBits (Y : ℕ) := sumSz Y (Y + sumSz Y Y)

private def rowCost (Y : ℕ) :=
  Y + (Y * (Y + Y + 1 + (Y + Y) + (2 * sumSz Y Y + 1) ^ 2) + (Y + sumSz Y Y + 1) ^ 2)

private def foldCost (Y : ℕ) :=
  Y * (Y * (rowCost Y + (2 * foldBits Y + 1) ^ 2) + 1) + 1

private theorem fold_cost (o : ObjRepT V d) (t : ℕ) {Y : ℕ} (hy : 1 ≤ Y) (ht : t ≤ Y)
    (ho : Bounded o Y) :
    (foldLastM o t).time ≤ foldCost Y ∧ ∀ i, sizeQ ((foldLastM o t).val.e i) ≤ foldBits Y := by
  obtain ⟨hr, hn, he, hm⟩ := ho
  let g (x y : Fin o.r) (a : TKey V d × Matrix (Fin o.r) (Fin o.r) ℚ) : TimeM ℚ := do
    let b ← eqN a.1.1 t
    if b then readM a.2 x y else pure 0
  let f (y x : Fin o.r) : TimeM ℚ := do
    let ex ← readF o.e x
    let s ← sumL (g x y) o.ent
    mulQ ex s
  have hf (y x : Fin o.r) :
      (f y x).time ≤ rowCost Y ∧ sizeQ (f y x).val ≤ Y + sumSz Y Y := by
    have hg (a) (ha : a ∈ o.ent) :
        (g x y a).time ≤ Y + Y + 1 + (Y + Y) ∧ sizeQ (g x y a).val ≤ Y := by
      have hi := (size_le_self _).trans (hm a ha).1
      have hj := (size_le_self _).trans ht
      simp only [g, time_bind, val_bind, eqN_time, sizeN]
      split
      · rw [KLA.readM_time, readM_val]
        exact ⟨by omega, (hm a ha).2 x y⟩
      · rw [time_pure, val_pure, sizeQ_zero]
        exact ⟨by omega, hy⟩
    have hs := sizeQ_sumL_le (g x y) o.ent (fun a ha => (hg a ha).2) hn
    have htime := sumL_time_sz (g x y) o.ent hn (fun a ha => (hg a ha).1) (fun a ha => (hg a ha).2)
    simp only [f, time_bind, val_bind, mulQ, time_charge, val_charge]
    exact ⟨Nat.add_le_add ((readF_time_le _ _).trans hr) (Nat.add_le_add htime
      (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.add_le_add (he x) hs) _) _)),
      (sizeQ_mul_le _ _).trans (Nat.add_le_add (he x) hs)⟩
  constructor
  · rw [foldLastM, time_bind, time_pure, add_zero]
    exact (tabF_time_le (fun y => sumF (f y)) (fun y =>
      sumF_time_sz _ hr (fun x => (hf y x).1) (fun x => (hf y x).2))).trans
        (Nat.add_le_add_right (Nat.mul_le_mul_right _ hr) _)
  · exact fun y => sizeQ_sumF_le (f y) (fun x => (hf y x).2) hr

private def finishCost (Y : ℕ) :=
  (Y + 1 + 1) + (Y + (Y + 1) + 1 + (foldCost Y +
    (Y * (Y + (Y + foldBits Y + 1) ^ 2 + 1) + 1)))

private theorem finish_cost (o : ObjRepT V d) (t h : ℕ) (σ : ℚ) {Y : ℕ}
    (hy : 1 ≤ Y) (ht : t ≤ Y) (hh : h ≤ Y) (hs : sizeQ σ ≤ Y) (ho : Bounded o Y) :
    (do
      let t1 ← addN t 1
      let b ← eqN h t1
      let oc ← if b then foldLastM o t else pure o
      smulQM σ oc).time ≤ finishCost Y := by
  have scale (u : ObjRepT V d) (hr : u.r ≤ Y) (he : ∀ i, sizeQ (u.e i) ≤ foldBits Y) :
      (smulQM σ u).time ≤ Y * (Y + (Y + foldBits Y + 1) ^ 2 + 1) + 1 := by
    simp only [smulQM, time_bind, time_pure, add_zero]
    refine (tabF_time_le _ (c := Y + (Y + foldBits Y + 1) ^ 2) (fun i => ?_)).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_right _ hr) _)
    simp only [time_bind, mulQ, time_charge]
    exact Nat.add_le_add ((readF_time_le _ _).trans hr)
      (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.add_le_add hs (he i)) _) _)
  have hf := fold_cost o t hy ht ho
  simp only [time_bind, addN, time_charge, val_charge, eqN_time, finishCost]
  refine Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add
      ((size_le_self _).trans ht) (size_le_self _)) _) (Nat.add_le_add
        (Nat.add_le_add_right (Nat.add_le_add ((size_le_self _).trans hh)
          ((size_le_self _).trans (Nat.add_le_add_right ht _))) _) ?_)
  split
  · exact Nat.add_le_add hf.1 (scale _ ho.1 hf.2)
  · exact Nat.add_le_add (Nat.zero_le _) (scale o ho.1 fun i =>
      (ho.2.2.1 i).trans ((Nat.le_add_right Y _).trans (le_sumSz _ _)))

private theorem post_poly : exB_P1 (fun Z => objCost Z + finishCost (widthBits Z)) := by
  apply exB_P1.add
  · unfold objCost vecCost kronCost schedCost lookup squareCost decode scan
    jt_poly
  · unfold finishCost foldCost rowCost foldBits sumSz widthBits
    jt_poly

private theorem post_cost (ce : ℕ) (P : DirectedProblem V d) {rt : ℕ} (tab : LocalTable d rt)
    (k k' : ℕ) (cp : CPRepT V d) (s : ℕ) (ℓs : Letter d) (step cmp : Bool)
    (sel : SpecSel d) (o : ObjRepT V d) (t h : ℕ) (σ : ℚ) {Z : ℕ}
    (hd : d ≤ Z) (hg : gT V d ≤ Z) (hr : rt ≤ Z) (hp : (spathsL d rt).length ≤ Z)
    (hl : (lettersQM d).time ≤ Z) (hn : (lettersQM d).val.length ≤ Z)
    (hb : I4.SB tab + 1 ≤ Z) (hk : k ≤ Z) (hk' : k' ≤ Z)
    (hc : cp.size ≤ Z) (hs : s ≤ Z) (ho : o.size ≤ Z) (ht : t ≤ Z) (hh : h ≤ Z)
    (hq : sizeQ σ ≤ Z) :
    (do
      let ok ← kronObjM (fun κ => do
        let rest ← dropM k κ.2.2.2.2
        schedM ce P rt k' cp s ℓs step ((locC tab).spec cmp sel)
          κ.1 κ.2.1 κ.2.2.1 κ.2.2.2.1 rest) k cp.u cp.v o
      let t1 ← addN t 1
      let b ← eqN h t1
      let oc ← if b then foldLastM ok t else pure ok
      smulQM σ oc).time ≤ (ce + 1) * (objCost Z + finishCost (widthBits Z)) := by
  let am (κ : TKey V d) := do
    let rest ← dropM k κ.2.2.2.2
    schedM ce P rt k' cp s ℓs step ((locC tab).spec cmp sel)
      κ.1 κ.2.1 κ.2.2.1 κ.2.2.2.1 rest
  have ha (κ : TKey V d) (hκ : κ.size ≤ Z) :
      (am κ).time ≤ Z * (Z + 2) + (ce + 1) * schedCost Z ∧
      ∀ i j, sizeQ ((am κ).val i j) ≤ Z + (Z + 2) := by
    unfold TKey.size at hκ
    have hrest (a) (hm : a ∈ (dropM k κ.2.2.2.2).val) : a.length ≤ Z := by
      rw [dropM_val] at hm
      have hh : a.length ≤ (κ.2.2.2.2.map List.length).sum :=
        List.le_sum_of_mem (List.mem_map_of_mem (List.mem_of_mem_drop hm))
      omega
    have hA := sched_cost ce P rt k' cp s ℓs step ((locC tab).spec cmp sel)
      κ.1 κ.2.1 κ.2.2.1 κ.2.2.2.1 _ hc hs hk' (by omega) hrest
      (fun key a => (spec_bits tab cmp sel key a).trans hb)
      (fun a ha => decode_cost P rt _ _ a hd hg ha hr hp hl hn)
    exact ⟨Nat.add_le_add (((slices k _ hk).2).trans (Nat.mul_le_mul_right _ hk)) hA.1, hA.2⟩
  have hobj := obj_cost ce k cp o am hk hc ho ha
  have hY : Z ≤ widthBits Z := by unfold widthBits; omega
  have hfin := finish_cost _ t h σ (show 1 ≤ widthBits Z by unfold widthBits; omega)
    (ht.trans hY) (hh.trans hY) (hq.trans hY) hobj.2
  rw [time_bind, Nat.mul_add]
  exact Nat.add_le_add hobj.1 (hfin.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos ce)))

end JT

/-- The cost of one joint term (MSARunNodes.lean:273). -/
theorem jtermQM_time_proof (Hcv : U_citNM_val) (Hct : U_citNM_time) {rt : ℕ} (tab : LocalTable d rt)
    (kθ kp : ℕ) : ∃ C : ℕ, ∀ (kc ceK cL N K Ns mm B : ℕ) (V : Type) [Fintype V] [DecidableEq V]
      (P : DirectedProblem V d) (tabs : ℕ → PublicTable V d) (sEs : (t : ℕ) → SuppEnum (tabs t))
      (lawT : ℕ → Option V → V → Letter d → List V → TimeM ℚ) (t tK h : ℕ) (cp : CPRepT V d)
      (s₀ : ℕ) (ℓs : Letter d) (useStep cmp : Bool) (sel : SpecSel d) (σ η : ℚ), 0 < η →
      (∀ t' (i : Fin (tabs t').k) j q c ℓ T, (lawT i.val q c ℓ T).val = (tabs t').law i j q c ℓ T ∧
        (lawT i.val q c ℓ T).time ≤ cL) →
      (∀ t' t'', (tabs t').k = (tabs t'').k) →
      (∀ t' i j q c ℓ, ((sEs t').L i j q c ℓ).length ≤ N) →
      (∀ t', TabBound (tabs t') K Ns mm B) →
      (jtermQM ⟨kθ, kp, kc⟩ (Fintype.card V) ceK P rt tabs sEs lawT t tK h cp s₀ ℓs useStep
          ((locC tab).spec cmp sel) σ η).time ≤
        (ceK + 1) * (Fintype.card V + tabW d K Ns mm B + (N + 2) ^ (2 * K + 2) + cp.size +
          t + h + s₀ + sizeQ σ + sizeQ η + ⌈η⁻¹⌉₊ + cL + 2) ^ C := by
  obtain ⟨a, ha⟩ := JT.ball_cost (d := d) rt
  obtain ⟨b, hb⟩ := JT.cit_cost (d := d) Hcv Hct kθ kp
  obtain ⟨c, hc⟩ := JT.post_poly
  let E := 3 + qEff d ^ (d + 2) ^ (rt + 2)
  let Y (x : ℕ) := x + ((x + 2) ^ E + x) + (3 * (x + x + 1) + x + 1 + x + (x + 3) ^ a)
  let Z (x : ℕ) := (Y x + 2) ^ b + x + d + rt + (spathsL d rt).length +
    (lettersQM d).time + (lettersQM d).val.length + I4.SB tab + 1 + (x + 1) ^ 2 * (d + 2) ^ 2
  have hp : exB_P1 (fun x => (Y x + 2) ^ b + (Z x + 2) ^ c) := by
    unfold Z Y
    jt_poly
  obtain ⟨C, hC⟩ := hp
  refine ⟨C, ?_⟩
  intro kc ceK cL N K Ns mm B V _ _ P tabs sEs lawT t tK h cp s₀ ℓs useStep cmp sel σ η
    hη hT hk hlen htb
  set X := Fintype.card V + tabW d K Ns mm B + (N + 2) ^ (2 * K + 2) + cp.size +
    t + h + s₀ + sizeQ σ + sizeQ η + ⌈η⁻¹⌉₊ + cL with hX
  have hn : Fintype.card V ≤ X := by omega
  have hN : (N + 2) ^ (2 * K + 2) ≤ X := by omega
  have hK : 2 * K + 2 ≤ X :=
    (KEnum2.N.le_pow_self (by omega : 2 ≤ N + 2) _).trans hN
  have hkt := (htb t).1
  have hkw := (htb tK).1
  let A := (tabs t).append ((I4.substTab (tabs tK) s₀ ℓs).append (ContactAsm.ballReadQ P (rt + 2)))
  let u : SuppEnum A := ContactAsm.seAppend (sEs t)
    (ContactAsm.seAppend (ContactAsm.seSubst (sEs tK) s₀ ℓs) (ContactAsm.seBall P (rt + 2)))
  let law := fun (i : Fin A.k) j q v l T =>
    jLawM P lawT (tabs t).k (rt + 2) s₀ ℓs i.val j q v l T
  have hAk : A.k ≤ 2 * K + 2 := by
    change (tabs t).k + ((tabs tK).k + 1) ≤ _
    omega
  have hXY : X ≤ Y X := by unfold Y; omega
  have honest : CITNM.LawHonest A law (Y X) := by
    intro i j q v l T
    refine ⟨jLawM_val_proof P tabs lawT (fun t' i' j' q' c' l' T' =>
      (hT t' i' j' q' c' l' T').1) hk t tK (rt + 2) s₀ ℓs i j q v l T, ?_⟩
    refine (JT.law_cost P lawT (tabs t).k (rt + 2) s₀ i.val j cL _ q v l ℓs T
      (fun i' hi l' => (hT t ⟨i', hi⟩ j q v l' T).2) (ha P q v l T)).trans ?_
    have hi := i.isLt
    unfold Y
    have := Nat.pow_le_pow_left (Nat.add_le_add_right hn 3) a
    omega
  obtain ⟨k', n', m', b', ht', hw⟩ := JT.joint_table P (rt + 2) s₀ N ℓs (htb t) (htb tK)
    (hk tK t) (by omega) hN
  have hw' : tabW d k' n' m' b' ≤ Y X := by
    refine hw.trans ?_
    unfold Y E
    omega
  have he : (N + 1 + 1) ^ A.k ≤ Y X :=
    (Nat.pow_le_pow_right (by omega) hAk).trans (hN.trans hXY)
  have hcit := hb kc ceK (Y X) (N + 1) (Y X) P A u law h η hη honest
    (JT.joint_length P (rt + 2) s₀ N ℓs (sEs t) (sEs tK) (hlen t) (hlen tK)) ht'
    (hn.trans hXY) hw' he (by omega) (by omega) (by omega) le_rfl
  have hxz : X ≤ Z X := by unfold Z; omega
  have hg : EngA.gT V d ≤ Z X := by
    unfold EngA.gT Z
    exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.add_le_add_right hn 1) 2)).trans
      (Nat.le_add_left _ _)
  have hox : (Y X + 2) ^ b ≤ Z X := by unfold Z; omega
  have hpost := JT.post_cost ceK P tab (tabs t).k (tabs tK).k cp s₀ ℓs useStep cmp sel
    _ t h σ (Z := Z X) (by unfold Z; omega) hg (by unfold Z; omega) (by unfold Z; omega)
    (by unfold Z; omega) (by unfold Z; omega) (by unfold Z; omega)
    (by omega) (by omega) (by omega) (by omega) (hcit.2.trans hox) (by omega) (by omega) (by omega)
  rw [jtermQM, time_bind]
  refine (Nat.add_le_add hcit.1 hpost).trans ?_
  rw [← Nat.mul_add]
  exact Nat.mul_le_mul_left _ ((Nat.add_le_add le_rfl (hc (Z X))).trans (hC X))

end CritFPTAS.MSARun
