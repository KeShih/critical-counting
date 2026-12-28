import CritFPTAS.CITNM_cgFinM_time
import CritFPTAS.CITNM_centre_grid
import CritFPTAS.CITNM_engA_grid

/-! CN-M2 pool costs, adapted from CITNM_hRunM_time.lean:26–807.
The two exponents here are fixed before any centre or problem is supplied. -/

set_option linter.unusedSectionVars false
set_option maxHeartbeats 400000

namespace CritFPTAS.CITNM.cx2

open CriticalCounting.Ising.Cost CriticalCounting.Ising.Cost.TimeM CriticalCounting.Walks.Cost
open CritFPTAS CritFPTAS.EngA CritFPTAS.KEnum CritFPTAS.CITN CritFPTAS.CITNM
open CriticalCounting.Walks.HardCore.Sample (groupK)

variable {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}

/-- Membership test price for `hitM`. -/
theorem hitM_time_le (ce : ℕ) (a : Option V) (E : List V) :
    (hitM ce a E).time ≤ E.length * (ce + 1) + 1 := by
  cases a with
  | none => simp [hitM]
  | some x => exact anyL_time_le (eqC ce x) (fun _ => le_rfl) E

/-- `isZeroQM` costs at most two rational comparisons. -/
theorem isZeroQM_time_le (x : ℚ) : (isZeroQM x).time ≤ 2 * (sizeQ x + 2) ^ 2 := by
  simp only [isZeroQM, time_bind, ltQ_time, time_pure, sizeQ_zero]
  nlinarith

/-- One extension has polynomial price in the record data and the automaton-step price. -/
theorem hExtendM_time_le (P : DirectedProblem V d) (c : HRec V d) {R : ℕ} (hR : 10 ≤ R)
    (hm : sizeQ c.m ≤ R) (hE : c.E.length ≤ R) (hD : c.D.length ≤ R)
    (hL : d.factorial * d ≤ R) (hL2 : d.factorial * (d + 2) ≤ R) (hd1 : d + 1 ≤ R)
    (hstep : CS.cStepB V d wSpec 0 ≤ R) (hg : gT V d ≤ R) :
    (hExtendM P c).time ≤ R ^ 6 := by
  have hletter : ∀ ℓ : Letter d, (do
      let st ← cStepM P wSpec 0 (c.u, 0, 0, 0) ℓ
      let z ← isZeroQM st.2.2.2
      if z then pure [] else do
        let h ← hitM (gT V d) st.2.1 c.E
        if h then pure [] else do
          let E' ← appendM c.E st.2.2.1
          let D' ← appendM c.D (match c.u with
            | .dead => []
            | .dart p cc => [(cc, (p, ℓ))])
          let m' ← divQ c.m (CITN.nL d : ℚ)
          pure [(st.1.1, (⟨st.1.1, E', D', m'⟩ : HRec V d))] : TimeM (List (WSt V × HRec V d))).time ≤
      R ^ 4 := by
    intro ℓ
    have hcs := CS.cStepM_time_le P wSpec 0 (c.u, 0, 0, 0) ℓ
    have hw : (cStepM P wSpec 0 (c.u, 0, 0, 0) ℓ).val.2.2.2 = 0 ∨
        (cStepM P wSpec 0 (c.u, 0, 0, 0) ℓ).val.2.2.2 = 1 := by
      rw [NV.cStepM_val]
      exact N.engA_err_c_wt01 P wSpec 0 (c.u, 0, 0, 0) ℓ
    have hz : (isZeroQM (cStepM P wSpec 0 (c.u, 0, 0, 0) ℓ).val.2.2.2).time ≤ R ^ 2 := by
      refine (isZeroQM_time_le _).trans ?_
      rcases hw with hw | hw <;> rw [hw] <;> simp only [sizeQ_zero, sizeQ_one] <;>
        nlinarith [hR]
    have hh : (hitM (gT V d) (cStepM P wSpec 0 (c.u, 0, 0, 0) ℓ).val.2.1 c.E).time ≤
        R ^ 3 := by
      refine (hitM_time_le _ _ _).trans ?_
      have hmul := Nat.mul_le_mul hE (Nat.add_le_add_right hg 1)
      nlinarith [hR]
    have happ : (appendM c.E (cStepM P wSpec 0 (c.u, 0, 0, 0) ℓ).val.2.2.1).time ≤ R ^ 2 := by
      rw [EngA.N.herdPoolM_time_le_appendM_time, NV.cStepM_val]
      have he := N.engA_err_c_ers_le P wSpec 0 (c.u, 0, 0, 0) ℓ
      nlinarith [hE, hd1, hR]
    have happD : (appendM c.D (match c.u with
        | .dead => []
        | .dart p cc => [(cc, (p, ℓ))])).time ≤ R ^ 2 := by
      rw [EngA.N.herdPoolM_time_le_appendM_time]
      cases c.u <;> simp <;> nlinarith [hD, hR]
    have hnq : sizeQ (CITN.nL d : ℚ) ≤ R + 1 := by
      rw [show CITN.nL d = d.factorial * d from KEnum.length_lettersQ d, sizeQ_natCast]
      have := size_le_self (d.factorial * d)
      omega
    have hdiv : (divQ c.m (CITN.nL d : ℚ)).time ≤ R ^ 3 := by
      simp only [divQ, time_charge]
      refine (Nat.pow_le_pow_left (show sizeQ c.m + sizeQ (CITN.nL d : ℚ) + 1 ≤ 2 * R + 2 by omega) 2).trans ?_
      nlinarith [hR]
    have hcsR := hcs.trans hstep
    have hR24 : R ^ 2 ≤ R ^ 4 := by nlinarith [hR]
    have hR34 : R ^ 3 ≤ R ^ 4 := by nlinarith [hR]
    simp only [time_bind]
    split
    · simp only [time_pure]
      nlinarith [hcsR, hz, hR24]
    · simp only [time_bind]
      split
      · simp only [time_pure]
        nlinarith [hcsR, hz, hh, hR24]
      · simp only [time_bind, time_pure]
        nlinarith [hcsR, hz, hh, happ, happD, hdiv, hR24, hR34]
  have hf := flatMapL_time_le _ hletter (lettersQM d).val
  rw [KEnum.lettersQM_val, KEnum.length_lettersQ] at hf
  simp only [hExtendM, time_bind, KEnum.lettersQM_time, lengthL, castQ, time_charge, val_charge,
    KEnum.lettersQM_val, KEnum.length_lettersQ, sizeN]
  have hsize : Nat.size (d.factorial * d) + 1 ≤ R + 1 := by
    have := size_le_self (d.factorial * d)
    omega
  have hmul := Nat.mul_le_mul hL (Nat.le_refl (R ^ 4 + 1))
  have hf' : (flatMapL (fun ℓ : Letter d => do
      let st ← cStepM P wSpec 0 (c.u, 0, 0, 0) ℓ
      let z ← isZeroQM st.2.2.2
      if z then pure [] else do
        let h ← hitM (gT V d) st.2.1 c.E
        if h then pure [] else do
          let E' ← appendM c.E st.2.2.1
          let D' ← appendM c.D (match c.u with
            | .dead => []
            | .dart p cc => [(cc, (p, ℓ))])
          let m' ← divQ c.m (CITN.nL d : ℚ)
          pure [(st.1.1, (⟨st.1.1, E', D', m'⟩ : HRec V d))]) (lettersQ d)).time ≤
      R * (R ^ 4 + 1) + 1 := by
    refine hf.trans ?_
    exact Nat.add_le_add_right hmul 1
  rw [show CITN.nL d = d.factorial * d from KEnum.length_lettersQ d] at hf'
  have hR42 : 2 ≤ R ^ 4 := by
    have h := Nat.pow_le_pow_left (show 2 ≤ R by omega) 4
    norm_num at h ⊢
    exact (by norm_num : 2 ≤ 16).trans h
  have hRR : R + 1 ≤ R ^ 4 * R := by
    have hprod := Nat.mul_le_mul_right R hR42
    omega
  have hRR5 : R + 1 ≤ R ^ 5 := by simpa [pow_succ] using hRR
  have hR5 : R * (R ^ 4 + 1) + 1 ≤ 2 * R ^ 5 := by
    rw [pow_succ R 4]
    ring_nf
    omega
  have hR52 : 4 ≤ R ^ 5 := by
    have h := Nat.pow_le_pow_left (show 2 ≤ R by omega) 5
    norm_num at h ⊢
    exact (by norm_num : 4 ≤ 32).trans h
  have hRle5 : R ≤ R ^ 5 := by
    calc R = R ^ 1 := (pow_one R).symm
      _ ≤ R ^ 5 := Nat.pow_le_pow_right (by omega) (by omega)
  have hR6 : 2 * R ^ 5 + 3 * R + 4 ≤ R ^ 6 := by
    rw [pow_succ R 5]
    have hp := Nat.mul_le_mul_left (R ^ 5) hR
    ring_nf
    nlinarith [hp, hR52, hRle5]
  calc
    d.factorial * (d + 2) + 1 + (d.factorial * d + 1 +
        ((d.factorial * d).size + 1 + (flatMapL (fun ℓ : Letter d => do
          let st ← cStepM P wSpec 0 (c.u, 0, 0, 0) ℓ
          let z ← isZeroQM st.2.2.2
          if z then pure [] else do
            let h ← hitM (gT V d) st.2.1 c.E
            if h then pure [] else do
              let E' ← appendM c.E st.2.2.1
              let D' ← appendM c.D (match c.u with
                | .dead => []
                | .dart p cc => [(cc, (p, ℓ))])
              let m' ← divQ c.m ((d.factorial * d : ℕ) : ℚ)
              pure [(st.1.1, (⟨st.1.1, E', D', m'⟩ : HRec V d))]) (lettersQ d)).time))
        ≤ R + 1 + (R + 1 + ((R + 1) + (R * (R ^ 4 + 1) + 1))) := by omega
    _ ≤ R ^ 6 := by omega

/-- Five terms below a common power are absorbed at base `R ≥ 10`. -/
theorem pack5 {R E a1 a2 a3 a4 a5 : ℕ} (hR : 10 ≤ R)
    (h1 : a1 ≤ R ^ E) (h2 : a2 ≤ R ^ E) (h3 : a3 ≤ R ^ E) (h4 : a4 ≤ R ^ E)
    (h5 : a5 ≤ R ^ E) : a1 + a2 + a3 + a4 + a5 ≤ R ^ (E + 3) := by
  have hR3 : 5 ≤ R ^ 3 := by
    have h := Nat.pow_le_pow_left (show 2 ≤ R by omega) 3
    norm_num at h ⊢
    exact (by norm_num : 5 ≤ 8).trans h
  rw [pow_add]
  have hp := Nat.mul_le_mul_left (R ^ E) hR3
  omega

/-- The polynomial price of a centre-Gram entry uses the bit sizes of the avoidance and
Engine-A grids. -/
theorem gram_uniform : ∃ C : ℕ, ∀ {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}
    (P : DirectedProblem V d) (θ B : ℚ) (J s MA r : ℕ) (u : WSt V)
    (c c' : HRec V d) {D R : ℕ} (_hd : 1 ≤ d) (_hR : 10 ≤ R) (_hD : 0 < D) (_hMA : 1 ≤ MA)
    (_hfin : ∀ z : CSt V J 0, OnGrid D 1 (cgFin θ B J z))
    (_hEB : s + CITN.nL d + MA + Fintype.card (CSt V J 0) + (d + 1) + 1 + Nat.size D +
      (CITN.nL d + CS.cStepB V d ⟨J, c.D, c'.D, [], none⟩ 0 + CS.cgB V d θ B J) +
      ceS V d J 0 + gT V d + 2 ≤ R)
    (_hAB : r + CITN.nL d + Fintype.card (CSt V 0 0) + (c.E.length + c'.E.length) +
      (CITN.nL d + CS.cStepB V d wSpec 0 + 1) + ceS V d 0 0 + gT V d + 2 ≤ R)
    (_hGs : Nat.size (D * (CITN.nL d * MA) ^ s * (D * D ^ s) * D) ≤ R)
    (_hLs : r * Nat.size (CITN.nL d) ≤ R),
    (hGramM P θ B J s MA r u c c').time ≤ R ^ C := by
  obtain ⟨Ca, hA⟩ := EngA.avoidM_time_le
  obtain ⟨Cg, hG⟩ := CS.engCM_time_le
  refine ⟨Ca + Cg + 7, ?_⟩
  intro V _ _ d P θ B J s MA r u c c' D R hd hR hD hMA hfin hEB hAB hGs hLs
  have hIM : (⟨cNextM P wSpec 0, cArrM P wSpec 0, cErsM P wSpec 0,
      fun _ => cWtM P wSpec 0, fun _ => pure 0, ceS V d 0 0, gT V d⟩ : InstM (wInst P)).Honest
      (CITN.nL d + CS.cStepB V d wSpec 0 + 1) := by
    apply CS.cHonest_poly P wSpec 0 0 (fun _ => 0) (fun _ => pure 0) 1
    intro z
    exact ⟨rfl, by simp⟩
  have ha := hA (CSt V 0 0) V (wInst P)
    ⟨cNextM P wSpec 0, cArrM P wSpec 0, cErsM P wSpec 0, fun _ => cWtM P wSpec 0,
      fun _ => pure 0, ceS V d 0 0, gT V d⟩
    (CITN.nL d + CS.cStepB V d wSpec 0 + 1) hIM (c.E ++ c'.E) (u, 0, 0, 0) r
  simp only [wInst, cInst, List.length_append] at ha
  have ha' : (avoidM (wInst P) (cNextM P wSpec 0) (cArrM P wSpec 0) (ceS V d 0 0) (gT V d)
      (CITN.nL d : ℚ) (c.E ++ c'.E) (u, 0, 0, 0) r).time ≤ R ^ Ca :=
    ha.trans (Nat.pow_le_pow_left hAB Ca)
  have hfinM : ∀ z, (cgFinM θ B J z).val = cgFin θ B J z ∧
      (cgFinM θ B J z).time ≤ CS.cgB V d θ B J :=
    fun z => ⟨NV.cgFinM_val θ B J z, CS.cgFinM_time_le θ B J z⟩
  have hg := hG hd P ⟨J, c.D, c'.D, [], none⟩ 0 s (cgFin θ B J) (cgFinM θ B J)
    (CS.cgB V d θ B J) D MA hD hfin hfinM
  have hg' : (ghatM P θ B J s MA c.D c'.D).time ≤ R ^ Cg := hg.trans (Nat.pow_le_pow_left hEB Cg)
  let G := D * (CITN.nL d * MA) ^ s * (D * D ^ s) * D
  have hnL : 0 < CITN.nL d := by
    change 0 < (lettersQ d).length
    rw [KEnum.length_lettersQ]
    exact Nat.mul_pos (Nat.factorial_pos d) hd
  have hGpos : 0 < G := by dsimp [G]; positivity
  have hgg : OnGrid G 1 (ghat P θ B J s MA c.D c'.D) := by
    unfold ghat
    exact CG.engA_grid _ _ D MA (CS.cInst_valid hd P ⟨J, c.D, c'.D, [], none⟩ 0 s (cgFin θ B J)
      D hD hfin)
  have hag : OnGrid (CITN.nL d ^ r) 1 (avoid (wInst P) (c.E ++ c'.E) (u, 0, 0, 0) r) :=
    CG.avoid_grid _ _ _ _
  have hsg : sizeQ (ghat P θ B J s MA c.D c'.D) ≤ 2 * R := by
    have h := hgg.sizeQ_le hGpos
    unfold gsz at h
    rw [one_mul] at h
    dsimp [G] at h
    have hsum := Nat.add_le_add hGs hGs
    omega
  have hsa : sizeQ (avoid (wInst P) (c.E ++ c'.E) (u, 0, 0, 0) r) ≤ 2 * R + 2 := by
    have h := hag.sizeQ_le (by positivity)
    unfold gsz at h
    rw [one_mul] at h
    have hsp := size_pow_le (CITN.nL d) r
    calc sizeQ (avoid (wInst P) (c.E ++ c'.E) (u, 0, 0, 0) r)
        ≤ Nat.size (CITN.nL d ^ r) + Nat.size (CITN.nL d ^ r) := h
      _ ≤ (r * Nat.size (CITN.nL d) + 1) + (r * Nat.size (CITN.nL d) + 1) :=
        Nat.add_le_add hsp hsp
      _ ≤ 2 * R + 2 := by omega
  have hmul1 : (mulQ (ghatM P θ B J s MA c.D c'.D).val (ghatM P θ B J s MA c.D c'.D).val).time ≤
      R ^ 4 := by
    simp only [mulQ, time_charge, NV.ghatM_val]
    have hb : 4 * R + 1 ≤ R ^ 2 := by nlinarith [hR]
    exact (Nat.pow_le_pow_left (show sizeQ (ghat P θ B J s MA c.D c'.D) +
      sizeQ (ghat P θ B J s MA c.D c'.D) + 1 ≤ 4 * R + 1 by omega) 2).trans
      ((Nat.pow_le_pow_left hb 2).trans_eq (by ring))
  have hgs2 : sizeQ (ghat P θ B J s MA c.D c'.D * ghat P θ B J s MA c.D c'.D) ≤ 4 * R := by
    have h := sizeQ_mul_le (ghat P θ B J s MA c.D c'.D) (ghat P θ B J s MA c.D c'.D)
    omega
  have hmul2 : (mulQ (avoidM (wInst P) (cNextM P wSpec 0) (cArrM P wSpec 0) (ceS V d 0 0)
      (gT V d) (CITN.nL d : ℚ) (c.E ++ c'.E) (u, 0, 0, 0) r).val
      (mulQ (ghatM P θ B J s MA c.D c'.D).val (ghatM P θ B J s MA c.D c'.D).val).val).time ≤
      R ^ 4 := by
    simp only [mulQ, time_charge, NV.avoidM_wInst_val, NV.ghatM_val]
    have hb : 7 * R ≤ R ^ 2 := by nlinarith [hR]
    exact (Nat.pow_le_pow_left (show sizeQ (avoid (wInst P) (c.E ++ c'.E) (u, 0, 0, 0) r) +
      sizeQ (ghat P θ B J s MA c.D c'.D * ghat P θ B J s MA c.D c'.D) + 1 ≤ 7 * R by omega) 2).trans
      ((Nat.pow_le_pow_left hb 2).trans_eq (by ring))
  have happ := EngA.N.herdPoolM_time_le_appendM_time c.E c'.E
  have hcast : (castQ (CITN.nL d)).time ≤ R := by
    simp only [castQ, time_charge, sizeN]
    have := size_le_self (CITN.nL d)
    omega
  have hR1 : 1 ≤ R := by omega
  have hCa : Ca ≤ Ca + Cg + 4 := by omega
  have hCg' : Cg ≤ Ca + Cg + 4 := by omega
  have hpowA := ha'.trans (Nat.pow_le_pow_right hR1 hCa)
  have hpowG := hg'.trans (Nat.pow_le_pow_right hR1 hCg')
  have hpow1 := hmul1.trans (Nat.pow_le_pow_right hR1 (by omega : 4 ≤ Ca + Cg + 4))
  have hpow2 := hmul2.trans (Nat.pow_le_pow_right hR1 (by omega : 4 ≤ Ca + Cg + 4))
  have hpowApp : (appendM c.E c'.E).time + (castQ (CITN.nL d)).time ≤ R ^ (Ca + Cg + 4) := by
    rw [happ]
    have hb : 3 * R + 5 ≤ R ^ 2 := by nlinarith [hR]
    have hle : c.E.length + c'.E.length + 5 + (castQ (CITN.nL d)).time ≤ 3 * R + 5 := by
      have hAB' : c.E.length + c'.E.length ≤ R := by omega
      omega
    exact hle.trans (hb.trans (Nat.pow_le_pow_right hR1 (by omega : 2 ≤ Ca + Cg + 4)))
  unfold hGramM
  simp only [time_bind, castQ_v, EngA.N.herdPoolM_time_le_appendM_val]
  simpa only [Nat.add_assoc] using pack5 hR hpowApp hpowA hpowG hpow1 hpow2

/-- Normalized masses of a centre pool lie on a divisor of the original mass grid. -/
theorem hPool_wgrid {A : ℕ} (l : List (HRec V d)) (hA : 0 < A)
    (hl : ∀ c ∈ l, OnGrid A 1 c.m ∧ 0 ≤ c.m) (hsum : (l.map HRec.m).sum ≤ 1) :
    ∃ Dw : ℕ, 0 < Dw ∧ Dw ≤ A ∧ ∀ c ∈ l, OnGrid Dw 1 (c.m / (l.map HRec.m).sum) := by
  have hnn : ∀ x ∈ l.map HRec.m, (0 : ℚ) ≤ x := fun x hx => by
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hx
    exact (hl c hc).2
  have hmt0 : 0 ≤ (l.map HRec.m).sum := List.sum_nonneg hnn
  obtain ⟨b, hb, -⟩ := OnGrid.list_sum (D := A) (B := 1) (l := l.map HRec.m) (fun x hx => by
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hx
    exact (hl c hc).1)
  rcases eq_or_lt_of_le hmt0 with h0 | hpos
  · refine ⟨1, one_pos, hA, fun c _ => ?_⟩
    rw [← h0, div_zero]
    exact (OnGrid.zero (D := 1)).mono (by norm_num)
  · have hAq : (0 : ℚ) < A := by exact_mod_cast hA
    have hbpos : (0 : ℚ) < b := by rw [← hb]; positivity
    have hbpos' : 0 < b := by exact_mod_cast hbpos
    have hbA : (b : ℚ) ≤ A := by
      rw [← hb]
      calc (l.map HRec.m).sum * (A : ℚ) ≤ 1 * A := mul_le_mul_of_nonneg_right hsum hAq.le
        _ = A := one_mul _
    have hbA' : b ≤ A := by exact_mod_cast hbA
    have hcast : ((b.toNat : ℕ) : ℚ) = (b : ℚ) := by
      have : ((b.toNat : ℕ) : ℤ) = b := Int.toNat_of_nonneg hbpos'.le
      exact_mod_cast this
    refine ⟨b.toNat, by omega, by omega, fun c hc => ?_⟩
    obtain ⟨⟨a, ha, -⟩, hm0⟩ := hl c hc
    refine ⟨a, ?_, ?_⟩
    · rw [hcast, ← hb, ← ha]
      field_simp
    · rw [Nat.cast_one, abs_div, abs_of_nonneg hm0, abs_of_pos hpos, div_le_one hpos]
      exact List.single_le_sum hnn _ (List.mem_map_of_mem hc)

/-- Seven stage costs below a common power are absorbed at base `R ≥ 10`. -/
theorem pack7 {R E a1 a2 a3 a4 a5 a6 a7 : ℕ} (hR : 10 ≤ R)
    (h1 : a1 ≤ R ^ E) (h2 : a2 ≤ R ^ E) (h3 : a3 ≤ R ^ E) (h4 : a4 ≤ R ^ E)
    (h5 : a5 ≤ R ^ E) (h6 : a6 ≤ R ^ E) (h7 : a7 ≤ R ^ E) :
    a1 + a2 + a3 + a4 + a5 + a6 + a7 ≤ R ^ (E + 3) := by
  have hR3 : 7 ≤ R ^ 3 := by
    have h := Nat.pow_le_pow_left (show 2 ≤ R by omega) 3
    norm_num at h ⊢
    exact (by norm_num : 7 ≤ 8).trans h
  rw [pow_add]
  have hp := Nat.mul_le_mul_left (R ^ E) hR3
  omega

/-- `2R²+1 ≤ R⁴` at base `R ≥ 10`. -/
theorem two_add_one_le_pow4 {R : ℕ} (hR : 10 ≤ R) : R ^ 2 + R ^ 2 + 1 ≤ R ^ 4 := by
  have h := Nat.pow_le_pow_left (show 2 ≤ R by omega) 2
  norm_num at h ⊢
  have h3 : 3 ≤ R ^ 2 := (by norm_num : 3 ≤ 4).trans h
  have he : R ^ 2 * R ^ 2 = R ^ 4 := by ring
  rw [← he]
  nlinarith

/-- `R+1 ≤ R²` at base `R ≥ 10`. -/
theorem add_one_le_sq {R : ℕ} (hR : 10 ≤ R) : R + 1 ≤ R ^ 2 := by
  have hp : R * 2 ≤ R * R := Nat.mul_le_mul_left R (show 2 ≤ R by omega)
  rw [pow_two]
  omega

/-- `2R+2 ≤ R²` at base `R ≥ 10`. -/
theorem two_add_two_le_sq {R : ℕ} (hR : 10 ≤ R) : 2 * R + 2 ≤ R ^ 2 := by
  have hp : R * 4 ≤ R * R := Nat.mul_le_mul_left R (show 4 ≤ R by omega)
  rw [pow_two]
  omega

/-- Time of herding one pool, from a uniform Gram-callback bound and its value grid. -/
theorem pool_uniform {A DK R Cg : ℕ} (GrM : HRec V d → HRec V d → TimeM ℚ)
    (Gr : HRec V d → HRec V d → ℚ) (hGr : ∀ c c', (GrM c c').val = Gr c c') (hA : 0 < A) (hDK : 0 < DK) (hR : 10 ≤ R)
    (cs : List (HRec V d)) (Mc : ℕ)
    (hcs : ∀ c ∈ cs, OnGrid A 1 c.m ∧ 0 ≤ c.m) (hsum : (cs.map HRec.m).sum ≤ 1)
    (hlen : cs.length ≤ R) (hMc : Mc ≤ R) (hAQ : gsz A (cs.length * 1) ≤ R ^ 2)
    (hGT : ∀ c ∈ cs, ∀ c' ∈ cs, (GrM c c').time ≤ R ^ Cg)
    (hGG : ∀ c ∈ cs, ∀ c' ∈ cs, OnGrid DK 1 (Gr c c'))
    (hcap : ∀ Dw : ℕ, Dw ≤ A → cs.length + Mc + herdCap cs.length Mc Dw 1 DK 1 + 2 ≤ R ^ 5) :
    (hPoolM GrM Mc cs).time ≤ R ^ (Cg + 63) := by
  cases cs with
  | nil => simp [hPoolM]
  | cons c0 cs =>
    set l := c0 :: cs with hl
    have hget : ∀ i : Fin l.length, l.getD i.val c0 ∈ l := fun i =>
      EngA.N.herdPoolM_time_le_getD_mem l c0 i.isLt
    have hlen1 : l.length ≤ R ^ 1 := by simpa using hlen
    have hmt : (sumL (fun c : HRec V d => (pure c.m : TimeM ℚ)) l).val = (l.map HRec.m).sum := by
      rw [sumL_val]; rfl
    have hgs1 : gsz A 1 ≤ R ^ 2 := by
      have hlen1' : 1 ≤ l.length := by rw [hl]; simp
      exact (gsz_mono (D := A) (D' := A) (B := 1) (B' := l.length * 1) le_rfl (by omega)).trans hAQ
    have hsm : ∀ c ∈ l, sizeQ c.m ≤ R ^ 2 := fun c hc =>
      ((hcs c hc).1.sizeQ_le hA).trans hgs1
    have hsmt : sizeQ (sumL (fun c : HRec V d => (pure c.m : TimeM ℚ)) l).val ≤ R ^ 2 := by
      rw [hmt]
      exact (OnGrid.list_sum (D := A) (B := 1) (l := l.map HRec.m) (fun x hx => by
        obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hx
        exact (hcs c hc).1)).sizeQ_le hA |>.trans (by simpa only [List.length_map] using hAQ)
    obtain ⟨Dw, hDw0, hDwA, hwg⟩ := hPool_wgrid l hA hcs hsum
    have hidx : ∀ (w : Fin l.length → ℚ) (K : Fin l.length → Fin l.length → ℚ),
        (hc_herdM Mc w K).val.length ≤ Mc := fun w K => by
      rw [hc_herdM_val]
      exact CriticalCounting.Walks.herd_length_le _ _ _
    have hkeep : ∀ p : Fin l.length → TimeM Bool,
        (filterL p (List.finRange l.length)).val.length ≤ R := fun p => by
      rw [filterL_val]
      exact (List.length_filter_le _ _).trans (by rw [List.length_finRange]; exact hlen)
    have h1 : (sumL (fun c : HRec V d => (pure c.m : TimeM ℚ)) l).time ≤ R ^ 9 := by
      have h := sumL_time_grid (fun c : HRec V d => (pure c.m : TimeM ℚ)) l hA (c := 0)
        (fun a _ => le_of_eq rfl) (fun a ha => (hcs a ha).1)
      have h2 : (2 * gsz A (l.length * 1) + 1) ^ 2 ≤ R ^ 8 := by
        have hbase : 2 * gsz A (l.length * 1) + 1 ≤ R ^ 2 + R ^ 2 + 1 := by omega
        refine (Nat.pow_le_pow_left hbase 2).trans ?_
        have hb : R ^ 2 + R ^ 2 + 1 ≤ R ^ 4 := two_add_one_le_pow4 hR
        exact (Nat.pow_le_pow_left hb 2).trans_eq (by ring)
      rw [zero_add] at h
      exact h.trans ((Nat.mul_le_mul hlen h2).trans_eq (by ring))
    have h2 : (tabF (s := l.length) fun i => do
        let c ← getL l i.val c0
        divQ c.m (sumL (fun c : HRec V d => (pure c.m : TimeM ℚ)) l).val).time ≤ R ^ 12 := by
      refine (tabF_time_le _ (c := R ^ 9) fun i => ?_).trans ?_
      · simp only [time_bind, getL, time_charge, val_charge, divQ]
        have hsm' := hsm _ (hget i)
        have hsize : sizeQ (l.getD i.val c0).m + sizeQ (sumL (fun c : HRec V d => (pure c.m : TimeM ℚ)) l).val + 1 ≤
            R ^ 2 + R ^ 2 + 1 := by omega
        have hp : (sizeQ (l.getD i.val c0).m + sizeQ (sumL (fun c : HRec V d => (pure c.m : TimeM ℚ)) l).val + 1) ^ 2 ≤ R ^ 8 := by
          refine (Nat.pow_le_pow_left hsize 2).trans ?_
          have hb : R ^ 2 + R ^ 2 + 1 ≤ R ^ 4 := two_add_one_le_pow4 hR
          exact (Nat.pow_le_pow_left hb 2).trans_eq (by ring)
        have hi : i.val + 1 ≤ R := by have := i.isLt; omega
        have hle : i.val + 1 + (sizeQ (l.getD i.val c0).m + sizeQ (sumL (fun c : HRec V d => (pure c.m : TimeM ℚ)) l).val + 1) ^ 2 ≤
            R + R ^ 8 := Nat.add_le_add hi hp
        have hR8 : R ≤ R ^ 8 := by
          calc R = R ^ 1 := (pow_one R).symm
            _ ≤ R ^ 8 := Nat.pow_le_pow_right (by omega) (by omega)
        have hR89 : R ^ 8 ≤ R ^ 9 := Nat.pow_le_pow_right (by omega) (by omega)
        have hsum : R + R ^ 8 ≤ 2 * R ^ 8 := by omega
        have h2' : 2 * R ^ 8 ≤ R ^ 9 := by
          rw [pow_succ R 8]
          calc 2 * R ^ 8 = R ^ 8 * 2 := by ring
            _ ≤ R ^ 8 * R := Nat.mul_le_mul_left (R ^ 8) (show 2 ≤ R by omega)
        exact hle.trans (hsum.trans h2')
      · exact EngA.N.herdPoolM_time_le_lin (by omega) hlen1
          (Nat.le_refl (R ^ 9))
    have h3 : (tabF (s := l.length) fun i => tabF (s := l.length) fun k => do
        let c ← getL l i.val c0
        let c' ← getL l k.val c0
        GrM c c').time ≤ R ^ (Cg + 9) := by
      refine (tabF_time_le _ (c := l.length * (R ^ (Cg + 3) + 1) + 1) fun i => ?_).trans ?_
      · refine tabF_time_le _ (fun k => ?_)
        simp only [time_bind, getL, time_charge, val_charge]
        have h := hGT _ (hget i) _ (hget k) |>.trans
          (Nat.pow_le_pow_right (by omega) (by omega : Cg ≤ Cg + 1))
        have hi : i.val + 1 ≤ R := by have := i.isLt; omega
        have hk : k.val + 1 ≤ R := by have := k.isLt; omega
        have hRle : R ≤ R ^ (Cg + 1) := by
          calc R = R ^ 1 := (pow_one R).symm
            _ ≤ R ^ (Cg + 1) := Nat.pow_le_pow_right (by omega) (by omega)
        have hle : i.val + 1 + (k.val + 1 + (GrM (l.getD i.val c0) (l.getD k.val c0)).time) ≤
            3 * R ^ (Cg + 1) := by omega
        have hb : 3 * R ^ (Cg + 1) ≤ R ^ (Cg + 3) := by
          have hpow : R ^ 2 * R ^ (Cg + 1) = R ^ (Cg + 3) := by rw [pow_add]; ring_nf
          rw [← hpow]
          have hR2 : 3 ≤ R ^ 2 := by nlinarith [hR]
          exact Nat.mul_le_mul_right _ hR2
        exact hle.trans hb
      · have h4 := EngA.N.herdPoolM_time_le_lin (by omega) hlen1
          (Nat.le_refl (R ^ (Cg + 3)))
        have h5 := EngA.N.herdPoolM_time_le_lin (by omega) hlen1 h4
        simpa only [show 1 + (1 + (Cg + 3) + 2) + 2 = Cg + 9 by omega] using h5
    have h4 : (hc_herdM Mc (tabF (s := l.length) fun i => do
        let c ← getL l i.val c0
        divQ c.m (sumL (fun c : HRec V d => (pure c.m : TimeM ℚ)) l).val).val
        (tabF (s := l.length) fun i => tabF (s := l.length) fun k => do
          let c ← getL l i.val c0
          let c' ← getL l k.val c0
          GrM c c').val).time ≤ R ^ 60 := by
      apply EngA.N.herdPoolM_time_le_s4 hDw0 hDK _ _ _ _ (hcap Dw hDwA)
      · intro i
        simp only [tabF_val, val_bind, getL, val_charge, divQ, hmt]
        exact hwg _ (hget i)
      · intro i k
        simp only [tabF_val, val_bind, getL, val_charge, hGr]
        exact hGG _ (hget i) _ (hget k)
    set idx := (hc_herdM Mc (tabF (s := l.length) fun i => do
      let c ← getL l i.val c0
      divQ c.m (sumL (fun c : HRec V d => (pure c.m : TimeM ℚ)) l).val).val
      (tabF (s := l.length) fun i => tabF (s := l.length) fun k => do
        let c ← getL l i.val c0
        let c' ← getL l k.val c0
        GrM c c').val).val with hidxDef
    have h5 : (filterL (fun i => anyL (fun k => eqN k.val i.val) idx)
        (List.finRange l.length)).time ≤ R ^ 8 := by
      apply EngA.N.herdPoolM_time_le_s5 (by omega) hlen hMc _ (hidx _ _)
    have h6 : (castQ Mc).time ≤ R ^ 8 := by
      have hc : (castQ Mc).time ≤ R + 1 := by
        simp only [castQ, time_charge, sizeN]
        exact Nat.add_le_add_right (size_le_self Mc) 1 |>.trans (Nat.add_le_add_right hMc 1)
      have hR2 : R + 1 ≤ R ^ 2 := by nlinarith [hR]
      exact hc.trans (hR2.trans (Nat.pow_le_pow_right (by omega) (by omega : 2 ≤ 8)))
    have hmap : ∀ (idx : List (Fin l.length)) (mtq : ℚ) (keep : List (Fin l.length)),
        idx.length ≤ Mc → sizeQ mtq ≤ R ^ 2 → keep.length ≤ R →
        (mapL (fun i => do
          let c ← getL l i.val c0
          let cnt ← countL (fun k => eqN k.val i.val) idx
          let cq ← castQ cnt
          let x ← mulQ cq mtq
          let m' ← divQ x Mc
          pure (⟨c.u, c.E, c.D, m'⟩ : HRec V d)) keep).time ≤ R ^ 16 := by
      intro idx mtq keep hidxM hsmt hkeep'
      refine (hc_mapL_time_le _ (c := R ^ 13) (fun i => ?_) keep).trans ?_
      · simp only [time_bind, getL, time_charge, val_charge, castQ, mulQ, divQ, time_pure, add_zero]
        have hcnt : (countL (fun k => eqN k.val i.val) idx).val ≤ Mc := by
          rw [countL_val]
          exact (List.length_filter_le _ _).trans hidxM
        have hct := countL_time_le (fun k => eqN k.val i.val) (c := 2 * R) (fun k => by
          simp only [eqN_time, sizeN]
          have h1 := size_le_self k.val
          have h2 := size_le_self i.val
          have := k.isLt
          have := i.isLt
          omega) idx
        have hct' : (countL (fun k => eqN k.val i.val) idx).time ≤ R * (2 * R + 2) + 2 := by
          refine hct.trans (Nat.add_le_add_right (Nat.mul_le_mul (hidxM.trans hMc) (by omega)) 2)
        have hcntQ : sizeQ ((countL (fun k => eqN k.val i.val) idx).val : ℚ) ≤ R + 1 := by
          rw [sizeQ_natCast]
          exact Nat.add_le_add_right (size_le_self ((countL (fun k => eqN k.val i.val) idx).val)) 1 |>.trans
            (Nat.add_le_add_right (hcnt.trans hMc) 1)
        have hMcQ : sizeQ (Mc : ℚ) ≤ R + 1 := by
          rw [sizeQ_natCast]
          exact Nat.add_le_add_right (size_le_self Mc) 1 |>.trans (Nat.add_le_add_right hMc 1)
        have hb1 : R + R ^ 2 + 2 ≤ R ^ 4 := by
          have h := two_add_one_le_pow4 hR
          have hself : R + 1 ≤ R ^ 2 := add_one_le_sq hR
          omega
        have hb2 : R + R ^ 2 + R + 3 ≤ R ^ 4 := by
          have h := two_add_one_le_pow4 hR
          have hself : 2 * R + 2 ≤ R ^ 2 := two_add_two_le_sq hR
          omega
        have hsize2 : sizeQ (((countL (fun k => eqN k.val i.val) idx).val : ℚ) * mtq) ≤ R + R ^ 2 + 1 := by
          have h := sizeQ_mul_le ((countL (fun k => eqN k.val i.val) idx).val : ℚ) mtq
          omega
        have hdiv : (sizeQ ((countL (fun k => eqN k.val i.val) idx).val : ℚ) + sizeQ mtq + 1) ^ 2 +
            (sizeQ (((countL (fun k => eqN k.val i.val) idx).val : ℚ) * mtq) + sizeQ (Mc : ℚ) + 1) ^ 2 ≤
            R ^ 9 := by
          have hsum1 : sizeQ ((countL (fun k => eqN k.val i.val) idx).val : ℚ) + sizeQ mtq + 1 ≤
              R + R ^ 2 + 2 := by omega
          have hsum2 : sizeQ (((countL (fun k => eqN k.val i.val) idx).val : ℚ) * mtq) +
              sizeQ (Mc : ℚ) + 1 ≤ R + R ^ 2 + R + 3 := by omega
          refine (Nat.add_le_add (Nat.pow_le_pow_left hsum1 2) (Nat.pow_le_pow_left hsum2 2)).trans ?_
          have hp : (R + R ^ 2 + 2) ^ 2 + (R + R ^ 2 + R + 3) ^ 2 ≤ R ^ 9 := by
            calc (R + R ^ 2 + 2) ^ 2 + (R + R ^ 2 + R + 3) ^ 2
                ≤ (R ^ 4) ^ 2 + (R ^ 4) ^ 2 :=
              Nat.add_le_add (Nat.pow_le_pow_left hb1 2) (Nat.pow_le_pow_left hb2 2)
            _ = 2 * R ^ 8 := by ring
            _ = R ^ 8 * 2 := by ring
            _ ≤ R ^ 8 * R := Nat.mul_le_mul_left (R ^ 8) (show 2 ≤ R by omega)
            _ = R ^ 9 := by rw [pow_succ R 8]
          exact hp
        have hc : (castQ (countL (fun k => eqN k.val i.val) idx).val).time ≤ R + 1 := by
          simp only [castQ, time_charge, sizeN]
          have hsize := size_le_self ((countL (fun k => eqN k.val i.val) idx).val)
          omega
        have hi : i.val + 1 ≤ R := by have := i.isLt; omega
        have hct4 : (countL (fun k => eqN k.val i.val) idx).time ≤ R ^ 4 := by
          refine hct'.trans ?_
          have h100 : 10 ^ 2 ≤ R ^ 2 := Nat.pow_le_pow_left hR 2
          have h6 : 6 ≤ R ^ 2 := by omega
          have hmul : 6 * R ^ 2 ≤ R ^ 2 * R ^ 2 := Nat.mul_le_mul_right (R ^ 2) h6
          have he : R ^ 2 * R ^ 2 = R ^ 4 := by ring
          rw [← he]
          have hstrong := two_add_two_le_sq hR
          ring_nf
          omega
        have hct10 := hct4.trans (Nat.pow_le_pow_right (by omega) (by omega : 4 ≤ 10))
        have hdiv10 := hdiv.trans (Nat.pow_le_pow_right (by omega) (by omega : 9 ≤ 10))
        have hR10 : R + 1 ≤ R ^ 10 := by
          have hR2 : R + 1 ≤ R ^ 2 := add_one_le_sq hR
          exact hR2.trans (Nat.pow_le_pow_right (by omega) (by omega : 2 ≤ 10))
        have hc10 := hc.trans hR10
        have hR10' : R ≤ R ^ 10 := by
          calc R = R ^ 1 := (pow_one R).symm
            _ ≤ R ^ 10 := Nat.pow_le_pow_right (by omega) (by omega)
        have hi10 := hi.trans hR10'
        simp only [castQ, time_charge] at hc10
        have hpack : i.val + 1 + ((countL (fun k => eqN k.val i.val) idx).time +
            (sizeN (countL (fun k => eqN k.val i.val) idx).val + 1 +
              ((sizeQ ((countL (fun k => eqN k.val i.val) idx).val : ℚ) + sizeQ mtq + 1) ^ 2 +
                (sizeQ (((countL (fun k => eqN k.val i.val) idx).val : ℚ) * mtq) +
                  sizeQ (Mc : ℚ) + 1) ^ 2))) ≤ 4 * R ^ 10 := by omega
        have h4R : 4 ≤ R ^ 3 := by
          have h := Nat.pow_le_pow_left hR 3
          omega
        have hmul := Nat.mul_le_mul_right (R ^ 10) h4R
        rw [← pow_add] at hmul
        exact hpack.trans hmul
      · exact EngA.N.herdPoolM_time_le_lin (by omega) (show keep.length ≤ R ^ 1 by simpa using hkeep')
          (Nat.le_refl (R ^ 13))
    have h7 := hmap idx (sumL (fun c : HRec V d => (pure c.m : TimeM ℚ)) l).val
      (filterL (fun i => anyL (fun k => eqN k.val i.val) idx) (List.finRange l.length)).val
      (hidx _ _) hsmt (hkeep _)
    have key : ∀ {a1 a2 a3 a4 a5 a6 a7 : ℕ}, a1 ≤ R ^ 9 → a2 ≤ R ^ 12 →
        a3 ≤ R ^ (Cg + 9) → a4 ≤ R ^ 60 → a5 ≤ R ^ 8 → a6 ≤ R ^ 8 → a7 ≤ R ^ 16 →
        a1 + (a2 + (a3 + (a4 + (a5 + (a6 + a7))))) ≤ R ^ (Cg + 63) := by
      intro a1 a2 a3 a4 a5 a6 a7 h1' h2' h3' h4' h5' h6' h7'
      have m1 := h1'.trans (Nat.pow_le_pow_right (by omega) (by omega : 9 ≤ Cg + 60))
      have m2 := h2'.trans (Nat.pow_le_pow_right (by omega) (by omega : 12 ≤ Cg + 60))
      have m3 := h3'.trans (Nat.pow_le_pow_right (by omega) (by omega : Cg + 9 ≤ Cg + 60))
      have m4 := h4'.trans (Nat.pow_le_pow_right (by omega) (by omega : 60 ≤ Cg + 60))
      have m5 := h5'.trans (Nat.pow_le_pow_right (by omega) (by omega : 8 ≤ Cg + 60))
      have m6 := h6'.trans (Nat.pow_le_pow_right (by omega) (by omega : 8 ≤ Cg + 60))
      have m7 := h7'.trans (Nat.pow_le_pow_right (by omega) (by omega : 16 ≤ Cg + 60))
      have hp := pack7 (E := Cg + 60) hR m1 m2 m3 m4 m5 m6 m7
      simpa only [Nat.add_assoc, show Cg + 60 + 3 = Cg + 63 by omega] using hp
    simp only [hPoolM]
    exact key h1 h2 h3 h4 h5 h6 h7

/-- `hExtend` has at most one candidate per letter. -/
theorem hExtend_length_le (P : DirectedProblem V d) (c : HRec V d) :
    (hExtend P c).length ≤ CITN.nL d := by
  unfold hExtend CITN.nL
  rw [List.length_flatMap]
  refine (hc_sum_map_le_mul _ _ (c := 1) fun ℓ _ => ?_).trans (by simp)
  dsimp only
  split_ifs <;> simp

end CritFPTAS.CITNM.cx2
