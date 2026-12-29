import CritFPTAS.CostfixRun
import CritFPTAS.MSARunN_algParM_val
import CritFPTAS.MSARunN_algParM_time
import CritFPTAS.MSARunN_matTabsM_time
import CritFPTAS.MSARunN_runE_bounds
import CritFPTAS.MSARunDefs
import CritFPTAS.MSATabN_kOf_le
import CritFPTAS.specv3N_runEndpointBoundT_v3
import CritFPTAS.lopercN_extract_bits

/-! RUN-M T10, using V12, V15, T2, T3, T8, T9 and the upstream hypotheses of MSARunNodes.lean:400. -/

namespace CritFPTAS.MSARun

open CriticalCounting.Ising.Cost
open CriticalCounting.Ising.Cost.TimeM
open CriticalCounting.Walks.Cost (sumF sumSz sumF_time_sz sizeQ_sumF_le tabF)
open CritFPTAS.KEnum
open CritFPTAS.MSA (MSAConsts TabParams)
open CritFPTAS.LOPerc.N (exB_P1)

variable {d : ℕ}

section Key

attribute [local gcongr] size_mono

set_option maxHeartbeats 4000000 in
/-- Both the computation and the value of the key price in MSARunDefs.lean:230. -/
private theorem keyPriceBound :
    ∃ E : ℕ, ∀ Z d n k m : ℕ, d ≤ Z → n ≤ Z → k ≤ Z → m ≤ Z →
      (ceKM d n k m).time + (ceKM d n k m).val ≤ (Z + 2) ^ E := by
  have hp : exB_P1 (fun z => (ceKM z z z z).time + (ceKM z z z z).val) := by
    simp only [ceKM, time_bind, val_bind, mulN, addN, time_charge, val_charge, sizeN]
    repeat' (first
      | with_reducible exact exB_P1.var
      | with_reducible apply exB_P1.add
      | with_reducible apply exB_P1.mul
      | with_reducible apply exB_P1.pow
      | with_reducible apply exB_P1.size
      | with_reducible apply exB_P1.const)
  obtain ⟨E, h⟩ := hp
  refine ⟨E, fun Z d n k m hd hn hk hm => le_trans ?_ (h Z)⟩
  simp only [ceKM, time_bind, val_bind, mulN, addN, time_charge, val_charge, sizeN]
  gcongr

end Key

set_option maxHeartbeats 2000000 in
/-- The two sums of MSARunDefs.lean:103, including the bit sizes of the partial sums. -/
private theorem rootReadBound :
    ∃ E : ℕ, ∀ {V : Type} [DecidableEq V] {d L : ℕ} (x : LRep V d L) (Z : ℕ),
      L ≤ Z → x.size ≤ Z →
      (rootValLM x).time + sizeQ (rootValLM x).val ≤ (Z + 2) ^ E := by
  let inner := fun z : ℕ => z * (z + (z + (z + 1) ^ 2) + (2 * sumSz z z + 1) ^ 2)
  let cost := fun z : ℕ => z + (z + (inner z + (z + sumSz z z + 1) ^ 2))
  let outer := fun z : ℕ => z * (cost z + (2 * sumSz z (z + sumSz z z) + 1) ^ 2)
  have hp : exB_P1 (fun z => z + 1 + 1 + outer z + sumSz z (z + sumSz z z) + 1) := by
    unfold outer cost inner sumSz
    repeat' (first
      | with_reducible exact exB_P1.var
      | with_reducible apply exB_P1.add
      | with_reducible apply exB_P1.mul
      | with_reducible apply exB_P1.pow
      | with_reducible apply exB_P1.size
      | with_reducible apply exB_P1.const)
  obtain ⟨E, h⟩ := hp
  refine ⟨E, ?_⟩
  intro V _ d L x Z hL hx
  refine le_trans ?_ (h Z)
  have htest : (ltN 0 L).time ≤ Z + 1 := by
    simp only [ltN, time_charge, sizeN, Nat.size_zero, zero_add]
    exact Nat.succ_le_succ ((size_le_self _).trans hL)
  by_cases hl : 0 < L
  · let m := x ⟨0, hl⟩
    have hm : m.size ≤ Z := (I4.mix_size_le_LRep x ⟨0, hl⟩).trans hx
    have hlen := m.len_le_size.trans hm
    let dot := fun (c : CPRepT V d) (j : Fin c.r) => do
      let a ← readF c.v j
      let b ← readF c.u j
      mulQ a b
    let term := fun i : Fin m.len => do
      let a ← readF m.coef i
      let c ← readF m.comp i
      let s ← sumF (dot c)
      mulQ a s
    have hterm (i : Fin m.len) :
        (term i).time ≤ cost Z ∧ sizeQ (term i).val ≤ Z + sumSz Z Z := by
      let c := m.comp i
      have hc : c.size ≤ Z := (I4.comp_size_le_mix m i).trans hm
      have hr := c.r_le_size.trans hc
      have huv (j : Fin c.r) : sizeQ (c.v j) + sizeQ (c.u j) ≤ Z := by
        rw [add_comm]
        exact (Finset.single_le_sum (f := fun k => sizeQ (c.u k) + sizeQ (c.v k))
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans ((Nat.le_add_left _ _).trans hc)
      have hs (j : Fin c.r) : sizeQ (dot c j).val ≤ Z :=
        (sizeQ_mul_le _ _).trans (huv j)
      have ht (j : Fin c.r) : (dot c j).time ≤ Z + (Z + (Z + 1) ^ 2) := by
        have hj : j.val + 1 ≤ Z := j.isLt.trans_le hr
        exact Nat.add_le_add hj (Nat.add_le_add hj (Nat.pow_le_pow_left (Nat.succ_le_succ (huv j)) 2))
      have hi : i.val + 1 ≤ Z := i.isLt.trans_le hlen
      have ht' : (sumF (dot c)).time ≤ inner Z := sumF_time_sz _ hr ht hs
      have hs' := Nat.add_le_add ((m.sizeQ_coef_le_size i).trans hm) (sizeQ_sumF_le _ hs hr)
      exact ⟨Nat.add_le_add hi (Nat.add_le_add hi (Nat.add_le_add ht'
        (Nat.pow_le_pow_left (Nat.succ_le_succ hs') 2))), (sizeQ_mul_le _ _).trans hs'⟩
    have ht : (sumF term).time ≤ outer Z :=
      sumF_time_sz _ hlen (fun i => (hterm i).1) (fun i => (hterm i).2)
    have hs := sizeQ_sumF_le term (fun i => (hterm i).2) hlen
    simp only [rootValLM, Costfix.checkedM_eq, time_bind, val_bind, dif_pos hl]
    change (ltN 0 L).time + (1 + (sumF term).time) + sizeQ (sumF term).val ≤ _
    omega
  · simp only [rootValLM, Costfix.checkedM_eq, time_bind, val_bind, dif_neg hl, time_pure, val_pure, sizeQ_zero]
    omega

set_option maxHeartbeats 1500000 in
/-- Control both table factors with a comparison radius, via AlgTCost.lean:62,92. -/
private theorem tableCosts (K : MSAConsts d) (hB : MSA.BoundsK MSATab.tabQ K) :
    ∃ Kt W : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d)
      (N : ℕ), 1 ≤ N →
      let n := Fintype.card V
      let s := K.c.s d n (epsN N)
      (d + 2) ^ MSATab.kOf K.tp n s ≤ (n + N + 2) ^ W ∧
      ∃ Ns mm : ℕ, tabW d Kt Ns mm Ns ≤ (n + N + 2) ^ W ∧
        ∀ t, TabBound (MSATab.tabQ K.tp V P (fun _ => 0) n s t).tab Kt Ns mm Ns := by
  obtain ⟨C, a, CJ, ht⟩ := hB.2.2.2.2
  let b := 5 * K.tp.X + K.tp.Cv
  -- Changing Cg here preserves s definitionally. Neither exponent needs to fit in K.c.Cg.
  let c := { K.c with Cg := ⌈C⌉₊ + b }
  have hC : C ≤ c.Cg := (Nat.le_ceil C).trans (Nat.cast_le.mpr (Nat.le_add_right _ _))
  have hb : (b : ℝ) ≤ c.Cg := Nat.cast_le.mpr (Nat.le_add_left _ _)
  have p := c.poly_R K.hd hB.2.1
  have pw := ((p.pow ⌊C⌋₊).mul (p.pow (⌊C⌋₊ * qEff d))).add p
  obtain ⟨W, hw⟩ := (pw.add (p.pow (d + 2))).le_pow
  refine ⟨⌊C⌋₊, W, ?_⟩
  intro V _ _ P N hN
  let n := Fintype.card V
  let s := K.c.s d n (epsN N)
  have hε := epsN_pos hN
  have hs : 0 < s := K.c.s_pos n K.hd hB.2.1 hε
  have hs2 : s < 1 / 2 := (K.c.s_le n).trans_lt (by norm_num)
  obtain ⟨_, hD⟩ := DampQ.dampSpecT_dampQ K.hd
  have res := ht V P (DampQ.dampQ V P n) s hs hs2 (hD V P n (Finset.card_le_univ _)).1
  have hC0 : 0 ≤ C := (Nat.cast_nonneg _).trans (res 0).1
  let Ns := ⌊gaugeExp C n s⌋₊
  let mm := ⌊C * scaleL n s⌋₊
  have hW := c.tabW_le K.hd hB.2.1 (n := n) hε hC0 hC
  have hk : MSATab.kOf K.tp n s ≤ ⌊(b : ℝ) * scaleL n s⌋₊ :=
    Nat.le_floor (MSATab.kOf_le_proof K.tp n hs hs2)
  have hq := c.qpow_le K.hd hB.2.1 (n := n) hε (Nat.cast_nonneg b) hb 1 (d + 2) (by omega)
  rw [one_mul, one_mul] at hq
  have hpow : (((d + 2) ^ MSATab.kOf K.tp n s : ℕ) : ℚ) ≤ c.R d n (epsN N) ^ (d + 2) := by
    have h : ((d + 2 : ℕ) : ℝ) ^ MSATab.kOf K.tp n s ≤
        ((c.R d n (epsN N) : ℚ) : ℝ) ^ (d + 2) :=
      (pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ d + 2 by omega)) hk).trans hq
    exact_mod_cast h
  have hsum : tabW d ⌊C⌋₊ Ns mm Ns + (d + 2) ^ MSATab.kOf K.tp n s ≤ (n + N + 2) ^ W := by
    exact_mod_cast (add_le_add hW hpow).trans (hw n N hN)
  exact ⟨(Nat.le_add_left _ _).trans hsum, Ns, mm, (Nat.le_add_right _ _).trans hsum,
    fun t => tabBound_of_tableRes (res t)⟩

-- Local notation expands the upstream propositions of MSARunNodes.lean:31–80.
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

set_option quotPrecheck false in
local notation "U_tabLawM_val" =>
  (∀ {d : ℕ} (tp : TabParams) (V : Type) [Fintype V] [DecidableEq V]
    (P : DirectedProblem V d) (Dp : V → ℚ) (n : ℕ) (q : ℚ) (t : ℕ)
    (i : Fin (MSATab.tabQ tp V P Dp n q t).tab.k) (p : Option V) (c : V) (ℓ : Letter d)
    (T : List V),
    (MSATab.tabLawM tp P n q i.val p c ℓ T).val = (MSATab.tabQ tp V P Dp n q t).tab.law i t p c ℓ T)

set_option quotPrecheck false in
local notation "U_tabRowM_time" =>
  (∀ {d : ℕ} (tp : TabParams), ∃ C : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V]
    (P : DirectedProblem V d) (n : ℕ) (q : ℚ) (p : Option V) (c : V) (ℓ : Letter d),
    (MSATab.tabRowM tp P n q p c ℓ).time ≤
      (Fintype.card V + n + sizeQ q + 2) ^ C * (d + 2) ^ (C * MSATab.kOf tp n q))

set_option quotPrecheck false in
local notation "U_tabLawM_time" =>
  (∀ {d : ℕ} (tp : TabParams), ∃ C : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V]
    (P : DirectedProblem V d) (Dp : V → ℚ) (n : ℕ) (q : ℚ) (t : ℕ)
    (i : Fin (MSATab.tabQ tp V P Dp n q t).tab.k) (p : Option V) (c : V) (ℓ : Letter d)
    (T : List V),
    (MSATab.tabLawM tp P n q i.val p c ℓ T).time ≤
      (Fintype.card V + n + sizeQ q + 2) ^ C * (d + 2) ^ (C * MSATab.kOf tp n q))

set_option quotPrecheck false in
local notation "U_tabEnum_length" =>
  (∀ {d : ℕ} (tp : TabParams), ∃ C : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V]
    (P : DirectedProblem V d) (Dp : V → ℚ) (n : ℕ) (q : ℚ) (t : ℕ)
    (i : Fin (MSATab.tabQ tp V P Dp n q t).tab.k) (p : Option V) (c : V) (ℓ : Letter d),
    ((MSATab.tabQ tp V P Dp n q t).enum.L i t p c ℓ).length ≤ C * (d + 2) ^ (C * MSATab.kOf tp n q))

set_option maxHeartbeats 5000000 in
/-- The time and output size of the fixed run at reciprocal accuracy, MSARunNodes.lean:400. -/
theorem zhatRunM_time_proof
    (Hiter : ∀ {V : Type} [Fintype V] [DecidableEq V]
      (Hcv : U_citNM_val) (p : Prec) (n ceK : ℕ) {rt : ℕ} (tab : LocalTable d rt)
      (hd : 2 ≤ d) (sCard : ℕ) (P : DirectedProblem V d) (tabs : ℕ → PublicTable V d)
      (sEs : (t : ℕ) → SuppEnum (tabs t)) (lawT : ℕ → Option V → V → Letter d → List V → TimeM ℚ)
      (hT : ∀ t' (i : Fin (tabs t').k) j q c ℓ T, (lawT i.val q c ℓ T).val = (tabs t').law i j q c ℓ T)
      (hk : ∀ t' t'', (tabs t').k = (tabs t'').k) (hn : n = Fintype.card V) (hS : sCard = P.S.card)
      (Lv : ℕ) (R γ ηL ηC : ℚ) (j : ℕ),
      (repIterM p n ceK (locC tab) hd sCard P tabs sEs lawT Lv R γ ηL ηC j).val =
        MSA.repIterE (CompC.compressQS p) LOPerc.lmoPerc (ContactAsm.contactQE hd tab p) V P tabs sEs
          Lv R γ ηL ηC j)
    (Hstep : ∀ (Hcv : U_citNM_val) (Hct : U_citNM_time) (Hlaw : U_tabLawM_val)
      (K : MSAConsts d), ∃ C : ℕ, ∀ (ceK cL N Kt Ns mm B S : ℕ) (V : Type) [Fintype V]
        [DecidableEq V] (P : DirectedProblem V d) (q R γ ηL ηC : ℚ)
        (x : LPair V d (Fintype.card V)),
        0 < ηL → 0 < ηC →
        (∀ t (i : Fin (MSATab.tabQ K.tp V P (fun _ => 0) (Fintype.card V) q t).tab.k) p c ℓ T,
          (MSATab.tabLawM K.tp P (Fintype.card V) q i.val p c ℓ T).time ≤ cL) →
        (∀ t (i : Fin (MSATab.tabQ K.tp V P (fun _ => 0) (Fintype.card V) q t).tab.k) j p c ℓ,
          ((MSATab.tabQ K.tp V P (fun _ => 0) (Fintype.card V) q t).enum.L i j p c ℓ).length ≤ N) →
        (∀ t, TabBound (MSATab.tabQ K.tp V P (fun _ => 0) (Fintype.card V) q t).tab Kt Ns mm B) →
        Fintype.card V ≤ S → x.1.size + x.2.size ≤ S →
        (∀ t : Fin (Fintype.card V), (x.1 t).gauge ≤ 1 ∧ (x.2 t).gauge ≤ 1) →
        |R| ≤ S → sizeQ R + sizeQ γ + sizeQ ηL + sizeQ ηC + ⌈ηL⁻¹⌉₊ + ⌈ηC⁻¹⌉₊ ≤ S →
        (∀ t : Fin (Fintype.card V),
          (ContactAsm.contactQE K.hd K.tab K.p V P
              (fun t => (MSATab.tabQ K.tp V P (fun _ => 0) (Fintype.card V) q t).tab)
              (fun t => (MSATab.tabQ K.tp V P (fun _ => 0) (Fintype.card V) q t).enum)
              (Fintype.card V) (scalePairL R x) t ηL).1.size +
            (ContactAsm.contactQE K.hd K.tab K.p V P
              (fun t => (MSATab.tabQ K.tp V P (fun _ => 0) (Fintype.card V) q t).tab)
              (fun t => (MSATab.tabQ K.tp V P (fun _ => 0) (Fintype.card V) q t).enum)
              (Fintype.card V) (scalePairL R x) t ηL).2.size ≤ S ∧
          (ContactAsm.contactQE K.hd K.tab K.p V P
              (fun t => (MSATab.tabQ K.tp V P (fun _ => 0) (Fintype.card V) q t).tab)
              (fun t => (MSATab.tabQ K.tp V P (fun _ => 0) (Fintype.card V) q t).enum)
              (Fintype.card V) (scalePairL R x) t ηL).1.EndpointLE (S : ℝ) ∧
          (ContactAsm.contactQE K.hd K.tab K.p V P
              (fun t => (MSATab.tabQ K.tp V P (fun _ => 0) (Fintype.card V) q t).tab)
              (fun t => (MSATab.tabQ K.tp V P (fun _ => 0) (Fintype.card V) q t).enum)
              (Fintype.card V) (scalePairL R x) t ηL).2.EndpointLE (S : ℝ) ∧
          ((MSA.linPairE (ContactAsm.contactQE K.hd K.tab K.p) LOPerc.lmoPerc V P
              (fun t => (MSATab.tabQ K.tp V P (fun _ => 0) (Fintype.card V) q t).tab)
              (fun t => (MSATab.tabQ K.tp V P (fun _ => 0) (Fintype.card V) q t).enum)
              (scalePairL R x) ηL).1 t).size +
            ((MSA.linPairE (ContactAsm.contactQE K.hd K.tab K.p) LOPerc.lmoPerc V P
              (fun t => (MSATab.tabQ K.tp V P (fun _ => 0) (Fintype.card V) q t).tab)
              (fun t => (MSATab.tabQ K.tp V P (fun _ => 0) (Fintype.card V) q t).enum)
              (scalePairL R x) ηL).2 t).size ≤ S) →
        (repStepM K.p (Fintype.card V) ceK (locC K.tab) K.hd P.S.card P
            (fun t => (MSATab.tabQ K.tp V P (fun _ => 0) (Fintype.card V) q t).tab)
            (fun t => (MSATab.tabQ K.tp V P (fun _ => 0) (Fintype.card V) q t).enum)
            (fun i p c ℓ T => MSATab.tabLawM K.tp P (Fintype.card V) q i p c ℓ T) R γ ηL ηC x).time ≤
          (ceK + 1) * (tabW d Kt Ns mm B + (N + 2) ^ (2 * Kt + 2) + S + cL + 2) ^ C)
    (Hcv : U_citNM_val) (Hct : U_citNM_time) (Hlaw : U_tabLawM_val)
    (Hrow : U_tabRowM_time) (HlawT : U_tabLawM_time) (Hlen : U_tabEnum_length)
    (K : MSAConsts d) (hB : MSA.BoundsK MSATab.tabQ K) :
    ∃ C : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (vs : List V)
      (cover : ∀ v, v ∈ vs) (N : ℕ), 1 ≤ N → vs.length ≤ Fintype.card V →
      (zhatRunM K V P vs cover (Fintype.card V) P.S.card (epsN N)).time ≤ (Fintype.card V + N + 2) ^ C ∧
      sizeQ (zhatRunM K V P vs cover (Fintype.card V) P.S.card (epsN N)).val ≤
        (Fintype.card V + N + 2) ^ C := by
  obtain ⟨A, hA⟩ := algParM_time_proof (d := d) K.c
  obtain ⟨M, hM⟩ := matTabsM_time_proof (d := d) Hrow K.tp (K.r + 2)
  obtain ⟨D, hD⟩ := runE_bounds_proof K hB
  obtain ⟨J, hJ⟩ := Hstep Hcv Hct Hlaw K
  obtain ⟨L, hL⟩ := @HlawT d K.tp
  obtain ⟨B, hBlen⟩ := @Hlen d K.tp
  obtain ⟨Kt, W, hW⟩ := tableCosts K hB
  obtain ⟨E, hE⟩ := keyPriceBound
  obtain ⟨F, hF⟩ := rootReadBound
  obtain ⟨G, hG⟩ := (K.c.poly_R K.hd hB.2.1).le_pow
  obtain ⟨I, hI⟩ := ((AlgConsts.poly_ceil (K.c.poly_etaLTInv K.hd hB.2.1)).add
    (AlgConsts.poly_ceil (K.c.poly_etaCTInv K.hd hB.2.1))).le_pow
  -- All exponents are fixed before the graph, the list and the reciprocal accuracy.
  let X (z : ℕ) := z + 2
  let S (z : ℕ) := z + X z ^ D + X z ^ A + X z ^ I + X z ^ G
  let table (e z : ℕ) := (z + z + z + X z ^ A + 2) ^ e * (X z ^ W) ^ e
  let rows (z : ℕ) := B * (X z ^ W) ^ B
  let key (z : ℕ) := (d + z + table M z + 2) ^ E
  let step (z : ℕ) := (key z + 1) *
    (X z ^ W + (rows z + 2) ^ (2 * Kt + 2) + S z + table L z + 2) ^ J
  let readCost (z : ℕ) := (S z + 2) ^ F
  let runTime (z : ℕ) := X z ^ A + (table M z + (key z +
    (z + 1 + X z ^ D * step z + (readCost z + (X z ^ A + readCost z + 1) ^ 2))))
  have hp : exB_P1 (fun z => runTime z + (X z ^ A + readCost z)) := by
    have pv := exB_P1.var
    have pX : exB_P1 X := pv.add (exB_P1.const 2)
    have pA := pX.pow A
    have pS : exB_P1 S :=
      (((pv.add (pX.pow D)).add pA).add (pX.pow I)).add (pX.pow G)
    have pT (e : ℕ) : exB_P1 (table e) :=
      (((((pv.add pv).add pv).add pA).add (exB_P1.const 2)).pow e).mul ((pX.pow W).pow e)
    have pRows : exB_P1 rows := (exB_P1.const B).mul ((pX.pow W).pow B)
    have pKey : exB_P1 key :=
      ((((exB_P1.const d).add pv).add (pT M)).add (exB_P1.const 2)).pow E
    have pRead : exB_P1 readCost := (pS.add (exB_P1.const 2)).pow F
    unfold runTime step
    repeat' (first
      | with_reducible assumption
      | with_reducible apply exB_P1.add
      | with_reducible apply exB_P1.mul
      | with_reducible apply exB_P1.pow
      | with_reducible apply pT
      | with_reducible apply exB_P1.const)
  obtain ⟨C, hC⟩ := hp
  refine ⟨C, ?_⟩
  intro V _ _ P vs cover N hN hvs
  let n := Fintype.card V
  let z := n + N
  let ε := epsN N
  let s := K.c.s d n ε
  let R := K.c.R d n ε
  let γ := K.c.gamma d n ε
  let ηL := K.c.etaLT d n ε
  let ηC := K.c.etaCT d n ε
  let steps := K.c.steps d n ε
  have hn : n ≤ z := Nat.le_add_right _ _
  have hvs' : vs.length ≤ z := hvs.trans hn
  obtain ⟨hpar, hbits⟩ := hA n N hN
  rw [algParM_val_proof] at hbits
  change sizeQ s + sizeQ R + sizeQ γ + sizeQ ηL + sizeQ ηC ≤ X z ^ A at hbits
  have hsz : sizeQ s ≤ X z ^ A := by omega
  have hRsz : sizeQ R ≤ X z ^ A := by omega
  have hinv : ⌈ηL⁻¹⌉₊ + ⌈ηC⁻¹⌉₊ ≤ X z ^ I := by
    change _ ≤ (n + N + 2) ^ I
    exact_mod_cast hI n N hN
  have hR : |R| ≤ (S z : ℚ) := by
    rw [abs_of_nonneg (zero_le_one.trans (K.c.one_le_R n K.hd hB.2.1 (epsN_pos hN)))]
    have hg : R ≤ (((n + N + 2) ^ G : ℕ) : ℚ) := by exact_mod_cast hG n N hN
    exact hg.trans (Nat.cast_le.mpr (Nat.le_add_left _ _))
  have hacc : sizeQ R + sizeQ γ + sizeQ ηL + sizeQ ηC + ⌈ηL⁻¹⌉₊ + ⌈ηC⁻¹⌉₊ ≤ S z := by
    unfold S
    omega
  have hnS : n ≤ S z := by unfold S; omega
  have hDS : X z ^ D ≤ S z := by unfold S; omega
  have hDS' : ((X z ^ D : ℕ) : ℝ) ≤ S z := Nat.cast_le.mpr hDS
  obtain ⟨hk, Ns, mm, hwidth, htab⟩ := hW V P N hN
  have hk' (e : ℕ) : (d + 2) ^ (e * MSATab.kOf K.tp n s) ≤ (X z ^ W) ^ e := by
    rw [mul_comm e, pow_mul]
    exact Nat.pow_le_pow_left hk e
  let st := matTabsM K.tp P vs n s (K.r + 2)
  have hst : st.time + st.val.1.1 + st.val.1.2 ≤ table M z := by
    refine (hM V P vs n s).trans (Nat.mul_le_mul (Nat.pow_le_pow_left ?_ M) (hk' M))
    exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hn hvs') hn) hsz) le_rfl
  let price := ceKM d n st.val.1.1 st.val.1.2
  have hkey : price.time + price.val ≤ key z :=
    hE (d + z + table M z) d n st.val.1.1 st.val.1.2 (by omega) (by omega) (by omega) (by omega)
  let tabs := fun t => (MSATab.tabQ K.tp V P (fun _ => 0) n s t).tab
  let sEs : (t : ℕ) → SuppEnum (tabs t) :=
    fun t => (MSATab.tabQ K.tp V P (fun _ => 0) n s t).enum
  let law := MSATab.tabLawM K.tp P n s
  have hlaw (t : ℕ) (i : Fin (tabs t).k) (p : Option V) (c : V) (ℓ : Letter d) (T : List V) :
      (law i.val p c ℓ T).time ≤ table L z := by
    refine (hL V P (fun _ => 0) n s t i p c ℓ T).trans
      (Nat.mul_le_mul (Nat.pow_le_pow_left ?_ L) (hk' L))
    exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
      (hn.trans (Nat.le_add_right _ _)) hn) hsz) le_rfl
  have hlen (t : ℕ) (i : Fin (tabs t).k) (j : ℕ) (p : Option V) (c : V) (ℓ : Letter d) :
      ((sEs t).L i j p c ℓ).length ≤ rows z :=
    (hBlen V P (fun _ => 0) n s j i p c ℓ).trans (Nat.mul_le_mul_left B (hk' B))
  let it := fun j => repIterM K.p n price.val (locC K.tab) K.hd P.S.card P tabs sEs law n R γ ηL ηC j
  let pureIt := MSA.repIterE (CompC.compressQS K.p) LOPerc.lmoPerc
    (ContactAsm.contactQE K.hd K.tab K.p) V P tabs sEs n R γ ηL ηC
  have hval (j : ℕ) : (it j).val = pureIt j :=
    Hiter Hcv K.p n price.val K.tab K.hd P.S.card P tabs sEs law
      (fun _ i j p c ℓ T => Hlaw K.tp V P (fun _ => 0) n s j i p c ℓ T)
      (fun _ _ => rfl) rfl rfl n R γ ηL ηC j
  obtain ⟨hsteps, hstate⟩ := hD V P N hN
  have hstep (j : ℕ) :
      (repStepM K.p n price.val (locC K.tab) K.hd P.S.card P tabs sEs law R γ ηL ηC
        (it j).val).time ≤ step z := by
    rw [hval]
    obtain ⟨hszj, ht⟩ := hstate j
    refine (hJ price.val (table L z) (rows z) Kt Ns mm Ns (S z) V P s R γ ηL ηC
      (pureIt j) (K.c.etaLT_pos K.hd hB.2.1 hN) (K.c.etaCT_pos K.hd hB.2.1 hB.1 hN)
      hlaw hlen htab hnS (hszj.trans hDS) (fun t => ⟨(ht t).1, (ht t).2.1⟩) hR hacc ?_).trans ?_
    · intro t
      obtain ⟨_, _, hobj, hlin, e₁, e₂⟩ := ht t
      exact ⟨hobj.trans hDS,
        SpecV3N.runEndpointBoundT_v3_endpointLE_mono e₁ (Nat.cast_nonneg _) hDS',
        SpecV3N.runEndpointBoundT_v3_endpointLE_mono e₂ (Nat.cast_nonneg _) hDS',
        hlin.trans hDS⟩
    · have hprice : price.val ≤ key z := (Nat.le_add_left _ _).trans hkey
      unfold step
      exact Nat.mul_le_mul (Nat.succ_le_succ hprice) (Nat.pow_le_pow_left
        (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hwidth le_rfl)
          le_rfl) le_rfl) le_rfl) J)
  have hit (j : ℕ) : (it j).time ≤ n + 1 + j * step z := by
    induction j with
    | zero => simp [it, repIterM, tabF]
    | succ j ih =>
      rw [Nat.succ_mul, ← Nat.add_assoc]
      exact Nat.add_le_add ih (hstep j)
  have hit' : (it steps).time ≤ z + 1 + X z ^ D * step z :=
    (hit steps).trans (Nat.add_le_add (Nat.succ_le_succ hn) (Nat.mul_le_mul_right _ hsteps))
  let rv := rootValLM (it steps).val.2
  have hrv : rv.time + sizeQ rv.val ≤ readCost z := by
    refine hF _ (S z) hnS ?_
    rw [hval]
    exact (Nat.le_add_left _ _).trans ((hstate steps).1.trans hDS)
  have hrvsz := (Nat.le_add_left _ _).trans hrv
  have hmul : (mulQ R rv.val).time ≤ (X z ^ A + readCost z + 1) ^ 2 :=
    Nat.pow_le_pow_left (Nat.succ_le_succ (Nat.add_le_add hRsz hrvsz)) 2
  have hbase := costfix_zhat K V P vs cover n P.S.card ε
  have hcore := costfix_run K V P vs cover n P.S.card s R γ ηL ηC steps
  have htime : (zhatRunM K V P vs cover n P.S.card ε).time ≤ runTime z := by
    refine hbase.1.trans_le (Nat.add_le_add hpar (hcore.1.trans_le ?_))
    have hst' : st.time ≤ table M z :=
      (Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans hst)
    exact Nat.add_le_add hst' (Nat.add_le_add
      ((Nat.le_add_right _ _).trans hkey) (Nat.add_le_add hit'
        (Nat.add_le_add ((Nat.le_add_right _ _).trans hrv) hmul)))
  have hsize : sizeQ (zhatRunM K V P vs cover n P.S.card ε).val ≤ X z ^ A + readCost z := by
    refine (congrArg sizeQ (hbase.2.trans hcore.2)).trans_le ?_
    exact (sizeQ_mul_le R rv.val).trans (Nat.add_le_add hRsz hrvsz)
  exact ⟨htime.trans ((Nat.le_add_right _ _).trans (hC z)),
    hsize.trans ((Nat.le_add_left _ _).trans (hC z))⟩

#print axioms zhatRunM_time_proof

end CritFPTAS.MSARun
