import CritFPTAS.GeomG37Final
import CritFPTAS.SCAnPoisson
import CritFPTAS.SCStopsFinal
import CritFPTAS.CA1V2I
import CritFPTAS.Comp2VSideCore
import CritFPTAS.SCLevelsN1518Close
import CritFPTAS.ConcreteD4N_n17_rows4
import CritFPTAS.ConcreteEU4Final
import CritFPTAS.ConcreteC4Final
import CritFPTAS.SCTiesFinal
import CritFPTAS.SCGeomDefs
import CritFPTAS.RD12LFinal

/-!
# CA-1 v2, D0. Loss-dependent layout and readout prices

All choices precede the readout parameters and the instance. Numerical witnesses
below are projections of proved uniform estimates. Neither the existence of a
producer nor the correctness of its instance fields is an input.
-/
noncomputable section
namespace CritFPTAS.CA1V2J
open AH CA2
namespace D0
open ConcreteCA1.L SC.Phi SCTransport
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
-- Keep the inferred types of the specialized root estimates, including
-- their full universal conclusions, available to later consumers.
set_option linter.defProp false
variable {d : ℕ}

/-! ## One path price for all row discounts

Adapted from ConcreteCA1S2RowsCost, outside the root. Use the N1b
exponential moments on a reciprocal grid up to the vertex count.
-/
section Grid
open Finset Walks SCPathCount
/-- Normalize a single exponential moment, SCTransportDefs.lean:71. -/
private theorem exp_scale (B c z : ℝ) (C : ℕ) (hb : 0 < B) :
    Real.exp (max 1 (c / (C + 1 : ℝ) * z)) ≤
      (3 + B) * 1 + (B ^ C)⁻¹ * Real.exp (c * z) := by
  let x := c / (C + 1 : ℝ) * z
  have h0 : 0 ≤ (B ^ C)⁻¹ * Real.exp (c * z) := by positivity
  rcases le_total x 1 with h|h
  · rw [max_eq_left h]
    linarith [Real.exp_one_lt_d9]
  rw [max_eq_right h]
  rcases le_total (Real.exp x) B with hB|hB
  · linarith
  have he : Real.exp x ^ (C + 1) = Real.exp (c * z) := by
    rw [← Real.exp_nat_mul]
    push_cast
    unfold x
    congr 1
    field_simp
  have hle : Real.exp x ≤ (B ^ C)⁻¹ * Real.exp (c * z) := by
    rw [← div_eq_inv_mul, le_div_iff₀ (by positivity), ← he, pow_succ, mul_comm]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hb.le hB _) (Real.exp_pos _).le
  linarith

/-- Simultaneous cost control on the first n+1 indices, transport.md:3. -/
private theorem cost_grid (hd : 1 ≤ d) (Z : ℕ → PathFam) (hZ : ∀ k, IsPathCost d (Z k)) :
    ∃ (Y : PathFam) (s : ℕ → ℝ), IsPathCost d Y ∧ (∀ k, 0 < s k) ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
        (l : List V) (k : ℕ), k ≤ Fintype.card V → s k * Z k V G l ≤ Y V G l := by
  unfold IsPathCost at hZ
  choose c C hc H using hZ
  let s (k : ℕ) := c k / (C k + 1 : ℝ)
  let Y : PathFam := fun V _ _ G _ l =>
    (range (Fintype.card V + 1)).sup' nonempty_range_add_one (fun k => max 1 (s k * Z k V G l))
  refine ⟨Y, s, ?_, fun k => div_pos (hc k) (by positivity), ?_⟩
  · apply isPathCost_of_vert hd (c := 1) (C := 3) one_pos
    intro V _ _ G _ hdeg
    let n := Fintype.card V
    let B : ℝ := 2 * n + 2
    have hb : 0 < B := by unfold B; positivity
    constructor
    · intro l
      exact le_sup'_of_le _ (mem_range.mpr (Nat.succ_pos n)) (le_max_left _ _)
    intro a t
    have hs : vertE G d a t (fun _ => (1 : ℝ)) ≤ 1 := by
      have h := survLen_le_one (G := G) hd hdeg a (t + 1)
      unfold survLen at h
      unfold vertE
      simpa using h
    let e (k : ℕ) (l : List V) := Real.exp (max 1 (s k * Z k V G l.reverse))
    have hpiece (k : ℕ) : vertE G d a t (e k) ≤ B + 4 := by
      have hu := (H k V G hdeg).2.1 a t
      calc
        _ ≤ vertE G d a t (fun l => (3 + B) * 1 +
              (B ^ C k)⁻¹ * Real.exp (c k * Z k V G l.reverse)) :=
          vertE_mono_live a t fun l _ => exp_scale B (c k) _ (C k) hb
        _ ≤ (3 + B) * 1 + (B ^ C k)⁻¹ * B ^ C k := by
          rw [vertE_add, vertE_smul, vertE_smul]
          exact add_le_add (mul_le_mul_of_nonneg_left hs (by positivity))
            (mul_le_mul_of_nonneg_left hu (by positivity))
        _ = B + 4 := by rw [inv_mul_cancel₀ (by positivity)]; ring
    calc
      _ ≤ vertE G d a t (fun l => ∑ k ∈ range (n + 1), e k l) := by
        apply vertE_mono_live
        intro l _
        rw [one_mul]
        obtain ⟨k,hk,he⟩ := exists_mem_eq_sup' (nonempty_range_add_one (n := n))
          (fun i => max 1 (s i * Z i V G l.reverse))
        change Real.exp ((range (n + 1)).sup' _ _) ≤ _
        rw [he]
        exact single_le_sum (f := fun i => e i l) (fun i _ => (Real.exp_pos _).le) hk
      _ = ∑ k ∈ range (n + 1), vertE G d a t (e k) := by
        unfold vertE
        simp_rw [mul_sum]
        rw [sum_comm]
      _ ≤ ∑ _k ∈ range (n + 1), (B + 4) := sum_le_sum fun k _ => hpiece k
      _ ≤ B ^ 3 := by
        rw [sum_const, card_range, nsmul_eq_mul]
        unfold B
        push_cast
        nlinarith [show (0 : ℝ) ≤ n by positivity, show (0 : ℝ) ≤ (n : ℝ)^3 by positivity]
  · intro V _ _ G _ l k hk
    exact le_sup'_of_le _ (mem_range.mpr (Nat.lt_succ_of_le hk)) (le_max_right _ _)

/-- Fixed before the graph and the rate, levels.md:7–20 and ConcreteDDefs.lean:371–377. -/
def UniformN1 (d : ℕ) : Prop :=
  ∃ (Z : PathFam) (C : ℝ → ℝ), IsPathCost d Z ∧ ∀ η : ℝ, 0 < η → 0 < C η ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (P : List V), P.Nodup → pairDisc G d η P ≤ C η * Z V G P

/-- Transport (N1b) to a common (N3) cost, levels.md:37. -/
theorem uniform_n1 (hd : 2 ≤ d) : UniformN1 d := by
  let r (k : ℕ) := (1 : ℝ) / (k + 1 : ℝ)
  have hr (k : ℕ) : 0 < r k := by unfold r; positivity
  obtain ⟨Z, s, hz, hs, H⟩ := cost_grid (d := d) (by omega)
    (fun k => pcN1b d (r k)) (fun k => n1b hd _ (hr k))
  let b (k : ℕ) := (range (k + 1)).sup' nonempty_range_add_one (fun i => Real.exp 1 / s i)
  have hb {i k : ℕ} (h : i ≤ k) : Real.exp 1 / s i ≤ b k :=
    le_sup' (fun i => Real.exp 1 / s i) (mem_range.mpr (Nat.lt_succ_of_le h))
  refine ⟨Z, fun η => b ⌈1 / η⌉₊, hz, ?_⟩
  intro η hη
  let k := ⌈1 / η⌉₊
  have hk : r k ≤ η := by
    have hu : 1 / η ≤ (k : ℝ) := Nat.le_ceil _
    rw [div_le_iff₀ hη] at hu
    unfold r
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  refine ⟨lt_of_lt_of_le (div_pos (Real.exp_pos _) (hs 0)) (hb (Nat.zero_le _)), ?_⟩
  intro V _ _ G _ P hP
  let i := min k (Fintype.card V)
  have hi : i ≤ k := min_le_left _ _
  have hh := H V G P i (min_le_right _ _)
  have hpc : 0 ≤ pcN1b d (r i) V G P := add_nonneg zero_le_one (pairDisc_nonneg _ _)
  have hZ : 0 ≤ Z V G P := le_trans (mul_nonneg (hs i).le hpc) hh
  calc
    _ ≤ Real.exp 1 * pairDisc G d (r i) P := by
      unfold pairDisc pairDiscOn
      rw [mul_sum]
      refine sum_le_sum fun a ha => ?_
      rw [mul_sum]
      refine sum_le_sum fun b' hb' => ?_
      rw [← mul_assoc, ← Real.exp_add]
      apply mul_le_mul_of_nonneg_right _ (Ttot_nonneg ..)
      apply Real.exp_le_exp.mpr
      rcases min_choice k (Fintype.card V) with h|h
      · change i = k at h
        rw [h]
        nlinarith [mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg (α := ℝ) (hDist a b'))]
      · change i = Fintype.card V at h
        have ha' := N1LBAux.labels_fst_lt ha
        have hb'' := N1LBAux.labels_fst_lt (mem_of_mem_erase hb')
        have hlen := hP.length_le_card
        have hh' : hDist a b' ≤ i := by unfold hDist; omega
        have hr' : r i * (hDist a b' : ℝ) ≤ 1 := by
          unfold r
          rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
          linarith [show (hDist a b' : ℝ) ≤ i by exact_mod_cast hh']
        linarith [mul_nonneg hη.le (Nat.cast_nonneg (α := ℝ) (hDist a b'))]
    _ ≤ Real.exp 1 * pcN1b d (r i) V G P :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (Real.exp_pos _).le
    _ = Real.exp 1 / s i * (s i * pcN1b d (r i) V G P) := by
      have hi' := (hs i).ne'
      field_simp
    _ ≤ Real.exp 1 / s i * Z V G P :=
      mul_le_mul_of_nonneg_left hh (div_pos (Real.exp_pos _) (hs _)).le
    _ ≤ b k * Z V G P := mul_le_mul_of_nonneg_right (hb hi) hZ

end Grid

open SCLevelsN1518

def rowPath (hd : 2 ≤ d) : PathFam := fun V _ _ G _ l =>
  SCB26.zN5Fam d V G l + (uniform_n1 hd).choose V G l

theorem rowPath_cost (hd : 2 ≤ d) : IsPathCost d (rowPath hd) :=
  isPathCost_add (zN5Fam_isPathCost hd) (uniform_n1 hd).choose_spec.choose_spec.1

def comparison (hd : 2 ≤ d) := SCTransport.v0_bundle hd (SCCutsPre.p4_charge hd).choose

def roles (d : ℕ) : ℕ := 4 * (d + 2)
def copies (d : ℕ) : ℕ := (d + 1) * (roles d + 1)

def coeff3 (hd : 2 ≤ d) (η : ℝ) : ℝ :=
  let b := (copies d : ℝ) * max (((d : ℝ) + 1) * (comparison hd).choose)
    (2 * (((d : ℝ) + 2) * (4 * d)))
  (1 + |b|) * max 1 ((uniform_n1 hd).choose_spec.choose η)

theorem coeff3_nonneg (hd : 2 ≤ d) (η : ℝ) : 0 ≤ coeff3 hd η := by
  unfold coeff3
  positivity

def initialCap : ℕ := 96 * CmT + 1

/-- N3 data of ConcreteCA1L_ROWS. The last two entries are replaced
by the joint N15/N18 estimate before either application of N17. -/
def rawRows (hd : 2 ≤ d) (cp : ℕ) : ConcreteD.RowCst :=
  let C := (SCCutsPre.p1 hd).choose
  let A := 2 * (C + 3)
  let B := (1 + d^2) * (A + 2) + C + 1
  { K := 4
    Cadm := A
    CB := 3
    co := 1
    nR := roles d
    mult := copies d
    Cm := CmT
    Cp := cp
    K₂ := 2 * B + 8
    C₂ := B
    Z₃ := rowPath hd
    C₃ := coeff3 hd
    C15 := 1
    κ := 1 }

def win (hd : 2 ≤ d) :=
  SCLevels.N.win hd 4 (SCCutsPre.p1 hd).choose 4 3 le_rfl (by decide)

def walkLen (hd : 2 ≤ d) : ℕ := C2tLV d 8 (1/4) (win hd).choose 2

def labBase (hd : 2 ≤ d) :=
  exists_labGeom_ok (K := 8) (C2t := walkLen hd) (ct := 1/4) (C1 := 2)
    (cstar := 1/20) le_rfl (by norm_num) (win hd).choose_spec.1 (by norm_num) (by norm_num)

def neighbourGap (hd : 2 ≤ d) : ℕ := ⌈Real.logb d (comparison hd).choose⌉₊ + 1

def slabBound (hd : 2 ≤ d) : ℕ :=
  max (labBase hd).choose.Cstar (2 * (neighbourGap hd * (2 + walkLen hd)) + 2)

def labMult (d : ℕ) := 3 * copies d + 1

def geometry (hd : 2 ≤ d) : LabGeom :=
  { (labBase hd).choose with
    nList := labMult d
    Mctr := (d + 1) * labMult d + 1
    Mslab := 7
    Cstar := slabBound hd
    Ccnt := (1 + |(comparison hd).choose|) * labMult d
    bcnt := 2 * (slabBound hd : ℝ) * Real.log d }

theorem geometry_ok (hd : 2 ≤ d) : (geometry hd).Ok (walkLen hd) := by
  obtain ⟨_,_,_,_,_,a,b,c,e,_,_,_,f,g,i,_,_,j,k,l,n,p⟩ := (labBase hd).choose_spec
  have hB : (labBase hd).choose.Cstar ≤ slabBound hd := le_max_left _ _
  have h : ((labBase hd).choose.Cstar : ℝ) ≤ slabBound hd := by exact_mod_cast hB
  have := log_pos_of_two_le hd
  exact ⟨a,b,c,e,Nat.succ_pos _,Nat.succ_pos _,by change 1 ≤ 7; decide,f,g,i.trans hB,
    by change 0 ≤ (1 + |(comparison hd).choose|) * (labMult d : ℝ); positivity,
    by change 0 ≤ 2 * (slabBound hd : ℝ) * Real.log d; positivity,j,k,
    l.trans (mul_le_mul_of_nonneg_left h g.le),
    n.trans (mul_le_mul_of_nonneg_left h (by positivity)),
    p.trans (mul_le_mul_of_nonneg_left h f.le)⟩

theorem geometry_tree (hd : 2 ≤ d) :
    TreeAt d (geometry hd).K (walkLen hd) (geometry hd).ct
      (geometry hd).C0 (geometry hd).C1 := by
  obtain ⟨a,b,c,e,_⟩ := (labBase hd).choose_spec
  simp only [geometry, a, b, c, e]
  exact treeAt_C2tLV hd _ _ _ _ (by norm_num)

/-- LV-MONO permits the upper cap to grow after this estimate. -/
def levels (hd : 2 ≤ d) :=
  slotBound_of_nodes hd (openNodes_proof hd) (rawRows hd initialCap) (geometry hd)
    (walkLen hd) (labMult d) (cmCpOK_of_nat hd (by change 13 ≤ 97; decide)
      (by change 24 * 97 + 1 ≤ initialCap; decide))
    (Nat.cast_nonneg _) (Nat.succ_pos _) (geometry_ok hd) (geometry_tree hd)

/-- (N13) at the same geometry. It counts the shifted lists of `D8.retained`, which use this
threshold and this first level (rev5; levels.md:203–207, :227, stops.md:42). -/
def records (hd : 2 ≤ d) :=
  lv_n13 hd (openNodes_proof hd) (geometry hd) (walkLen hd) (geometry_ok hd) (geometry_tree hd)

/- The shifted (N15) threshold, specialized from SCLevelsN1518N_n15_high_bridge.lean:34.
The constants are fixed before the level and record estimates are instantiated. -/
section ShiftedCap
open SCLevels ConcreteD
def shiftedMarkCap (_hd : 2 ≤ d) : ℝ :=
  let ct : ℝ := 1 / 4
  let m0 := min (c1N9 d ct 0) (c2N9 d ct ConcreteCA1.L.CmT 1 0)
  min (m0 / (2 * ((b2N13 d : ℝ) + 1)))
    (min (6 * (m0 - 2 * (b5N5 d / (initialCap : ℝ))))
      (6 * (c1N9 d ct 0 - b5N5 d / (ConcreteCA1.L.CmT : ℝ))))

theorem shiftedMarkCap_pos (hd : 2 ≤ d) : 0 < shiftedMarkCap hd := by
  have hCmCp : CmCpOK d (rawRows hd initialCap) :=
    cmCpOK_of_nat hd (by change 13 ≤ 97; decide) (by change 24 * 97 + 1 ≤ initialCap; decide)
  obtain ⟨_, _, hA2, hE⟩ := hCmCp
  have hct : ctRC (rawRows hd initialCap) = 1 / 4 := by
    unfold ctRC rawRows; norm_num
  rw [hct] at hA2 hE
  dsimp only [rawRows] at hA2 hE
  have hb5 : 0 ≤ b5N5 d / (initialCap : ℝ) := by unfold b5N5; positivity
  unfold shiftedMarkCap
  refine lt_min (div_pos (by linarith) (by positivity)) (lt_min (by linarith) (by linarith))

end ShiftedCap

def markLoss (hd : 2 ≤ d) : ℝ :=
  min (min (levels hd).choose (records hd).choose) (shiftedMarkCap hd)
theorem markLoss_pos (hd : 2 ≤ d) : 0 < markLoss hd :=
  lt_min (lt_min (levels hd).choose_spec.1 (records hd).choose_spec.1) (shiftedMarkCap_pos hd)

theorem markLoss_le_shiftedMarkCap (hd : 2 ≤ d) : markLoss hd ≤ shiftedMarkCap hd :=
  min_le_right _ _

def depthBound (hd : 2 ≤ d) :=
  (levels hd).choose_spec.2 (markLoss hd) (markLoss_pos hd)
    (le_trans (min_le_left _ _) (min_le_left _ _))

def recordDepth (hd : 2 ≤ d) :=
  (records hd).choose_spec.2 (markLoss hd) (markLoss_pos hd)
    (le_trans (min_le_left _ _) (min_le_right _ _))

/-- The (N13) record constant at `markLoss`. -/
def recordConst (hd : 2 ≤ d) : ℝ := (recordDepth hd).choose_spec.choose

theorem recordConst_nonneg (hd : 2 ≤ d) : 0 ≤ recordConst hd :=
  (recordDepth hd).choose_spec.choose_spec.2.1

def firstTest (hd : 2 ≤ d) : ℕ :=
  max (depthBound hd).choose
    (max ((SCCutsPre.p4 hd).choose_spec.choose + 20) (recordDepth hd).choose)

def joint (hd : 2 ≤ d) :=
  (depthBound hd).choose_spec.2 (firstTest hd) (le_max_left _ _)

def perLevel (hd : 2 ≤ d) : ℝ := (joint hd).choose
def levelRate (hd : 2 ≤ d) : ℝ := (joint hd).choose_spec.choose
theorem perLevel_pos (hd : 2 ≤ d) : 0 < perLevel hd :=
  (joint hd).choose_spec.choose_spec.1
theorem levelRate_pos (hd : 2 ≤ d) : 0 < levelRate hd :=
  (joint hd).choose_spec.choose_spec.2.1

/-! ## Stops, shortening and the projection block -/

def listRate (d : ℕ) : ℝ :=
  2 * Real.log d + (b2N13 d + 8 : ℝ) * Real.log (d + 2) + 1

/-! The shifted (N15) rate, chosen with the same (N14) witness used by the
shifted observation systems. This makes their high-level range cover every
level of (U2), including the first one. All inputs here depend only on d. -/
section ShiftedSlope
open SCLevels ConcreteD
def shiftedRate (hd : 2 ≤ d) : ℝ :=
  let a := lv_n14 hd (openNodes_proof hd) (geometry hd) (walkLen hd)
    (geometry_ok hd) (geometry_tree hd)
  let δ := min (markLoss hd) a.choose
  let M := ⌈3 * Real.log d / (2 * (CmT : ℝ) * δ)⌉₊ + 1
  let e := epsN9 d (1/4) CmT (1/(M : ℝ))
  let c := (a.choose_spec.2 δ (lt_min (markLoss_pos hd) a.choose_spec.1)
    (min_le_right _ _)).choose
  Probe3LEVELS.kappa0 (c1N9 d (1/4) e) (c2N9 d (1/4) CmT 1 e)
    (c2N9 d (1/4) CmT (1/(M : ℝ)) e) ((b2N13 d : ℝ) * markLoss hd)
    (b5N5 d) δ c CmT initialCap M

def shiftedSlope (hd : 2 ≤ d) : ℕ :=
  let rate := 2 * Real.log d + 2 * Real.log ((d : ℝ) + 1) + Real.log ((d : ℝ) + 2) + 1
  ⌈4 * rate / shiftedRate hd⌉₊ + 1

end ShiftedSlope

def stopSlope (hd : 2 ≤ d) : ℕ :=
  ⌈8 * listRate d / levelRate hd⌉₊ + ⌈3 * Real.log d / (CmT * markLoss hd)⌉₊ + 5 + shiftedSlope hd

theorem shiftedSlope_le (hd : 2 ≤ d) : shiftedSlope hd ≤ stopSlope hd :=
  Nat.le_add_left _ _

theorem stopSlope_ge (hd : 2 ≤ d) : 4 ≤ stopSlope hd := by unfold stopSlope; omega

def early (hd : 2 ≤ d) (ε : ℝ) : ℝ :=
  min (loss d ε) (min (Real.log d / (64 * CmT * (stopSlope hd : ℝ)))
    (min (levelRate hd / 64) ((1 - thetaW d * Real.sqrt d) / 64)))

theorem early_pos (hd : 2 ≤ d) {ε : ℝ} (h : 0 < ε) : 0 < early hd ε := by
  have hl := log_pos_of_two_le hd
  have hM : 0 < stopSlope hd := lt_of_lt_of_le (by decide : 0 < 4) (stopSlope_ge hd)
  have hc : 0 < CmT := by decide
  have hr := levelRate_pos hd
  have hw := sub_pos.mpr (SC.Words.w3_rate hd)
  exact lt_min (internal hd h).1 (lt_min (by positivity) (lt_min (by positivity) (by positivity)))

def slope (hd : 2 ≤ d) (ε : ℝ) : ℕ := ⌈1 / deltaT d (early hd ε)⌉₊

def gain (hd : 2 ≤ d) (ε : ℝ) : ℝ :=
  SCGeom.kappaGeo gammaT (SCGeom.c1G7 gammaT) (slope hd ε) * Real.log d

def beta (hd : 2 ≤ d) (ε : ℝ) : ℝ := min (early hd ε) (gain hd ε / 64)

theorem beta_pos (hd : 2 ≤ d) {ε : ℝ} (h : 0 < ε) : 0 < beta hd ε := by
  have hl := log_pos_of_two_le hd
  have hγ := gammaT_pos
  have he := early_pos hd h
  have hs : 0 < slope hd ε :=
    Nat.ceil_pos.mpr (one_div_pos.mpr (paramOK_T hd he).1)
  unfold beta gain SCGeom.kappaGeo SCGeom.c1G7
  positivity

def cap (hd : 2 ≤ d) (ε : ℝ) : ℕ :=
  initialCap + ⌈3 * Real.log d * stopSlope hd / beta hd ε⌉₊

theorem cap_ge (hd : 2 ≤ d) (ε : ℝ) : 97 ≤ cap hd ε :=
  le_trans (show 97 ≤ initialCap by decide) (Nat.le_add_right _ _)

/-- Late losses pay for the cost of a label and its shortening tail.
They do not set the slope in G9. -/
def small (hd : 2 ≤ d) (ε : ℝ) : ℝ := beta hd ε / (64 * ((cap hd ε : ℝ) + 1))

theorem small_pos (hd : 2 ≤ d) {ε : ℝ} (h : 0 < ε) : 0 < small hd ε :=
  div_pos (beta_pos hd h) (by positivity)

theorem small_le (hd : 2 ≤ d) {ε : ℝ} (h : 0 < ε) : small hd ε ≤ ε/64 := by
  have ha : beta hd ε ≤ early hd ε := min_le_left _ _
  have hb : early hd ε ≤ loss d ε := min_le_left _ _
  exact (div_le_self (beta_pos hd h).le (by linarith [Nat.cast_nonneg (α := ℝ) (cap hd ε)] :
    (1 : ℝ) ≤ 64 * ((cap hd ε : ℝ) + 1))).trans (ha.trans (hb.trans (internal hd h).2.1))

def len (d : ℕ) (x : ℝ) : ℕ := max 8 (LblkT d x)
def last (d : ℕ) (x : ℝ) : ℕ := Probe2Layout.Blast (len d x) (bblkT d x)
def disp (d : ℕ) (x : ℝ) : ℕ := last d x + 1
def buffer (d : ℕ) (x : ℝ) : ℕ := last d x + disp d x
def gap (d : ℕ) (x : ℝ) : ℕ := max 6 (4 * buffer d x + 5)
def span (d : ℕ) (x : ℝ) : ℕ := cSpanT d + gap d x

/-- Full windows, including interior starts, and the two exterior margins.
One margin is paid per requested start, for all R ≥ 1. -/
def sitePrice (d : ℕ) (x : ℝ) : ℕ :=
  (span d x + 2 * gap d x + 4) * (gap d x + 1) * (roles d + 1)

def tagPrice (d : ℕ) (x : ℝ) : ℝ :=
  3 * ((d : ℝ) + 2) * (d : ℝ) ^ disp d x * (roles d + 1 : ℝ)

theorem tagPrice_pos (hd : 2 ≤ d) (x : ℝ) : 0 < tagPrice d x := by
  have : 0 < d := by omega
  unfold tagPrice
  positivity

def auxPrice (d : ℕ) (x : ℝ) : ℕ := ⌈tagPrice d x⌉₊ + sitePrice d x + 4

def layout (hd : 2 ≤ d) (ε : ℝ) : PhiConst2 :=
  let x := small hd ε
  let a := x / (2 * tagPrice d x)
  { K2TrueAt d (early hd ε) with
    Lblk := len d x
    bblk := bblkT d x
    Blast := last d x
    Dc := disp d x
    Bbuf := buffer d x
    g := gap d x
    c1WL := span d x
    ε0 := a
    M20 := M20At a
    epsZ12 := x
    Caux := auxPrice d x }

end D0
end CritFPTAS.CA1V2J
end
