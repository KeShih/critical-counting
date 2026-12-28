import CritFPTAS.CA1V2_P16K3_MatPorts
import CritFPTAS.CA1V2_P16K3_MatUSum
import CritFPTAS.CA1V2_P16K3_MatrixLayers

/-!
# Three determinant bounds for an actual matrix template

The static and low and high correction terms are summed separately
from changes. Both estimates retain the maximal common prefix of
the two legs. A port condition is needed only on nonzero rows.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.MatJoint

open Finset AH SCB25 ReadoutAsm CA2 SC.Phi ConcreteC SC.Words P16
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 350000
set_option maxRecDepth 1600

variable {d : ℕ} (hd : 2 ≤ d) (ε : ℝ) (h : 0 < ε)
variable {x : Instc d} {w : Word d x.t} {L : Plan d}
    {alt : Option (ℕ × Bool)} {R T a : ℕ}
    {ι : Type} {Y : Finset (ι × D4.Inc d)} {J W : ι → ℕ}
    {N : ι → Option (TieName d)} {v : ι × D4.Inc d → ℝ}
variable (Ku Kz : ℝ) (hu : 0 ≤ Ku) (hz : 0 ≤ Kz)

local notation "β₀" => (Real.log d / 1048576)
local notation "s₀" => D0.small hd ε

def rowValue (r : RowD) : ℝ :=
  if r.term = .z4 then zValue hd ε Kz r else uValue hd ε Ku r

def rowConst : ℝ := uSumConst hd ε Ku + zSumConst hd ε Kz

include hu hz in
theorem rowValue_nn (r : RowD) : 0 ≤ rowValue hd ε Ku Kz r := by
  unfold rowValue
  split
  · exact zValue_nn hd ε Kz hz r
  · exact uValue_nn hd ε Ku hu r

include h hu hz in
theorem rowConst_nn : 0 ≤ rowConst hd ε Ku Kz :=
  add_nonneg (uSumConst_nn hd ε h Ku hu) (zSumConst_nn hd ε h Kz hz)

include h hu hz in
theorem row_sum {wd j : ℕ} {s : Fin d} {name : Option (TieName d)}
    (U : Finset (D4.Inc d))
    (hi : Set.InjOn (fun q : D4.Inc d => (q.1.term,q.1.rho)) (U : Set (D4.Inc d)))
    (hs : ∀ q ∈ U, Layer x w L wd j name s alt q.1.term q.1.rho R T a q)
    (ha : ∀ q ∈ U, common q.1 = a) :
    ∑ q ∈ U, rowValue hd ε Ku Kz q.1 ≤
      tariff β₀ s₀ (rowConst hd ε Ku Kz) R T alt * ((d : ℝ)⁻¹) ^ (R+T-a) := by
  let Z (q : D4.Inc d) := q.1.term = .z4
  have hl (q) (hq : q ∈ U) : length q.1 = R+T-a := by
    simp only [length,(hs q hq).main,(hs q hq).test,ha q hq,Nat.add_sub_cancel]
  have hZ : ∑ q ∈ U.filter Z, rowValue hd ε Ku Kz q.1 ≤
      tariff β₀ s₀ (zSumConst hd ε Kz) R T alt * ((d : ℝ)⁻¹) ^ (R+T-a) := by
    have hi' := hi.mono (show ((U.filter Z : Finset _) : Set (D4.Inc d)) ⊆ U from
      fun _ hq => (mem_filter.mp hq).1)
    have hm := zValue_sum hd ε h Kz hz (U.filter Z) R T a alt hi' (by
      intro q hq
      obtain ⟨hq',hz'⟩ := mem_filter.mp hq
      exact ⟨hz',hl q hq',(hs q hq').valt⟩)
    refine le_trans ?_ hm
    refine sum_le_sum fun q hq => le_of_eq ?_
    rw [rowValue,if_pos (show q.1.term = .z4 from (mem_filter.mp hq).2)]
  have hU : ∑ q ∈ U.filter (fun q => ¬ Z q), rowValue hd ε Ku Kz q.1 ≤
      tariff β₀ s₀ (uSumConst hd ε Ku) R T alt * ((d : ℝ)⁻¹) ^ (R+T-a) := by
    have hi' := hi.mono (show ((U.filter (fun q => ¬ Z q) : Finset _) : Set (D4.Inc d)) ⊆ U from
      fun _ hq => (mem_filter.mp hq).1)
    have hm := uValue_sum hd ε h Ku hu (U.filter (fun q => ¬ Z q)) R T a alt hi' (by
      intro q hq
      obtain ⟨hq',hz'⟩ := mem_filter.mp hq
      have hp := hs q hq'
      obtain ⟨hr,ht⟩ := atSlot_U hp.slot hp.mat hz'
      exact ⟨hr,ht,hl q hq',hp.valt⟩)
    refine le_trans ?_ hm
    refine sum_le_sum fun q hq => le_of_eq ?_
    rw [rowValue,if_neg (show q.1.term ≠ .z4 from (mem_filter.mp hq).2)]
  rw [← sum_filter_add_sum_filter_not U Z]
  refine (add_le_add hZ hU).trans ?_
  unfold tariff rowConst
  exact le_of_eq (by ring)

include h hu hz in
theorem local_sum (hs : Offered x w L W J N alt R T a Y)
    (hout : ∀ z ∈ Y, z.2.2.out = .mat)
    (ha : ∀ z ∈ Y, common z.2.1 = a)
    (hv : ∀ z ∈ Y, v z ≤ rowValue hd ε Ku Kz z.2.1) :
    LocalSum d β₀ s₀ (rowConst hd ε Ku Kz) R T a alt Y v := by
  refine local_of_row hd ε hs hout ?_
  intro i s A B io U q₀ _ hi hU
  have hm := row_sum hd ε h Ku Kz hu hz U hi
    (fun q hq => (hU q hq).2.1) (fun q hq => ha (i,restore q) (hU q hq).1)
  exact le_trans (sum_le_sum fun q hq => hv (i,restore q) (hU q hq).1) hm

/-- No term or level labels are fixed in a template. -/
def Template (x : Instc d) (w : Word d x.t) (L : Plan d) (W J : ι → ℕ)
    (N : ι → Option (TieName d)) (Y : Finset (ι × D4.Inc d)) : Prop :=
  ∀ z ∈ Y, z.2.1.ch = .mat ∧ z.2.2.out = .mat ∧
    ∃ s, origin z.2 ∈ D4.atSlot L x w (W z.1) (J z.1) (N z.1) s

def mainEdges (z : ι × D4.Inc d) := (D4.mainLeg z.2.1).length - 1
def testEdges (z : ι × D4.Inc d) := (D4.testLeg z.2.1).length - 1
def sharedEdges (z : ι × D4.Inc d) := common z.2.1
def shiftLabel (z : ι × D4.Inc d) := z.2.1.alt

def matrixBound (d : ℕ) := sheetPrice d + portPrice d

theorem matrixBound_nn (d : ℕ) : 0 ≤ matrixBound d :=
  add_nonneg (sheetPrice_nonneg d) (portPrice_nonneg d)

open MatrixPrice (layer)

private lemma sub_layer (hs : Template x w L W J N Y) (r t a : ℕ) (l : Option (ℕ × Bool)) :
    Offered x w L W J N l r t a (layer Y mainEdges testEdges sharedEdges shiftLabel r t a l) := by
  exact offered_mk (fun z hz => (hs z (mem_filter.mp hz).1).2.2)
    (fun z hz => (hs z (mem_filter.mp hz).1).1) (fun _ hz => (mem_filter.mp hz).2)

include hd in
theorem growth_pos : 0 < β₀ :=
  div_pos (Real.log_pos (show (1:ℝ) < d by exact_mod_cast (by omega : 1 < d))) (by norm_num)

include h hu hz in
private theorem scheduled [Fintype ι] (hw : x.P.live w) (hj : ∀ i, J i ≤ x.t)
    (hJ : ∀ j, (univ.filter fun i => J i = j).card ≤ 4)
    (hs : Template x w L W J N Y) (b : Bool) (e : D8.Dart x)
    (hg : ∀ z ∈ Y, v z ≠ 0 → Port x w (J z.1) b (if b then mainEdges z else testEdges z) e z.2)
    (hv : ∀ z ∈ Y, v z ≤ rowValue hd ε Ku Kz z.2.1)
    (r t a : ℕ) (l : Option (ℕ × Bool)) :
    ∑ z ∈ layer Y mainEdges testEdges sharedEdges shiftLabel r t a l, v z ≤
      (rowConst hd ε Ku Kz * matrixBound d) * Real.exp
        (24 * β₀ * ((r:ℝ)+t) - s₀ * MatrixPrice.costIndex l - 128 * β₀ * (if b then r else t : ℕ)) := by
  let Z := layer Y mainEdges testEdges sharedEdges shiftLabel r t a l
  let U := Z.filter fun z => v z ≠ 0
  have heq : ∑ z ∈ Z, v z = ∑ z ∈ U, v z := by
    refine (sum_subset (filter_subset _ _) ?_).symm
    intro z hz hn
    exact Classical.byContradiction fun hne => hn (mem_filter.mpr ⟨hz,hne⟩)
  have hsub : U ⊆ Y := fun _ hq => (mem_filter.mp (mem_filter.mp hq).1).1
  have ht : Offered x w L W J N l r t a U :=
    fun z hq => sub_layer hs r t a l z (mem_filter.mp hq).1
  have hl := local_sum hd ε h Ku Kz hu hz ht (fun z hq => (hs z (hsub hq)).2.1)
    (fun _ hq => (mem_filter.mp (mem_filter.mp hq).1).2.2.2.1) (fun z hq => hv z (hsub hq))
  have hp (z) (hq : z ∈ U) : Port x w (J z.1) b (if b then r else t) e z.2 := by
    obtain ⟨hs',hn⟩ := mem_filter.mp hq
    obtain ⟨hY,hr,ht,_⟩ := mem_filter.mp hs'
    have he := hg z hY hn
    rwa [hr,ht] at he
  have hr := rowConst_nn hd ε h Ku Kz hu hz
  refine heq.le.trans ((port_layer hd ε hw hj hJ ht b e _ hp hr hl).trans ?_)
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sheetPrice_nonneg _)) hr) (Real.exp_pos _).le

include h in
theorem small_growth : s₀ ≤ β₀ := by
  have hl := (Real.log_pos (show (1:ℝ) < d by exact_mod_cast (by omega : 1 < d))).le
  have hm : (4:ℝ) ≤ D0.stopSlope hd := by exact_mod_cast D0.stopSlope_ge hd
  have hh : D0.beta hd ε ≤ Real.log d / (64 * ConcreteCA1.L.CmT * (D0.stopSlope hd : ℝ)) :=
    calc
      _ ≤ D0.early hd ε := min_le_left _ _
      _ ≤ _ := by
        unfold D0.early
        exact (min_le_right _ _).trans (min_le_left _ _)
  have hd' : (24832:ℝ) ≤ 64 * ConcreteCA1.L.CmT * (D0.stopSlope hd : ℝ) := by
    unfold ConcreteCA1.L.CmT
    push_cast
    linarith only [hm]
  have hb := hh.trans (div_le_div_of_nonneg_left hl (by norm_num) hd')
  have hc : (64:ℝ) ≤ 64 * ((D0.cap hd ε : ℝ) + 1) := by
    linarith only [Nat.cast_nonneg (α:=ℝ) (D0.cap hd ε)]
  refine (div_le_div_of_nonneg_left (D0.beta_pos hd h).le (by norm_num) hc).trans ?_
  linarith only [hb,hl]

def aggregate : ℝ :=
  (rowConst hd ε Ku Kz * matrixBound d) * (3 * MatrixPrice.volume s₀ ^ 4)

include h hu hz in
theorem aggregate_nn : 0 ≤ aggregate hd ε Ku Kz := by
  have hr := rowConst_nn hd ε h Ku Kz hu hz
  have hb := matrixBound_nn d
  have hs := MatrixPrice.volume_pos _ (D0.small_pos hd h)
  unfold aggregate
  positivity

include h hu hz in
theorem slot_total (hw : (x.P.bareRun w).isSome) (hj : ∀ i, J i ≤ x.t)
    (hs : Template x w L W J N Y) (i : ι) (hi : ∀ z ∈ Y, z.1 = i)
    (hv : ∀ z ∈ Y, v z ≤ rowValue hd ε Ku Kz z.2.1) :
    ∑ z ∈ Y, v z / MatrixPrice.tilt β₀ (mainEdges z) (testEdges z) ≤ aggregate hd ε Ku Kz := by
  have hr := rowConst_nn hd ε h Ku Kz hu hz
  refine MatrixPrice.slot_sum Y β₀ mainEdges testEdges sharedEdges shiftLabel
    (growth_pos hd) (D0.small_pos hd h) (small_growth hd ε h)
    v (mul_nonneg hr (matrixBound_nn d))
    (fun z _ => le_min_iff.mp (show sharedEdges z ≤ min (mainEdges z) (testEdges z) from
      Nat.findGreatest_le _)) ?_
  intro r t a l
  have ht := sub_layer hs r t a l
  have hl := local_sum hd ε h Ku Kz hu hz ht (fun z hq => (hs z (mem_filter.mp hq).1).2.1)
    (fun _ hq => (mem_filter.mp hq).2.2.2.1) (fun z hq => hv z (mem_filter.mp hq).1)
  refine (sheet_layer hd ε hw hj ht i (fun z hq => hi z (mem_filter.mp hq).1) hr hl).trans ?_
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (portPrice_nonneg _)) hr) (Real.exp_pos _).le

include h hu hz in
theorem output_total [Fintype ι] (hw : x.P.live w) (hj : ∀ i, J i ≤ x.t)
    (hJ : ∀ j, (univ.filter fun i => J i = j).card ≤ 4)
    (hs : Template x w L W J N Y) (e : D8.Dart x)
    (hg : ∀ z ∈ Y, v z ≠ 0 → Port x w (J z.1) true (mainEdges z) e z.2)
    (hv : ∀ z ∈ Y, v z ≤ rowValue hd ε Ku Kz z.2.1) :
    ∑ z ∈ Y, v z * MatrixPrice.balance β₀ (mainEdges z) (testEdges z) ≤ aggregate hd ε Ku Kz := by
  have hr := rowConst_nn hd ε h Ku Kz hu hz
  exact MatrixPrice.out_sum Y β₀ mainEdges testEdges sharedEdges shiftLabel
    (growth_pos hd) (D0.small_pos hd h) (small_growth hd ε h)
    v (mul_nonneg hr (matrixBound_nn d))
    (fun z _ => le_min_iff.mp (show sharedEdges z ≤ min (mainEdges z) (testEdges z) from
      Nat.findGreatest_le _))
    (scheduled hd ε h Ku Kz hu hz hw hj hJ hs true e hg hv)

include h hu hz in
theorem input_total [Fintype ι] (hw : x.P.live w) (hj : ∀ i, J i ≤ x.t)
    (hJ : ∀ j, (univ.filter fun i => J i = j).card ≤ 4)
    (hs : Template x w L W J N Y) (e : D8.Dart x)
    (hg : ∀ z ∈ Y, v z ≠ 0 → Port x w (J z.1) false (testEdges z) e z.2)
    (hv : ∀ z ∈ Y, v z ≤ rowValue hd ε Ku Kz z.2.1) :
    ∑ z ∈ Y, v z * (MatrixPrice.balance β₀ (mainEdges z) (testEdges z))⁻¹ ≤ aggregate hd ε Ku Kz := by
  have hr := rowConst_nn hd ε h Ku Kz hu hz
  exact MatrixPrice.in_sum Y β₀ mainEdges testEdges sharedEdges shiftLabel
    (growth_pos hd) (D0.small_pos hd h) (small_growth hd ε h)
    v (mul_nonneg hr (matrixBound_nn d))
    (fun z _ => le_min_iff.mp (show sharedEdges z ≤ min (mainEdges z) (testEdges z) from
      Nat.findGreatest_le _))
    (scheduled hd ε h Ku Kz hu hz hw hj hJ hs false e hg hv)

end CritFPTAS.CA1V2J.P16.P16K3.MatJoint
end
