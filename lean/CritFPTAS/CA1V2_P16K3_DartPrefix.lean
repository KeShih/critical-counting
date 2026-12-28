import CritFPTAS.CA1V2_P16K3_MatValues

/-! Summation at a fixed prefix of either matrix leg. The test leg
can visit its last vertex early, so no length bound on the missing
suffix is used here. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.MatJoint
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi ConcreteC SC.Words P16
open P16K2Skeptic.DartCX
open MatrixPrice (layer)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 2400

variable {d : ℕ} (hd : 2 ≤ d) (ε : ℝ) (h : 0 < ε)
  {x : Instc d} {w : Word d x.t} {L : Plan d} {wd j : ℕ} {nm : Option (TieName d)}
  (Ku Kz : ℝ) (hu : 0 ≤ Ku) (hz : 0 ≤ Kz)
  (out : Bool) (Q : List x.V) {p : ℕ} (hQ : Q.length = p+1)

local notation "β₀" => (Real.log d / 1048576)
local notation "s₀" => (D0.small hd ε)
local notation "V₀" => (rowValue hd ε Ku Kz)
local notation "K₀" => (rowConst hd ε Ku Kz * matrixBound d)
local notation "J₀" => (fun _ : Unit => j)
local notation "W₀" => (fun _ : Unit => wd)
local notation "N₀" => (fun _ : Unit => nm)

include h hu hz hQ in
private theorem prefix_layer (hw : (x.P.bareRun w).isSome) (hj : j ≤ x.t)
    {Y : Finset (Unit × D4.Inc d)}
    (hs : Template x w L W₀ J₀ N₀ Y) (hp : ∀ z ∈ Y, Q <+: arm x out z.2)
    (r t a : ℕ) (l : Option (ℕ × Bool)) :
    ∑ z ∈ layer Y mainEdges testEdges sharedEdges shiftLabel r t a l, V₀ z.2.1 ≤
      (K₀ * nominal d p) * Real.exp
        (24 * β₀ * ((r:ℝ)+t) - s₀ * MatrixPrice.costIndex l - 0) := by
  let U := layer Y mainEdges testEdges sharedEdges shiftLabel r t a l
  have ht : Offered x w L W₀ J₀ N₀ l r t a U :=
    offered_mk (fun z hq => (hs z (mem_filter.mp hq).1).2.2)
      (fun z hq => (hs z (mem_filter.mp hq).1).1) (fun _ hq => (mem_filter.mp hq).2)
  have hl := local_sum hd ε h Ku Kz hu hz (v := fun z => V₀ z.2.1) ht
    (fun z hq => (hs z (mem_filter.mp hq).1).2.1)
    (fun _ hq => (mem_filter.mp hq).2.2.2.1) (fun _ _ => le_rfl)
  let _ : DecidableEq Unit := fun a b => Classical.propDecidable (a = b)
  have hb (z) (hz : z ∈ U.image collapse) : Q <+: arm x out z.2 := by
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hz
    exact hp u (mem_filter.mp hu).1
  have hm := sheet_prefix hd hw (fun _ => hj) (offered_image ht)
    () (fun _ _ => Subsingleton.elim _ _) out Q hQ hb
  have hr := rowConst_nn hd ε h Ku Kz hu hz
  have hn := nominal_nn d p
  have he : sheetPrice d ≤ matrixBound d := le_add_of_nonneg_right (portPrice_nonneg d)
  refine (collapse_sum hd ε hl).trans ?_
  have htar : 0 ≤ tariff β₀ s₀ (rowConst hd ε Ku Kz) r t l :=
    mul_nonneg hr (Real.exp_pos _).le
  refine (mul_le_mul_of_nonneg_left
    (hm.trans (mul_le_mul_of_nonneg_right he hn)) htar).trans_eq ?_
  unfold tariff MatrixPrice.costIndex
  rw [sub_zero]
  ring

include h hu hz hQ in
private theorem prefix_total (hw : (x.P.bareRun w).isSome) (hj : j ≤ x.t)
    {Y : Finset (Unit × D4.Inc d)}
    (hs : Template x w L W₀ J₀ N₀ Y) (hp : ∀ z ∈ Y, Q <+: arm x out z.2) :
    ∑ z ∈ Y, V₀ z.2.1 * Real.exp (-(26 * β₀) * ((mainEdges z:ℝ) + testEdges z)) ≤
      aggregate hd ε Ku Kz * nominal d p := by
  have hr := rowConst_nn hd ε h Ku Kz hu hz
  refine le_trans (b := (K₀ * nominal d p) * (3 * MatrixPrice.volume s₀ ^ 4)) ?_
    (by unfold aggregate; exact (mul_right_comm _ _ _).le)
  refine MatrixPrice.tilt_sum Y β₀ mainEdges testEdges sharedEdges shiftLabel
    (growth_pos hd) (D0.small_pos hd h) (small_growth hd ε h)
    (fun z => V₀ z.2.1) (mul_nonneg (mul_nonneg hr (matrixBound_nn _)) (nominal_nn ..))
    (fun z _ => le_min_iff.mp (show sharedEdges z ≤ min (mainEdges z) (testEdges z) from
      Nat.findGreatest_le _))
    (fun r t => Real.exp (-(26 * β₀) * ((r:ℝ) + t))) (fun _ _ => 0)
    (fun _ _ => (Real.exp_pos _).le) ?_
    (prefix_layer hd ε h Ku Kz hu hz out Q hQ hw hj hs hp)
  intro r t
  rw [← Real.exp_add]
  exact le_of_eq (congrArg Real.exp (by ring))

def legCost (q : D4.Inc d) :=
  ((D4.mainLeg q.1).length - 1) + ((D4.testLeg q.1).length - 1)

include h hu hz hQ in
theorem prefix_price (hw : (x.P.bareRun w).isSome) (hj : j ≤ x.t)
    (S : Finset (D4.Inc d))
    (hs : ∀ q ∈ S, q.1.ch = .mat ∧ q.2.out = .mat ∧
      ∃ s, origin q ∈ D4.atSlot L x w wd j nm s)
    (hp : ∀ q ∈ S, Q <+: arm x out q) :
    ∑ q ∈ S, V₀ q.1 * Real.exp (-(26 * β₀) * (legCost q : ℝ)) ≤
      aggregate hd ε Ku Kz * nominal d p := by
  let f (q : D4.Inc d) := ((), q)
  have ht : Template x w L W₀ J₀ N₀ (S.image f) := by
    intro z hz
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hz
    exact hs q hq
  have hb (z) (hz : z ∈ S.image f) : Q <+: arm x out z.2 := by
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hz
    exact hp q hq
  have hi : Function.Injective f := fun _ _ he => congrArg Prod.snd he
  have hsum := prefix_total hd ε h Ku Kz hu hz out Q hQ hw hj ht hb
  rw [sum_image hi.injOn] at hsum
  simpa only [legCost,Nat.cast_add,mainEdges,testEdges,f] using hsum

/- The cost is measured on the actual legs, before tracing out the
possible last return on the test arm. -/
abbrev matLength (q : D4.Inc d) := legCost q

def matArm (out : Bool) (q : D4.Inc d) :=
  if out then D4.mainLeg q.1 else D4.testLeg q.1

def matPrefix (x : Instc d) (out : Bool) (b : Key x) (q : D4.Inc d) :=
  q.1.pos = b.1 ∧ b.2 <+: (matArm out q).map (vDec x.P)

def matWide (x : Instc d) (out : Bool) (b : Key x) (q : D4.Inc d) :=
  matPrefix x out b q ∧ (matArm out q).length ≤ b.2.length + 1

include h hu in
/-- Rows prior to target assignment. Restoring the output flag is injective
on each unassigned menu, so no multiplicity for receiver choices appears. -/
theorem raw_prefix_price (hw : x.P.live w) (r : ℕ) (b : Key x) (hb : b ∈ keys x w r)
    (U : Finset (D4.Inc d))
    (hs : ∀ q ∈ U, q.1.ch = .mat ∧ ∃ s, q ∈ D4.atSlot L x w q.1.pos q.1.pos none s)
    (B : ℝ) (hB : 0 ≤ B) (v : D4.Inc d → ℝ)
    (hv : ∀ q ∈ U, v q ≤ B * rowValue hd ε Ku 0 q.1) :
    ∑ q ∈ U.filter (matPrefix x out b),
      v q * Real.exp (-(26 * β₀) * (legCost q : ℝ)) ≤
      B * aggregate hd ε Ku 0 * nominal d r := by
  let S := U.filter (matPrefix x out b)
  have he (q) (hq : q ∈ S) : origin (restore q) = q := by
    obtain ⟨s,hq'⟩ := (hs q (mem_filter.mp hq).1).2
    obtain ⟨y,_,hy⟩ := List.mem_map.mp hq'
    rw [← hy]
    rfl
  have hi : Set.InjOn restore (S : Set (D4.Inc d)) := by
    intro q hq y hy h
    exact (he q hq).symm.trans ((congrArg origin h).trans (he y hy))
  have ht (z) (hz : z ∈ S.image restore) :
      z.1.ch = .mat ∧ z.2.out = .mat ∧ ∃ s, origin z ∈ D4.atSlot L x w b.1 b.1 none s := by
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hz
    obtain ⟨hc,s,hq'⟩ := hs q (mem_filter.mp hq).1
    refine ⟨hc,rfl,s,?_⟩
    rw [he q hq,← (mem_filter.mp hq).2.1]
    exact hq'
  have hp (z) (hz : z ∈ S.image restore) : b.2 <+: arm x out z := by
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hz
    exact (mem_filter.mp hq).2.2
  obtain ⟨hj,_,hb'⟩ := key_spec hb
  have hsum := prefix_price hd ε h Ku 0 hu le_rfl out b.2 hb'
    (x.P.sdl_bareLive_of_live w hw) hj (S.image restore) ht hp
  rw [sum_image hi] at hsum
  rw [mul_assoc B]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hsum hB)
  rw [mul_sum]
  refine sum_le_sum fun q hq => ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hv q (mem_filter.mp hq).1) (Real.exp_pos _).le

def skew (d : ℕ) (v : D4.Inc d → ℝ) (out : Bool) (q : D4.Inc d) :=
  v q * Real.exp (-(26 * (Real.log d / 1048576)) * (matLength q : ℝ)) *
    Real.exp (308 * (Real.log d / 1048576) * (((matArm out q).length - 1 : ℕ) : ℝ))

def loadPrice (d : ℕ) (P : ℝ) (r : ℕ) :=
  P * Real.exp (308 * (Real.log d / 1048576) * ((r : ℝ) + 1))

def capacity (d : ℕ) (P : ℝ) :=
  loadPrice d P 0 * inPrice d 0 * (1 - decay d)⁻¹

theorem skew_nn (d : ℕ) (v : D4.Inc d → ℝ) (out : Bool) (q : D4.Inc d) (hv : 0 ≤ v q) :
    0 ≤ skew d v out q :=
  mul_nonneg (mul_nonneg hv (Real.exp_pos _).le) (Real.exp_pos _).le

theorem loadPrice_nn (d : ℕ) {P : ℝ} (hP : 0 ≤ P) (r : ℕ) : 0 ≤ loadPrice d P r :=
  mul_nonneg hP (Real.exp_pos _).le

theorem skew_product (d : ℕ) (v : D4.Inc d → ℝ) (q : D4.Inc d) :
    v q ^ 2 * Real.exp (2 * (128 * (Real.log d / 1048576)) * (matLength q : ℝ)) =
      skew d v true q * skew d v false q := by
  let t := 26 * (Real.log d / 1048576)
  let g := 308 * (Real.log d / 1048576)
  let a := ((D4.mainLeg q.1).length - 1 : ℕ)
  let b := ((D4.testLeg q.1).length - 1 : ℕ)
  have he : 2 * (128 * (Real.log d / 1048576)) * (matLength q : ℝ) =
      (-t * (matLength q : ℝ) + g * a) + (-t * (matLength q : ℝ) + g * b) := by
    unfold matLength legCost
    rw [Nat.cast_add]
    unfold t g a b
    ring
  rw [he, Real.exp_add, Real.exp_add, Real.exp_add]
  change _ = (v q * Real.exp (-t * (matLength q : ℝ)) * Real.exp (g * a)) *
    (v q * Real.exp (-t * (matLength q : ℝ)) * Real.exp (g * b))
  ring

include h hu in
theorem raw_fixed (hw : x.P.live w) (n r : ℕ) (b : Key x) (hb : b ∈ keys x w r)
    (U : Finset (D4.Inc d))
    (hs : ∀ q ∈ U, q.1.ch = .mat ∧ ∃ s, q ∈ D4.atSlot L x w q.1.pos q.1.pos none s)
    (B : ℝ) (hB : 0 ≤ B) (v : D4.Inc d → ℝ)
    (hv : ∀ q ∈ U, v q ≤ B * rowValue hd ε Ku 0 q.1) :
    (∑ q ∈ (U.filter fun q => matLength q = n).filter (matPrefix x out b), v q) ≤
      B * aggregate hd ε Ku 0 * Real.exp (26 * β₀ * n) * nominal d r := by
  let S := U.filter fun q => matLength q = n
  have ht := raw_prefix_price hd ε h Ku hu out hw r b hb S
    (fun q hq => hs q (mem_filter.mp hq).1) B hB v (fun q hq => hv q (mem_filter.mp hq).1)
  rw [mul_right_comm _ (Real.exp _)]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right ht (Real.exp_pos _).le)
  rw [sum_mul]
  refine sum_congr rfl fun q hq => ?_
  have he : legCost q = n := (mem_filter.mp (mem_filter.mp hq).1).2
  rw [he, mul_assoc, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, mul_one]

include h hu in
theorem raw_wide (hw : x.P.live w) (r : ℕ) (b : Key x) (hb : b ∈ keys x w r)
    (U : Finset (D4.Inc d))
    (hs : ∀ q ∈ U, q.1.ch = .mat ∧ ∃ s, q ∈ D4.atSlot L x w q.1.pos q.1.pos none s)
    (B : ℝ) (hB : 0 ≤ B) (v : D4.Inc d → ℝ)
    (hv : ∀ q ∈ U, v q ≤ B * rowValue hd ε Ku 0 q.1) (hv₀ : ∀ q ∈ U, 0 ≤ v q) :
    (∑ q ∈ U.filter (matWide x out b), skew d v out q) ≤
      loadPrice d (B * aggregate hd ε Ku 0) r * nominal d r := by
  have ht := raw_prefix_price hd ε h Ku hu out hw r b hb U hs B hB v hv
  unfold loadPrice
  rw [mul_right_comm _ (Real.exp _)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right ht (Real.exp_pos _).le)
  rw [sum_mul]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (show U.filter (matWide x out b) ⊆ U.filter (matPrefix x out b) from
      fun _ hq => mem_filter.mpr ⟨(mem_filter.mp hq).1, (mem_filter.mp hq).2.1⟩)
    (fun q hq _ => mul_nonneg (mul_nonneg (hv₀ q (mem_filter.mp hq).1)
      (Real.exp_pos _).le) (Real.exp_pos _).le))
  refine sum_le_sum fun q hq => ?_
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
    (mul_nonneg (hv₀ q (mem_filter.mp hq).1) (Real.exp_pos _).le)
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (by norm_num) (growth_pos hd).le)
  have hn := (mem_filter.mp hq).2.2
  rw [(key_spec hb).2.2] at hn
  exact_mod_cast (show (matArm out q).length - 1 ≤ r + 1 by omega)

include hd in
theorem capacity_nn {P : ℝ} (hP : 0 ≤ P) : 0 ≤ capacity d P :=
  mul_nonneg (mul_nonneg (loadPrice_nn d hP _) (inPrice_nn _ _))
    (inv_nonneg.mpr (sub_nonneg.mpr (decay_lt hd).le))

include hd in
theorem loadPrice_sum {P : ℝ} (hP : 0 ≤ P) (N : ℕ) :
    (∑ r ∈ range N, loadPrice d P r * inPrice d r) ≤ capacity d P := by
  have hL := mul_nonneg (loadPrice_nn d hP 0) (inPrice_nn d 0)
  have ht : (∑ r ∈ range N, decay d ^ r) ≤ (1 - decay d)⁻¹ :=
    ((summable_geometric_of_lt_one (decay_pos d).le (decay_lt hd)).sum_le_tsum
      (range N) fun r _ => pow_nonneg (decay_pos d).le r).trans
      (tsum_geometric_of_lt_one (decay_pos d).le (decay_lt hd)).le
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ht hL)
  rw [mul_sum]
  refine sum_le_sum fun r _ => ?_
  let a := 308 * (Real.log d / 1048576)
  let g := SCGeom.gammaG1 ConcreteCA1.L.CmT
  have he : Real.exp (a * r) * Real.exp (-(g * r * Real.log d)) ≤ decay d ^ r := by
    unfold decay
    rw [← Real.exp_add, ← Real.exp_nat_mul, Real.exp_le_exp]
    have hn := mul_nonneg (growth_pos hd).le (Nat.cast_nonneg (α := ℝ) r)
    unfold a g SCGeom.gammaG1 ConcreteCA1.L.CmT
    push_cast
    linarith only [hn]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left he hL)
  unfold loadPrice inPrice SCGeom.dneg
  simp only [Nat.cast_zero,zero_add,mul_zero,zero_mul,neg_zero,Real.exp_zero,mul_one]
  rw [mul_add _ (r:ℝ) 1, mul_one, Real.exp_add]
  unfold a g
  ring

end CritFPTAS.CA1V2J.P16.P16K3.MatJoint
end
