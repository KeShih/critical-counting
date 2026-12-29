import CritFPTAS.CA1V2I
import CritFPTAS.CA1V2_P7_Trials

/-!
# P7. Matrix output multiplicities

One collision variable is attached to each matrix output, independently
of the status, depth, or sign of the term. Normalize the output using
the atom at zero, which is 2. The moment then kills repetitions between
cycles as well as within a cycle.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P7.Matrix
open Finset MeasureTheory AH ReadoutAsm CA2 SC.Phi D7 D8
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
variable {d : ℕ} (L : Plan d) (p : Par) (x : Instc d)
local notation "Id₀" => Identifier L p x
local notation "N₀" => occurrences L p x

def initial : Tail L p x :=
  (fun _ => 0,fun _ => ⟨0,Nat.succ_pos _⟩,fun _ => ⟨0,Nat.succ_pos _⟩)

def env (z : D6.Sample L p x) (t : Tail L p x) : Ω L p x :=
  (z,(fun _ => (0,0)),(fun _ _ => 0),t)

def coord (q : D8.Dart x) : Option Id₀ :=
  let n := Nat.pair (ConcreteC.vEnc q.1) (Nat.pair (ConcreteC.vEnc q.2 + 1) 2)
  if h : n ∈ (D6.hidden x L p).toV2.Ard then some (.inr (.inr (.inl ⟨n,h⟩)))
  else none

def outId (r : RowD) : Option Id₀ :=
  if r.ch = .mat then coord L p x (D4.undart x (r.matIO.getD (0,0)).1) else none

def ratio (t : Tail L p x) (r : RowD) : ℂ :=
  match outId L p x r with
  | none => 1
  | some i => wV N₀ (t.2.2 i) / 2

variable (z : D6.Sample L p x) (t : Tail L p x) (w : Word d x.t)
local notation "E" => env L p x z t
local notation "E₀" => env L p x z (initial L p x)

theorem ratio_one {r : RowD} (h : r.ch ≠ .mat) : ratio L p x t r = 1 := by
  simp [ratio,outId,h]

private theorem matrix_scale (r : RowD) (hr : r.ch = .mat) :
    let q := D4.undart x (r.matIO.getD (0,0)).1
    matrixW L p x E q = ratio L p x t r * matrixW L p x E₀ q := by
  simp only [ratio,outId,hr,if_true,coord,matrixW]
  split
  · simp only [W,collisions,env,initial]
    have he : wV N₀ ⟨0,Nat.succ_pos _⟩ = 2 := by simp [wV,unitRoot]
    rw [he]
    ring
  · simp

private theorem output_scale (r : RowD) (D : SlotD x.V d) (pins : Mask d)
    (y : SC.Proj.Pos (d-1)) (pm : D8.Dart x → Bool) (R : (D8.Dart x → Bool) → ℂ) :
    output L p x E r D pins y pm R =
      ratio L p x t r * output L p x E₀ r D pins y pm R := by
  have hu : cube L p x E = cube L p x E₀ := rfl
  have hp : D8.phase L p x E = D8.phase L p x E₀ := rfl
  by_cases hr : r.ch = .mat
  · have hm := matrix_scale L p x z t r hr
    simp only [output,hr,hm,hu,hp]
    ac_rfl
  · rw [ratio_one L p x t hr,one_mul]
    cases h : r.ch <;> simp only [output,h,hu,hp]
    contradiction

theorem depth_scale (I : IRec2 d) (r : RowD) (i : D6.Index d x.t) (n : ℕ) (s : Deform d) :
    D8.atDepth L p x w E I r i n s =
      ratio L p x t r * D8.atDepth L p x w E₀ I r i n s := by
  have hp : status L p x w E i = status L p x w E₀ i := rfl
  have hn (hr : r.ch ≠ .mat) := ratio_one L p x t hr
  cases h : r.ch with
  | fore =>
    rw [hn (by simp [h]),one_mul]
    simp only [D8.atDepth,h]
    rfl
  | stop =>
    rw [hn (by simp [h]),one_mul]
    simp only [D8.atDepth,h]
    rfl
  | phys | aux | mat =>
    simp only [D8.atDepth,h,hp,mul_sum]
    refine sum_congr rfl fun y hy => ?_
    split
    · cases he : r.alt with
      | none => simp only [endpoint,he,output_scale L p x z t]; rfl
      | some u =>
        cases u
        simp only [endpoint,he,output_scale L p x z t,mul_ite,mul_zero,mul_sub,mul_neg]
        rfl
    · rw [mul_zero]

theorem before_scale (I : IRec2 d) (r : RowD) (i : D6.Index d x.t) :
    D8.before L p x w E I r i =
      ratio L p x t r * D8.before L p x w E₀ I r i := by
  by_cases hm : r.ch = .mat
  · cases he : r.term <;>
      simp only [D8.before,hm,he,SC.KID.RowSplitKind.termVal,
        depth_scale L p x z t w,mul_ite,mul_zero,mul_sub] <;> rfl
  · have he := ratio_one L p x t hm
    have ha (n : ℕ) : D8.atDepth L p x w E I r i n none =
        D8.atDepth L p x w E₀ I r i n none := by
      rw [depth_scale L p x z t w,he,one_mul]
    rw [he,one_mul]
    simp only [D8.before,ha]
    rfl

theorem law_scale (I : IRec2 d) (q : D4.Inc d) (i : D6.Index d x.t) (D : Labels x) :
    lawRow L p x w E I i q D 1 = ratio L p x t q.1 * lawRow L p x w E₀ I i q D 1 := by
  have hc (B : D8.Mask d) :
      D8.change L p x E ⟨w,I,q,i⟩ B 1 =
        ratio L p x t q.1 * D8.change L p x E₀ ⟨w,I,q,i⟩ B 1 := by
    simp only [D8.change, depth_scale L p x z t w, mul_sub]
  simp only [lawRow, before_scale L p x z t w, meanChange, hc,
    show (E).1 = (E₀).1 from rfl, mul_ite, mul_zero, mul_sum]
  split_ifs
  · exact sum_congr rfl fun B _ => mul_left_comm _ _ _
  all_goals rfl

-- The finite product calculation is the W-coordinate calculation of
-- P22_Moments, specialized here to the matrix output identifiers.
section Moment
attribute [local instance 2000] instBEqOfDecidableEq

private theorem counts {ι : Type} [Fintype ι] [DecidableEq ι]
    (xs : List ι) (f : ι → ℂ) : (xs.map f).prod = ∏ i, f i ^ xs.count i := by
  rw [prod_list_map_count]
  exact prod_subset (subset_univ _) fun i _ hi => by
    rw [List.count_eq_zero.mpr (fun h => hi (List.mem_toFinset.mpr h)),pow_zero]

open Classical in
private theorem allOne {ι : Type} [Fintype ι] (r : ι → Prop) [DecidablePred r] :
    (∏ i, if r i then (1 : ℂ) else 0) = if ∀ i, r i then 1 else 0 := by
  by_cases hr : ∀ i, r i
  · simp [hr]
  · rw [if_neg hr]
    obtain ⟨i,hi⟩ := not_forall.mp hr
    exact prod_eq_zero (mem_univ i) (if_neg hi)

open Classical in
theorem collision_list (xs : List Id₀) (h : xs.length ≤ N₀) :
    (∫ y, (xs.map fun i => wV N₀ (y i)).prod ∂collisionLaw L p x) =
      if xs.Nodup then 1 else 0 := by
  have hw := RD4L.w_law N₀
  have := discrete_prob _ hw.1 hw.2.1
  have cnt (y : Collisions L p x) := counts xs (fun i => wV N₀ (y i))
  have hm (i : Id₀) : xs.count i ≤ N₀ := le_trans (List.count_le_length ..) h
  simp only [cnt,collisionLaw]
  refine (integral_fintype_prod_eq_prod («E» := fun _ => Fin (wK N₀))
    (μ := fun _ => discrete (wP N₀))
    (fun (i : Id₀) k => wV N₀ k ^ xs.count i)).trans ?_
  simp only [fun i => collision_moment (hm i), allOne, List.nodup_iff_count_le_one]

end Moment



def ids (rs : List RowD) := rs.filterMap (outId L p x)

theorem ratio_prod (rs : List RowD) :
    (rs.map (ratio L p x t)).prod =
      ((ids L p x rs).map (fun i => wV N₀ (t.2.2 i))).prod / 2 ^ (ids L p x rs).length := by
  induction rs with
  | nil => simp [ids]
  | cons r rs ih =>
    rw [List.map_cons,List.prod_cons,ih,ratio]
    cases he : outId L p x r with
    | none => simp [ids,he]
    | some i =>
      simp only [ids,List.filterMap_cons,he,List.map_cons,List.prod_cons,List.length_cons]
      rw [pow_succ',div_mul_div_comm]

open Classical in
def factor (rs : List RowD) : ℂ :=
  if (ids L p x rs).Nodup then 1 / 2 ^ (ids L p x rs).length else 0

open Classical in
theorem integrate_ratio (rs : List RowD) (h : rs.length ≤ N₀) :
    (∫ u, (rs.map (ratio L p x u)).prod ∂tailLaw L p x) = factor L p x rs := by
  have := D7.uniform_prob (by decide : 0 < 2)
  have := D7.uniform_prob (show 0 < D7.order L p x from Nat.succ_pos _)
  have hw := RD4L.w_law N₀
  have := D7.discrete_prob _ hw.1 hw.2.1
  let f := fun y : Collisions L p x => ((ids L p x rs).map fun i => wV N₀ (y i)).prod
  have hc : (∫ y, f y ∂collisionLaw L p x) =
      (if (ids L p x rs).Nodup then (1 : ℂ) else 0) :=
    collision_list L p x _ ((List.length_filterMap_le ..).trans h)
  have ht : (∫ u, f u.2.2 ∂tailLaw L p x) = ∫ y, f y ∂collisionLaw L p x := by
    unfold tailLaw signLaw phaseLaw collisionLaw
    rw [integral_fun_snd (fun y : Phases L p x × Collisions L p x => f y.2), integral_fun_snd f]
    simp
  simp_rw [ratio_prod]
  rw [integral_div]
  change (∫ u, f u.2.2 ∂tailLaw L p x) / _ = _
  rw [ht,hc,factor]
  split <;> simp

end CritFPTAS.CA1V2J.P7.Matrix
