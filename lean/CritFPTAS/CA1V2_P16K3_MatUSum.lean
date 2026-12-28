import CritFPTAS.CA1V2_P16K3_MatPaid
import CritFPTAS.CA1V2_P16_alt_agy_OptCount

/-! # Summing the static, U2 and Z4 terms for one matrix shape

Fixing the two arms and the alternative leaves one static term, one
low correction and a geometric series each of high corrections and changes.
The common prefix is paid once, including when the two arms coincide.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.MatJoint
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words ConcreteD SC.Proj
open P16 altAgy altAgy.ShiftedN15 altAgyR2 SCStops Terminal P7K.S1
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 4096
variable {d : ℕ} (hd : 2 ≤ d) (ε : ℝ) (h : 0 < ε)

def uDepth : CTerm → ℕ
  | .u2hi j => j
  | _ => 0

def uValue (K : ℝ) (r : RowD) : ℝ :=
  K * dpow (d-1) (length r : ℝ) *
    Real.exp (19 * D0.beta hd ε * length r - 2 * D0.beta hd ε * ((r.alt.map Prod.fst).getD 0 : ℕ)) *
    Real.exp (-(4 * D0.small hd ε * (uDepth r.term : ℝ)))

theorem uValue_nn (K : ℝ) (hK : 0 ≤ K) (r : RowD) : 0 ≤ uValue hd ε K r :=
  mul_nonneg (mul_nonneg (mul_nonneg hK (dpow_nonneg _ _)) (Real.exp_pos _).le)
    (Real.exp_pos _).le

theorem atSlot_U {L : Plan d} {x : Instc d} {w : Word d x.t}
    {wd j : ℕ} {name : Option (TieName d)} {s : Fin d} {q : D4.Inc d}
    (hq : q ∈ D4.atSlot L x w wd j name s)
    (hm : q.1.ch = .mat) (hz : q.1.term ≠ .z4) :
    q.1.rho = 0 ∧ (q.1.term = .static ∨ q.1.term = .u2lo ∨ ∃ k, q.1.term = .u2hi k) := by
  obtain ⟨ℓ,hℓ,t,htr,rfl⟩ := mem_atSlot hq
  obtain ⟨v,hv,htv⟩ := List.mem_flatMap.mp htr
  have hch : v.ch = .mat := ((er_fields (er_of_mem_terms htv)).2.1).symm.trans hm
  have hs : v.term = .static ∧ v.rho = 0 := by
    obtain ⟨a,rfl,_⟩ := mem_alternatives hv
    exact ⟨(label_props hℓ).1,(label_props hℓ).2.2.1⟩
  change t.term ≠ .z4 at hz
  change t.rho = 0 ∧ (t.term = .static ∨ t.term = .u2lo ∨ ∃ k, t.term = .u2hi k)
  rcases List.mem_cons.mp htv with rfl|ht
  · exact ⟨hs.2,.inl hs.1⟩
  rcases List.mem_append.mp ht with ht|ht
  · simp only [hch] at ht
    rcases List.mem_cons.mp ht with rfl|ht
    · exact ⟨hs.2,.inr (.inl rfl)⟩
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp ht
    exact ⟨hs.2,.inr (.inr ⟨k,rfl⟩)⟩
  · obtain ⟨_,_,rfl⟩ := List.mem_map.mp ht
    exact (hz rfl).elim

local notation "B₀" => (Real.log d / 1048576)
local notation "s₀" => (D0.small hd ε)
local notation "β₀" => (D0.beta hd ε)

def uSumConst (K : ℝ) : ℝ := K * (2 + (1 - Real.exp (-(4 * s₀)))⁻¹)

include h in
theorem uSumConst_nn (K : ℝ) (hK : 0 ≤ K) : 0 ≤ uSumConst hd ε K := by
  have hs := D0.small_pos hd h
  have hq : Real.exp (-(4 * s₀)) < 1 := Real.exp_lt_one_iff.mpr (by linarith only [hs])
  exact mul_nonneg hK (add_nonneg (by norm_num) (inv_nonneg.mpr (sub_nonneg.mpr hq.le)))

include h in
private theorem uDepth_sum (S : Finset CTerm)
    (hs : ∀ t ∈ S, t = .static ∨ t = .u2lo ∨ ∃ j, t = .u2hi j) :
    ∑ t ∈ S, Real.exp (-(4 * s₀ * (uDepth t : ℝ))) ≤
      2 + (1 - Real.exp (-(4 * s₀)))⁻¹ := by
  let N := S.sup uDepth + 1
  have hsub : S ⊆ insert CTerm.static (insert CTerm.u2lo ((range N).image CTerm.u2hi)) := by
    intro t ht
    have hb : uDepth t < N := Nat.lt_succ_of_le (le_sup (f := uDepth) ht)
    rcases hs t ht with rfl | rfl | ⟨j,rfl⟩
    · exact mem_insert_self _ _
    · exact mem_insert_of_mem (mem_insert_self _ _)
    · exact mem_insert_of_mem (mem_insert_of_mem (mem_image.mpr ⟨j, mem_range.mpr hb, rfl⟩))
  have hq : Real.exp (-(4 * s₀)) < 1 :=
    Real.exp_lt_one_iff.mpr (by linarith only [D0.small_pos hd h])
  have hg : ∑ j ∈ range N, Real.exp (-(4 * s₀ * (j : ℝ))) ≤
      (1 - Real.exp (-(4 * s₀)))⁻¹ := by
    refine le_trans ?_ (altAgy.geom_sum_le_inv (Real.exp_pos _).le hq N)
    refine sum_le_sum fun j _ => le_of_eq ?_
    rw [← Real.exp_nat_mul]
    exact congrArg Real.exp (by ring)
  refine (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => (Real.exp_pos _).le)).trans ?_
  rw [sum_insert (by simp [mem_image]), sum_insert (by simp [mem_image]),
    sum_image (by intro i _ j _ hij; exact CTerm.u2hi.inj hij)]
  simp only [uDepth,Nat.cast_zero,mul_zero,neg_zero,Real.exp_zero]
  linarith only [hg]

include hd in
private theorem shape_sum (K : ℝ) (hK : 0 ≤ K) (T₀ : Finset (D4.Inc d))
    (R T a : ℕ) (c : ℝ) (V : RowD → ℝ) (f : D4.Inc d → ℝ) (B : ℝ)
    (hb : ∑ q ∈ T₀, f q ≤ B)
    (hv : ∀ q ∈ T₀, V q.1 ≤ K * dpow (d-1) ((R + T - a : ℕ) : ℝ) *
      Real.exp c * f q) :
    ∑ q ∈ T₀, V q.1 ≤ K * B * Real.exp c * (((d:ℝ)⁻¹)^(R+T-a)) := by
  have hp : dpow (d-1) ((R+T-a:ℕ) : ℝ) = ((d:ℝ)⁻¹)^(R+T-a) := by
    rw [dpow, show d - 1 + 1 = d by omega, Real.rpow_neg (Nat.cast_nonneg _),
      Real.rpow_natCast, inv_pow]
  refine (sum_le_sum hv).trans ?_
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left hb
    (mul_nonneg (mul_nonneg hK (dpow_nonneg (d-1) ((R+T-a:ℕ) : ℝ))) (Real.exp_pos c).le)).trans_eq ?_
  rw [hp]
  ring

include h in
theorem uValue_sum (K : ℝ) (hK : 0 ≤ K) (T₀ : Finset (D4.Inc d))
    (R T a : ℕ) (alt : Option (ℕ × Bool))
    (hi : Set.InjOn (fun q : D4.Inc d => (q.1.term,q.1.rho)) ↑T₀)
    (hs : ∀ q ∈ T₀, q.1.rho = 0 ∧
      (q.1.term = .static ∨ q.1.term = .u2lo ∨ ∃ j, q.1.term = .u2hi j) ∧
      length q.1 = R + T - a ∧ q.1.alt = alt) :
    ∑ q ∈ T₀, uValue hd ε K q.1 ≤ uSumConst hd ε K *
      Real.exp (24 * B₀ * ((R:ℝ) + T) - s₀ * ((alt.map Prod.fst).getD 0 : ℕ)) *
      (((d:ℝ)⁻¹)^(R+T-a)) := by
  let n := R + T - a
  let k := (alt.map Prod.fst).getD 0
  have ht : Set.InjOn (fun q : D4.Inc d => q.1.term) ↑T₀ := by
    intro q hq u hu he
    exact hi hq hu (Prod.ext he ((hs q hq).1.trans (hs u hu).1.symm))
  have hm := uDepth_sum hd ε h (T₀.image fun q => q.1.term) (by
    intro t hmem
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hmem
    exact (hs q hq).2.1)
  rw [sum_image ht] at hm
  have he : 19 * β₀ * n - 2 * β₀ * k ≤ 24 * B₀ * ((R:ℝ) + T) - s₀ * k := by
    have hp := (D0.beta_pos hd h).le
    have hn : (n : ℝ) ≤ (R : ℝ) + T := by
      dsimp only [n]
      exact_mod_cast Nat.sub_le (R + T) a
    have hb : β₀ ≤ B₀ := by linarith only [beta_le_tiny_log hd ε h, hp]
    have hs' : s₀ ≤ β₀ := by
      unfold D0.small
      exact div_le_self hp (by linarith only [Nat.cast_nonneg (α := ℝ) (D0.cap hd ε)])
    linarith only [mul_le_mul_of_nonneg_left hn (hp.trans hb),
      mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg (α := ℝ) n),
      mul_le_mul_of_nonneg_right hs' (Nat.cast_nonneg (α := ℝ) k),
      mul_nonneg hp (Nat.cast_nonneg (α := ℝ) n), mul_nonneg hp (Nat.cast_nonneg (α := ℝ) k)]
  refine shape_sum hd K hK T₀ R T a (24 * B₀ * ((R:ℝ) + T) - s₀ * k) (uValue hd ε K)
    (fun q => Real.exp (-(4 * s₀ * (uDepth q.1.term : ℝ)))) _ hm ?_
  intro q hq
  rw [uValue,(hs q hq).2.2.1,(hs q hq).2.2.2]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) (mul_nonneg hK (dpow_nonneg _ _)))
    (Real.exp_pos _).le

/-- One change term per radius for the same joint shape. -/
def zValue (K : ℝ) (r : RowD) : ℝ :=
  K * dpow (d-1) (length r : ℝ) *
    Real.exp (24 * B₀ * length r - s₀ * ((r.alt.map Prod.fst).getD 0 : ℕ)) *
    Real.exp (-(s₀ * (r.rho : ℝ)))

theorem zValue_nn (K : ℝ) (hK : 0 ≤ K) (r : RowD) : 0 ≤ zValue hd ε K r :=
  mul_nonneg (mul_nonneg (mul_nonneg hK (dpow_nonneg _ _)) (Real.exp_pos _).le)
    (Real.exp_pos _).le

def zSumConst (K : ℝ) : ℝ := K * (1 - Real.exp (-s₀))⁻¹

include h in
theorem zSumConst_nn (K : ℝ) (hK : 0 ≤ K) : 0 ≤ zSumConst hd ε K := by
  have hq : Real.exp (-s₀) < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos (D0.small_pos hd h))
  exact mul_nonneg hK (inv_nonneg.mpr (sub_nonneg.mpr hq.le))

include h in
private theorem zDepth_sum (S : Finset ℕ) :
    ∑ j ∈ S, Real.exp (-(s₀ * (j : ℝ))) ≤ (1 - Real.exp (-s₀))⁻¹ := by
  let N := S.sup id + 1
  have hsub : S ⊆ range N := fun _ hj => mem_range.mpr (Nat.lt_succ_of_le (le_sup (f := id) hj))
  have hq : Real.exp (-s₀) < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos (D0.small_pos hd h))
  refine (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => (Real.exp_pos _).le)).trans ?_
  refine le_trans ?_ (altAgy.geom_sum_le_inv (Real.exp_pos _).le hq N)
  refine sum_le_sum fun j _ => le_of_eq ?_
  rw [← Real.exp_nat_mul]
  exact congrArg Real.exp (by ring)

include h in
theorem zValue_sum (K : ℝ) (hK : 0 ≤ K) (T₀ : Finset (D4.Inc d))
    (R T a : ℕ) (alt : Option (ℕ × Bool))
    (hi : Set.InjOn (fun q : D4.Inc d => (q.1.term,q.1.rho)) ↑T₀)
    (hs : ∀ q ∈ T₀, q.1.term = .z4 ∧ length q.1 = R + T - a ∧ q.1.alt = alt) :
    ∑ q ∈ T₀, zValue hd ε K q.1 ≤ zSumConst hd ε K *
      Real.exp (24 * B₀ * ((R:ℝ) + T) - s₀ * ((alt.map Prod.fst).getD 0 : ℕ)) *
      (((d:ℝ)⁻¹)^(R+T-a)) := by
  let n := R + T - a
  let k := (alt.map Prod.fst).getD 0
  have hr : Set.InjOn (fun q : D4.Inc d => q.1.rho) ↑T₀ := by
    intro q hq u hu he
    exact hi hq hu (Prod.ext ((hs q hq).1.trans (hs u hu).1.symm) he)
  have hm := zDepth_sum hd ε h (T₀.image fun q => q.1.rho)
  rw [sum_image hr] at hm
  have he : 24 * B₀ * n - s₀ * k ≤ 24 * B₀ * ((R:ℝ) + T) - s₀ * k := by
    have hn : (n : ℝ) ≤ (R : ℝ) + T := by
      dsimp only [n]
      exact_mod_cast Nat.sub_le (R + T) a
    have hl := ConcreteCA1.L.log_pos_of_two_le hd
    linarith only [mul_le_mul_of_nonneg_left hn hl.le]
  refine shape_sum hd K hK T₀ R T a (24 * B₀ * ((R:ℝ) + T) - s₀ * k) (zValue hd ε K)
    (fun q => Real.exp (-(s₀ * (q.1.rho : ℝ)))) _ hm ?_
  intro q hq
  rw [zValue,(hs q hq).2.1,(hs q hq).2.2]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) (mul_nonneg hK (dpow_nonneg _ _)))
    (Real.exp_pos _).le


end CritFPTAS.CA1V2J.P16.P16K3.MatJoint
end
