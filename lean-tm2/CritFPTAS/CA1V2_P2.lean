import CritFPTAS.CA1V2I
import CritFPTAS.CA1V2_D2
import CritFPTAS.CA1V2_D3
import CritFPTAS.SCGenOrdPath

/-!
# CA-1 v2, P2. Expansion at fixed spins and the replay iteration

The two fields of CA1V2JSelected.lean:59–67. First work at one raw bit
string, one letter and priority per departure, and a fixed spin set.
Keep the switches intact for the long-arm test. Sum over all side
assignments when removing the permutation averages. Finally integrate
each signed occurrence using its set of required bits.
-/

noncomputable section
namespace CritFPTAS.CA1V2J
open Finset AH CA2 ReadoutAsm
variable {d m t R : ℕ}

namespace P2
open D2 SC.Words AH.N.RD8S

/-! ## Shared windows (pivots.md:12,127) -/

private def demand (B : ℕ → ℝ) (S : Finset ℕ) : ℝ := ∏ i ∈ S, B i

private def Binary (B : ℕ → ℝ) : Prop := ∀ i, B i = 0 ∨ B i = 1

private lemma windows_binary {N : ℕ} (b : Fin N → Bool) : Binary (winB R (boolSeq b)) := by
  intro i
  unfold winB
  refine prod_induction _ (fun x : ℝ => x = 0 ∨ x = 1) ?_ (Or.inr rfl) ?_
  · rintro x y (rfl | rfl) (rfl | rfl) <;> simp
  · intro q _
    unfold boolSeq
    split_ifs <;> simp

variable {B : ℕ → ℝ}

private lemma demand_ite (hB : Binary B) (S : Finset ℕ) :
    demand B S = if ∀ i ∈ S, B i = 1 then 1 else 0 := by
  rw [← prod_boole]
  refine prod_congr rfl fun i _ => ?_
  rcases hB i with h | h <;> simp [h]

private lemma demand_union (hB : Binary B) (S T : Finset ℕ) :
    demand B (S ∪ T) = demand B S * demand B T := by
  simp only [demand_ite hB, forall_mem_union]
  split_ifs <;> simp_all

private lemma demand_biUnion {ι : Type} [Fintype ι] (hB : Binary B) (f : ι → Finset ℕ) :
    demand B (univ.biUnion f) = ∏ k, demand B (f k) := by
  simp only [demand_ite hB, prod_boole]
  apply if_congr _ rfl rfl
  constructor
  · exact fun h k hk i hi => h i (mem_biUnion.mpr ⟨k, hk, hi⟩)
  · intro h i hi
    obtain ⟨k, hk, hki⟩ := mem_biUnion.mp hi
    exact h k hk i hki

private lemma requests_le (pin : Bool) {f : Transitions t} (hf : f ∈ transitions t)
    (e : Fin t → Ends) (v : Sides d t) :
    ∀ i ∈ requested pin f e v, i ≤ t := by
  intro i hi
  simp only [requested, mem_union, mem_biUnion, mem_univ, true_and] at hi
  rcases hi with (hi | ⟨k, hk⟩) | ⟨k, hk⟩
  · unfold D2.optional at hi
    split at hi <;> simp_all
  · have ho := Fintype.mem_piFinset.mp (mem_filter.mp hf).1 k
    rcases h : f k with _ | (_ | _ | r)
    · simp [h, armNeed] at hk
    · simp [h, armNeed] at hk
      omega
    · simp only [h, armNeed, D2.optional] at hk
      split at hk <;> simp at hk <;> omega
    · have hr : r < k.val := by
        unfold selOpts at ho
        split at ho <;> simp [h] at ho
        omega
      simp only [h, armNeed, D2.optional] at hk
      split_ifs at hk <;> simp at hk <;> omega
  · unfold sideNeed at hk
    split at hk <;> simp at hk
    omega

private def bitSet (t R : ℕ) (S : Finset ℕ) : Finset (Fin (t + R)) :=
  univ.filter fun q => q.val ∈ S.biUnion (fun i => Ico i (i + R))

private lemma bitSet_card {S : Finset ℕ} (hS : ∀ i ∈ S, i ≤ t) :
    (bitSet t R S).card = (S.biUnion fun i => Ico i (i + R)).card := by
  rw [← card_image_of_injective _ Fin.val_injective]
  congr 1
  ext q
  simp only [bitSet, mem_image, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact hj
  · intro hq
    obtain ⟨i, hi, h⟩ := mem_biUnion.mp hq
    have := hS i hi
    have := (mem_Ico.mp h).2
    exact ⟨⟨q, by omega⟩, hq, rfl⟩

private lemma demand_bits {S : Finset ℕ} (hS : ∀ i ∈ S, i ≤ t) (b : Fin (t + R) → Bool) :
    demand (winB R (boolSeq b)) S =
      if ∀ q ∈ bitSet t R S, b q = true then 1 else 0 := by
  by_cases h : ∀ q ∈ bitSet t R S, b q = true
  · rw [if_pos h]
    refine prod_eq_one fun i hi => prod_eq_one fun j hj => ?_
    have hj' := mem_range.mp hj
    have hi' := hS i hi
    have hq : i + j < t + R := by omega
    have hb := h ⟨i + j, hq⟩ (mem_filter.mpr ⟨mem_univ _,
      mem_biUnion.mpr ⟨i, hi, mem_Ico.mpr ⟨by dsimp; omega, by dsimp; omega⟩⟩⟩)
    simp [boolSeq, hq, hb]
  · rw [if_neg h]
    push Not at h
    obtain ⟨q, hq, hb⟩ := h
    obtain ⟨i, hi, hqi⟩ := mem_biUnion.mp (mem_filter.mp hq).2
    obtain ⟨h₁, h₂⟩ := mem_Ico.mp hqi
    refine prod_eq_zero hi (prod_eq_zero (mem_range.mpr (show q.val - i < R by omega)) ?_)
    simp [Nat.add_sub_of_le h₁, boolSeq, hb]

/-- Complex version of the bit product calculation in SCChainN_win_cov_bound.lean:19–54. -/
private lemma bit_moment {N : ℕ} (S : Finset (Fin N)) (u : U3) :
    ∑ b : Fin N → Bool, evalC3 (u 0) (u 1) (u 2) (∏ q, bitW (b q)) *
        (if ∀ q ∈ S, b q = true then (1 : ℂ) else 0) = u 0 ^ S.card := by
  let f (q : Fin N) (x : Bool) := if x then u 0 else if q ∈ S then 0 else 1 - u 0
  have e (q : Fin N) : ∑ x, f q x = if q ∈ S then u 0 else 1 := by
    rw [Fintype.sum_bool]
    by_cases h : q ∈ S <;> simp [f, h]
  calc
    _ = ∑ b : Fin N → Bool, ∏ q, f q (b q) := by
      refine sum_congr rfl fun b _ => ?_
      by_cases h : ∀ q ∈ S, b q = true
      · rw [if_pos h, mul_one, evalC3, map_prod]
        refine prod_congr rfl fun q _ => ?_
        by_cases hq : q ∈ S
        · simp [bitW, f, h q hq]
        · cases b q <;> simp [bitW, f, hq]
      · rw [if_neg h, mul_zero]
        push Not at h
        obtain ⟨q, hq, hb⟩ := h
        exact (prod_eq_zero (mem_univ q) (by simp [f, hb, hq])).symm
    _ = _ := by
      rw [← Fintype.prod_sum f]
      simp_rw [e]
      simp

private lemma window_moment {S : Finset ℕ} (hS : ∀ i ∈ S, i ≤ t) (u : U3) :
    ∑ b : Fin (t + R) → Bool, evalC3 (u 0) (u 1) (u 2) (∏ q, bitW (b q)) *
        (demand (winB R (boolSeq b)) S : ℂ) =
      u 0 ^ (S.biUnion fun i => Ico i (i + R)).card := by
  simp only [demand_bits hS, apply_ite Complex.ofReal, Complex.ofReal_one, Complex.ofReal_zero]
  rw [bit_moment, bitSet_card hS]

/-! ## Chronological transitions

Adapt the expansion and vanishing argument of ConcreteCA1L_CFG.lean:533–565,610–650
to the D2 codes. Only after the compatibility filter do we need the signed
endpoint alternatives in the final sum.
-/

private def pinFactor (d : ℕ) (a B : ℕ → ℝ) (pin : Bool) : ℝ :=
  demand B (D2.optional pin 0) * initialVal d (a 0) pin

private def switch (B : ℕ → ℝ) (k : ℕ) : Option ℕ → ℝ
  | none => 1
  | some 0 => B (k + 1)
  | some 1 => B k * (1 - B (k + 1))
  | some (r + 2) => (1 - B r) * (∏ i ∈ Ioc r k, B i) * (1 - B (k + 1))

private def intact (d : ℕ) (a B : ℕ → ℝ) (k : Fin t) (o : Option ℕ) : ℝ :=
  switch B k.val o * transitionVal d a k o

private def arm (d : ℕ) (a B : ℕ → ℝ) (k : Fin t) (o : Option ℕ) (e : Ends) : ℝ :=
  demand B (armNeed k.val e o) * (-1) ^ (e.1.toNat + e.2.toNat) * transitionVal d a k o

private lemma arm_sum (hB : Binary B) (d : ℕ) (a : ℕ → ℝ) (k : Fin t) (o : Option ℕ) :
    intact d a B k o = ∑ e ∈ endOpts o, arm d a B k o e := by
  unfold intact arm
  rcases o with _ | (_ | _ | r)
  · simp [switch, endOpts, armNeed, demand]
  · simp [switch, endOpts, armNeed, demand]
  · simp [switch, endOpts, armNeed, D2.optional]
    simp [demand]
    ring
  · rw [endOpts, Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, armNeed, D2.optional, demand_union hB, switch]
    simp [demand]
    ring

private lemma intact_sum (d : ℕ) (a B : ℕ → ℝ) (k : Fin t) :
    ∑ o ∈ selOpts k, intact d a B k o =
      if k.val + 1 < t then 1 + cWin d a B k.val * fPiv d (a k.val) (a (k.val + 1)) / qd d
      else 1 := by
  unfold selOpts
  split_ifs with hk
  · rw [sum_insert (by simp), sum_image (fun _ _ _ _ h => Option.some_injective _ h),
        sum_range_succ', sum_range_succ']
    unfold cWin
    rw [add_mul, add_div, sum_mul, sum_div]
    have he (r : ℕ) (hr : r ∈ range k.val) :
        intact d a B k (some (r + 1 + 1)) =
          (-pd d) ^ (k.val - r) * (a r - p0 d) * (1 - B r) * (∏ i ∈ Ioc r k.val, B i) *
          (1 - B (k.val + 1)) * fPiv d (a k.val) (a (k.val + 1)) / qd d := by
      simp only [intact, switch, transitionVal, hk, if_true, armVal, mem_range.mp hr]
      ring
    rw [sum_congr rfl he]
    simp only [intact, switch, transitionVal, hk, if_true, armVal]
    ring
  · simp [intact, switch, transitionVal]

private lemma long_code {o : Option ℕ} (h : isLong o = true) : ∃ r, o = some (r + 2) := by
  rcases o with _ | (_ | _ | r) <;> simp_all [isLong]

private lemma incompatible (hB : Binary B) (d : ℕ) (a : ℕ → ℝ) (f : Transitions t)
    (hc : ¬ LongCompat f) : ∏ k, intact d a B k (f k) = 0 := by
  unfold LongCompat at hc
  push Not at hc
  obtain ⟨i, j, hij, hi, hj, hle⟩ := hc
  obtain ⟨r, hr⟩ := long_code hi
  obtain ⟨s, hs⟩ := long_code hj
  rw [hs, Option.getD_some] at hle
  rcases hB (i.val + 1) with hb | hb
  · refine prod_eq_zero (mem_univ j) ?_
    have hmem : i.val + 1 ∈ Ioc s j.val := mem_Ioc.mpr ⟨by omega, hij⟩
    simp only [hs, intact, switch, prod_eq_zero hmem hb, mul_zero, zero_mul]
  · exact prod_eq_zero (mem_univ i) (by simp [hr, intact, switch, hb])

private lemma chain_sum (hB : Binary B) (d t : ℕ) (a : ℕ → ℝ) :
    chainDensity d t a B =
      ∑ pin : Bool, ∑ f ∈ transitions t, ∑ e ∈ Fintype.piFinset (fun k => endOpts (f k)),
        pinFactor d a B pin * ∏ k, arm d a B k (f k) (e k) := by
  have hp : 1 + B 0 * (p0 d - a 0) / (1 - p0 d) = ∑ pin : Bool, pinFactor d a B pin := by
    simp [pinFactor, D2.optional, initialVal, demand]
    ring
  have ht : ∑ f ∈ transitions t, ∏ k, intact d a B k (f k) =
      ∏ k ∈ range (t - 1), (1 + cWin d a B k * fPiv d (a k) (a (k + 1)) / qd d) := by
    unfold transitions
    rw [sum_filter_of_ne (fun f _ hn => by
      by_contra hc
      exact hn (incompatible hB d a f hc)), ← prod_univ_sum]
    simp_rw [intact_sum]
    rw [Fin.prod_univ_eq_prod_range (fun i => if i + 1 < t then
      1 + cWin d a B i * fPiv d (a i) (a (i + 1)) / qd d else 1) t, ← prod_filter]
    congr 1
    ext i
    simp only [mem_filter, mem_range]
    omega
  change (1 + B 0 * (p0 d - a 0) / (1 - p0 d)) *
    (∏ k ∈ range (t - 1), (1 + cWin d a B k * fPiv d (a k) (a (k + 1)) / qd d)) = _
  rw [hp, ← ht, sum_mul_sum]
  refine sum_congr rfl fun pin _ => sum_congr rfl fun f _ => ?_
  simp_rw [arm_sum hB]
  rw [prod_univ_sum, mul_sum]

/-! ## The six alternatives at a side (pivots.md:127–135) -/

/-- Everything per side except the real spin and priority factors. -/
private def choiceWt (u : U3) (b : ℝ) (c : SideChoice) : ℂ :=
  (if c.1 then (b : ℂ) else 1) * (-1) ^ (c.1 && c.2.isSome).toNat *
    (if c.2 = some false then u 1 else 1) * (if c.2 = some true then u 2 else 1)

private def rowWt (u : U3) (b : ℝ) (v : Row d) : ℂ := ∏ j, choiceWt u b (v j)

private def dirVal (D E : ℝ) (c : SideChoice) : ℝ :=
  (if c.2 = some false then D else 1) * (if c.2 = some true then E else 1)

private lemma prod_sideNeed (hB : Binary B) (k : ℕ) (v : Row d) :
    (∏ j, if (v j).1 then (B k : ℂ) else 1) = demand B (sideNeed k v) := by
  unfold sideNeed
  split
  · rename_i h
    obtain ⟨j, hj⟩ := h
    simp only [demand, prod_singleton]
    rcases hB k with hb | hb
    · rw [hb, Complex.ofReal_zero]
      exact prod_eq_zero (mem_univ j) (if_pos hj)
    · simp [hb]
  · rename_i h
    push Not at h
    simp [h, demand]

private lemma rowWt_eq (hB : Binary B) (k : ℕ) (u : U3) (v : Row d) :
    rowWt u (B k) v = (demand B (sideNeed k v) : ℂ) * (-1) ^ sideNeg v *
      u 1 ^ (axisLabels v false).card * u 2 ^ (axisLabels v true).card := by
  simp only [rowWt, choiceWt, prod_mul_distrib, prod_sideNeed hB, prod_pow_eq_pow_sum,
    sideNeg, axisLabels, ← prod_filter, prod_const]

private lemma priority_eq (Q : Quadrature d m) (e : Letter d × Fin m) (v : Row d) :
    (∏ j, dirVal (Q.node e.2 - p0 d)
      (markOf e.1 (sideSlot (slotL e.1) j) - Q.node e.2) (v j)) = priority Q v e := by
  simp only [priority, dirVal, axisLabels, prod_mul_distrib, ← prod_filter, prod_const]

private lemma side_sum (hd : 1 ≤ d) (u : U3) (b a D E z : ℝ) :
    evalC3 (u 0) (u 1) (u 2) (sideFac (d := d) b a D E z) =
      ∑ c : SideChoice, choiceWt u b c * ((sideVal d a z c * dirVal D E c : ℝ) : ℂ) := by
  have hp : (1 : ℂ) - (p0 d : ℂ) ≠ 0 := by
    exact_mod_cast (sub_ne_zero.mpr (p0_lt_one hd).ne')
  have e : (b : ℂ) + (1 - b) * (1 - (p0 d : ℂ))⁻¹ =
      (1 - b * (p0 d : ℂ)) * (1 - (p0 d : ℂ))⁻¹ := by
    field_simp
    ring
  unfold evalC3 sideFac
  simp only [map_add, map_mul, map_one, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
    Complex.coe_algebraMap, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  rw [Fintype.sum_prod_type]
  simp [Fintype.sum_option, choiceWt, sideVal, selected, dirVal, yInc, pd]
  linear_combination ((D : ℂ) * u 1 + E * u 2) *
    (((1 : ℂ) / d * (1 - a) - z) / qd d) * e

private lemma side_prod (l : Letter d) (f : Fin d → ℂ) :
    ∏ s ∈ sideSlots l, f s = ∏ j, f (sideSlot (slotL l) j) := by
  cases d with
  | zero => exact Fin.elim0 l.2
  | succ n =>
    rw [sideSlots, prod_filter, Fin.prod_univ_succAbove _ (l.1 l.2)]
    simp [sideSlot, slotL, Fin.succAbove_ne]

private lemma uncentered (hd : 1 ≤ d) (Q : Quadrature d m) (u : U3) (b a : ℝ)
    (e : Letter d × Fin m) (z : Fin (d - 1) → ℝ) :
    (∏ j, evalC3 (u 0) (u 1) (u 2) (sideFac (d := d) b a (Q.node e.2 - p0 d)
      (markOf e.1 (sideSlot (slotL e.1) j) - Q.node e.2) (z j))) =
      ∑ v : Row d, rowWt u b v * ((spinProduct a z v * priority Q v e : ℝ) : ℂ) := by
  simp_rw [side_sum hd]
  rw [Fintype.prod_sum]
  refine sum_congr rfl fun v _ => ?_
  simp only [prod_mul_distrib, rowWt, spinProduct, ← Complex.ofReal_prod,
    priority_eq, Complex.ofReal_mul]

/-! ## One split of the entire priority product (pivots.md:133–137, words.md:61) -/

private lemma unit_priority (Q : Quadrature d m) (v : Row d)
    (h : ∀ j, (v j).2 = none) (e : Letter d × Fin m) : priority Q v e = 1 := by
  simp [priority, axisLabels, h]

private lemma unit_mean (hd : 1 ≤ d) (Q : Quadrature d m) (v : Row d)
    (h : ∀ j, (v j).2 = none) (J : Fin d) : priorityMean Q v J = 1 := by
  simp only [priorityMean, unit_priority Q v h, mul_one]
  exact piS_sum hd Q _ _

private lemma row_false (hd : 1 ≤ d) (Q : Quadrature d m) (v : Row d)
    (e : Letter d × Fin m) (a : ℝ) (z : Fin (d - 1) → ℝ) :
    rowVal Q v false e a z = meanRow Q v (slotL e.1) a z := by
  by_cases h : (labels v).Nonempty
  · simp [rowVal, h]
  have hv (j : Fin (d - 1)) : v j = (false, none) := by
    have hj : selected (v j) ≠ true := fun hj => h ⟨j, mem_filter.mpr ⟨mem_univ _, hj⟩⟩
    rcases hv : v j with ⟨c, _ | c'⟩ <;> cases c <;> simp_all [selected]
  have hmean (β : Equiv.Perm (Fin (d - 1))) :
      priorityMean Q (relabel v β) (slotL e.1) = 1 :=
    unit_mean hd Q _ (fun j => by simp [relabel, hv]) _
  simp only [rowVal, Bool.false_eq_true, if_false, h, meanRow, hmean, mul_one]
  simp [spinProduct, relabel, hv, sideVal, selected, div_self]

private lemma weighted_mean (Q : Quadrature d m) (u : U3) (b a : ℝ) (J : Fin d)
    (z : Fin (d - 1) → ℝ) :
    (∑ v : Row d, rowWt u b v * (meanRow Q v J a z : ℂ)) =
      ∑ v : Row d, rowWt u b v * ((spinProduct a z v * priorityMean Q v J : ℝ) : ℂ) := by
  let G (v : Row d) := ((spinProduct a z v * priorityMean Q v J : ℝ) : ℂ)
  have hβ (β : Equiv.Perm (Fin (d - 1))) :
      (∑ v : Row d, rowWt u b v * G (relabel v β)) = ∑ v : Row d, rowWt u b v * G v := by
    have hw (v : Row d) : rowWt u b (relabel v β) = rowWt u b v :=
      β.symm.prod_comp (fun j => choiceWt u b (v j))
    simpa only [show ∀ v : Row d, (β.arrowCongr (Equiv.refl SideChoice)) v = relabel v β
      from fun _ => rfl, hw] using
      (β.arrowCongr (Equiv.refl SideChoice)).sum_comp (fun v => rowWt u b v * G v)
  simp only [meanRow, Complex.ofReal_div, Complex.ofReal_sum, ← mul_div_assoc, mul_sum]
  rw [← Finset.sum_div, sum_comm]
  change (∑ β : Equiv.Perm (Fin (d - 1)), ∑ v : Row d, rowWt u b v * G (relabel v β)) /
    ((Fintype.card (Equiv.Perm (Fin (d - 1))) : ℝ) : ℂ) = ∑ v : Row d, rowWt u b v * G v
  simp_rw [hβ]
  rw [sum_const, card_univ, nsmul_eq_mul, Complex.ofReal_natCast, mul_comm]
  exact mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

private lemma row_split (hd : 1 ≤ d) (Q : Quadrature d m) (u : U3) (b a : ℝ)
    (e : Letter d × Fin m) (z : Fin (d - 1) → ℝ) :
    (∏ j, evalC3 (u 0) (u 1) (u 2) (sideFac (d := d) b a (Q.node e.2 - p0 d)
      (markOf e.1 (sideSlot (slotL e.1) j) - Q.node e.2) (z j))) =
      ∑ v : Row d, rowWt u b v * ((rowVal Q v true e a z + rowVal Q v false e a z : ℝ) : ℂ) := by
  rw [uncentered hd]
  simp_rw [row_false hd, Complex.ofReal_add, mul_add]
  rw [sum_add_distrib, weighted_mean, ← sum_add_distrib]
  refine sum_congr rfl fun v _ => ?_
  simp only [rowVal, if_true, Complex.ofReal_mul, Complex.ofReal_sub]
  ring

private lemma center_sum (hd : 1 ≤ d) (Q : Quadrature d m) (v : Sides d t)
    (e : Fin t → Letter d × Fin m) (a : ℕ → ℝ) (z : Fin t → Fin (d - 1) → ℝ) :
    (∏ k, (rowVal Q (v k) true (e k) (a k.val) (z k) +
           rowVal Q (v k) false (e k) (a k.val) (z k))) =
      ∑ C ∈ (priorityTimes v).powerset, ∏ k,
        rowVal Q (v k) (decide (k ∈ C)) (e k) (a k.val) (z k) := by
  let f (k : Fin t) (b : Bool) := rowVal Q (v k) b (e k) (a k.val) (z k)
  have expand : (∏ k, (f k true + f k false)) =
      ∑ C : Finset (Fin t), ∏ k, f k (decide (k ∈ C)) := by
    rw [Fintype.prod_add]
    refine sum_congr rfl fun C _ => ?_
    rw [← Fintype.prod_ite_mem, ← Fintype.prod_ite_mem Cᶜ, ← prod_mul_distrib]
    refine prod_congr rfl fun k _ => ?_
    by_cases h : k ∈ C <;> simp [h]
  refine expand.trans (sum_subset (subset_univ _) ?_).symm
  intro C _ hC
  rw [mem_powerset] at hC
  obtain ⟨k, hk, hn⟩ := not_subset.mp hC
  have no_axis (j : Fin (d - 1)) : (v k j).2 = none := by
    by_contra h
    exact hn (mem_filter.mpr ⟨mem_univ _, j, Option.isSome_iff_ne_none.mpr h⟩)
  exact prod_eq_zero (mem_univ k) (by
    simp [f, hk, rowVal, unit_priority Q _ no_axis, unit_mean hd Q _ no_axis])

private lemma sides_sum (hd : 1 ≤ d) (Q : Quadrature d m) (u : U3) (B : ℕ → ℝ)
    (e : Fin t → Letter d × Fin m) (a : ℕ → ℝ) (z : Fin t → Fin (d - 1) → ℝ) :
    (∏ k : Fin t, ∏ j, evalC3 (u 0) (u 1) (u 2) (sideFac (d := d) (B k.val) (a k.val)
      (Q.node (e k).2 - p0 d) (markOf (e k).1 (sideSlot (slotL (e k).1) j) - Q.node (e k).2)
      (z k j))) =
      ∑ v : Sides d t, ∑ C ∈ (priorityTimes v).powerset, (∏ k, rowWt u (B k.val) (v k)) *
        ((∏ k, rowVal Q (v k) (decide (k ∈ C)) (e k) (a k.val) (z k) : ℝ) : ℂ) := by
  simp_rw [row_split hd Q u]
  rw [Fintype.prod_sum]
  refine sum_congr rfl fun v _ => ?_
  rw [prod_mul_distrib, ← Complex.ofReal_prod, center_sum hd, Complex.ofReal_sum, mul_sum]

/-! ## List occurrences and their three powers (CA1V2JA.lean:404–417) -/

private lemma ordered_sum {α : Type} [LinearOrder α] (S : Finset α) (F : α → ℂ) :
    ((ordered S).map F).sum = ∑ a ∈ S, F a := by
  unfold ordered
  rw [← List.sum_toFinset F (sort_nodup _ _), sort_toFinset]

private lemma sources_sum (F : Source d t → ℂ) :
    ((sources d t).map F).sum =
      ∑ pin : Bool, ∑ f ∈ transitions t, ∑ e ∈ Fintype.piFinset (fun k => endOpts (f k)),
        ∑ v : Sides d t, ∑ C ∈ (priorityTimes v).powerset, F (source pin f e v C) := by
  simp only [sources, SCGen.sum_map_flatMap, endTables, sideTables, centers, tables,
    ordered_sum, List.map_map, Function.comp_def, Fintype.sum_bool, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, add_zero]
  rw [add_comm]

private lemma sign_eq (n : ℕ) :
    (if decide (n % 2 = 1) then (-1 : ℝ) else 1) = (-1) ^ n := by
  rw [neg_one_pow_eq_pow_mod_two]
  rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h]

private def fixedTerm (u : U3) (B : ℕ → ℝ) (s : Source d t) (V : ℂ) : ℂ :=
  demand B s.need * (u 1 ^ s.xdegree * u 2 ^ s.wdegree * V)

private lemma factor (hB : Binary B) (Q : Quadrature d m) (u : U3)
    (e : Fin t → Letter d × Fin m) (a : ℕ → ℝ) (z : Fin t → Fin (d - 1) → ℝ)
    (pin : Bool) (f : Transitions t) (l : Fin t → Ends) (v : Sides d t) (C : Finset (Fin t)) :
    ((pinFactor d a B pin * ∏ k, arm d a B k (f k) (l k) : ℝ) : ℂ) *
      ((∏ k, rowWt u (B k.val) (v k)) *
        ((∏ k, rowVal Q (v k) (decide (k ∈ C)) (e k) (a k.val) (z k) : ℝ) : ℂ)) =
      fixedTerm u B (source pin f l v C) (scalar Q (source pin f l v C) e a z) := by
  simp only [fixedTerm, scalar, row_source]
  simp only [source, sign_eq, negCount, sum_add_distrib, pow_add, requested, demand_union hB,
    demand_biUnion hB, arm, pinFactor, rowWt_eq hB, prod_mul_distrib, prod_pow_eq_pow_sum,
    Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one,
    Complex.ofReal_prod]
  ring

/-- Fixed raw bits, before the Bernoulli polynomial rule (AHPivotData.lean:195–202). -/
private lemma integrand_sum (hd : 1 ≤ d) (Q : Quadrature d m) (x : Instc d) (w : Word d x.t)
    (ρ : Fin x.t → Fin m) (u : U3) (σ : Finset x.V) (b : Fin (x.t + R) → Bool) :
    evalC3 (u 0) (u 1) (u 2) (cIntegrand x.P Q R w ρ σ b) =
      ((original x).map fun s =>
        fixedTerm u (winB R (boolSeq b)) s (bracket Q x w ρ s σ)).sum := by
  let B := winB R (boolSeq b)
  have hB : Binary B := windows_binary b
  let e := D3.draw w ρ
  let a (i : ℕ) := if h : i < x.t then spinV σ (pivAt x.P w ⟨i, h⟩) else 0
  let z (k : Fin x.t) (j : Fin (d - 1)) :=
    spinO σ (slotAt x.P w k (sideSlot (slotL (e k).1) j))
  have ha (k : Fin x.t) : spinV σ (pivAt x.P w k) = a k.val := by simp [a]
  simp only [evalC3, cIntegrand, map_mul, map_prod, MvPolynomial.aeval_C,
    Complex.coe_algebraMap, side_prod]
  conv_lhs =>
    rhs
    simp only [ha]
  change (chainDensity d x.t a B : ℂ) *
    (∏ k : Fin x.t, ∏ j, evalC3 (u 0) (u 1) (u 2) (sideFac (d := d) (B k.val) (a k.val)
      (Q.node (e k).2 - p0 d) (markOf (e k).1 (sideSlot (slotL (e k).1) j) - Q.node (e k).2)
      (z k j))) = _
  rw [chain_sum hB, sides_sum hd Q u B e a z, original, sources_sum]
  simp only [Complex.ofReal_sum, sum_mul]
  simp only [mul_sum]
  exact sum_congr rfl fun pin _ => sum_congr rfl fun f _ => sum_congr rfl fun l _ =>
    sum_congr rfl fun v _ => sum_congr rfl fun C _ => factor hB Q u e a z pin f l v C

/-- Apply the polynomial rule after exchanging the finite sums (pivots.md:127). -/
private lemma average_sources (R : ℕ) (u : U3) (F : Source d t → ℂ) :
    (∑ b : Fin (t + R) → Bool, evalC3 (u 0) (u 1) (u 2) (∏ q, bitW (b q)) *
      ((sources d t).map fun s => fixedTerm u (winB R (boolSeq b)) s (F s)).sum) =
      ((sources d t).map fun s => mon (s.degree R) u * F s).sum := by
  simp only [sources_sum, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun pin _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun f hf => ?_
  rw [sum_comm]
  refine sum_congr rfl fun l _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun v _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun C _ => ?_
  let s := source pin f l v C
  have hS : ∀ i ∈ s.need, i ≤ t := requests_le pin hf l v
  unfold fixedTerm
  simp only [← mul_assoc]
  rw [← sum_mul, ← sum_mul, ← sum_mul, window_moment hS]
  rfl

private lemma initial_at (hd : 1 ≤ d) (Q : Quadrature d m) (R : ℕ) (x : Instc d)
    (w : Word d x.t) (ρ : Fin x.t → Fin m) (u : U3) (σ : Finset x.V) :
    SC.KID.cPolAt x.P Q R w ρ u σ =
      ((original x).map fun s => mon (s.degree R) u * bracket Q x w ρ s σ).sum := by
  refine Eq.trans ?_ (average_sources R u (fun s => bracket Q x w ρ s σ))
  refine sum_congr rfl fun b _ => ?_
  refine Eq.trans ?_ (congrArg (fun y => evalC3 (u 0) (u 1) (u 2) (∏ q, bitW (b q)) * y)
    (integrand_sum hd Q x w ρ u σ b))
  exact map_mul (MvPolynomial.aeval ![u 0, u 1, u 2]) _ _

end P2

variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d)

/-- Spinwise signed expansion with the raw union degree (CA1V2JSelected.lean:59–62). -/
theorem initial_proof : OK (plan hd Q ε h).K ε p x →
    ∀ w : Word d x.t, x.P.live w → ∀ ρ u, ∀ σ ∈ indepSets x.P.G x.P.S,
      SC.KID.cPolAt x.P Q p.R w ρ u σ =
        ((original x).map fun s => mon (s.degree p.R) u * bracket Q x w ρ s σ).sum := by
  intro _ w _ ρ u σ _
  exact P2.initial_at (by omega) Q p.R x w ρ u σ

/-- D3 iterates the rightmost step on the full list (CA1V2JSelected.lean:63–66). -/
theorem run_proof : OK (plan hd Q ε h).K ε p x →
    ∀ w : Word d x.t, x.P.live w →
      let Pi := permanents x.P w
      finals (plan hd Q ε h) p x Pi =
        (fun l : List (Replay d x.t) => l.flatMap (reduce (plan hd Q ε h) x Pi))^[
          rounds (plan hd Q ε h) p x Pi] ((original x).map (start (plan hd Q ε h) p x Pi)) := by
  intro _ w _
  rfl

end CritFPTAS.CA1V2J
end
