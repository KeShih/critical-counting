import CritFPTAS.CA1V2_P16K3_WallCredit
import CritFPTAS.CA1V2_P21_Path

/-! # Weighted count of D3 paths

The duration toll can be made arbitrarily small. The fixed overhead
depends on the geometry and the degree, and is paid before enumeration.
-/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.Spread
open Finset AH ReadoutAsm CA2 SC.Phi SC.Words SC.Phi.N D3 P21.Path
open private P21.Path.moved from CritFPTAS.CA1V2_P21_Path
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 4096

variable {d g : ℕ} {xs : List (Item d)} {q : ℝ}

def reserve (g : ℕ) (xs : List (Item d)) := budget xs + 2*(g+1)*pot xs

def duration (p : List (Choice d)) := (p.map (fun z => (z.1.runs.map Run.len).sum)).sum

def routeCap (d : ℕ) (q : ℝ) := max 1 (eventCap d q)

private theorem routeCap_ge_one (d : ℕ) (q : ℝ) : 1 ≤ routeCap d q := by
  change (1:ℝ) ≤ max 1 (32 * (2:ℝ)^d * ((d:ℝ) * (1-q)⁻¹+1)^3)
  exact le_max_left _ _

def weightR (q : ℝ) (p : List (Choice d)) := q^(2*duration p)

private theorem scale_sum {α : Type} (xs : List α) (u : ℝ) (f : α → ℝ) :
    (xs.map fun a => u * f a).sum = u * (xs.map f).sum := by
  induction xs <;> simp_all [mul_add]

private theorem scale_flat {α β : Type} (xs : List α) (u : ℝ)
    (f : α → List β) (v : β → ℝ) (b : α → ℝ) (h : ∀ x ∈ xs, u * ((f x).map v).sum ≤ b x) :
    u * ((xs.flatMap f).map v).sum ≤ (xs.map b).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons,List.map_append,List.sum_append,List.map_cons,List.sum_cons,mul_add]
    exact add_le_add (h _ List.mem_cons_self) (ih fun y hy => h _ (List.mem_cons_of_mem _ hy))

private theorem extend_sum (q : ℝ) (z : Choice d) (ps : List (List (Choice d))) :
    ((ps.map (z :: ·)).map (weightR q)).sum =
      q^(2*(z.1.runs.map Run.len).sum) * (ps.map (weightR q)).sum := by
  rw [List.map_map,← scale_sum]
  congr 2
  funext p
  simp [weightR,duration,mul_add,pow_add]

private theorem leaf (hq : 0 < q) (hh : q < 1) :
    q^(reserve g xs) * (([[]] : List (List (Choice d))).map (weightR q)).sum ≤
      routeCap d q ^ pot xs := by
  simpa [weightR,duration] using (pow_le_one₀ hq.le hh.le (n := reserve g xs)).trans
    (one_le_pow₀ (n := pot xs) (routeCap_ge_one d q))

theorem path_weight (hd : 2 ≤ d) (hq : 0 < q) (hh : q < 1) (hi : Sound g xs) (n : ℕ) :
    q^(reserve g xs) * ((enumerate g n xs).map (weightR q)).sum ≤ routeCap d q ^ pot xs := by
  induction n generalizing xs with
  | zero => exact leaf hq hh
  | succ n ih =>
    rw [enumerate]
    split
    · rename_i hu
      have hcap := routeCap_ge_one d q
      have hp := pot_pos_of_unf hu
      refine (scale_flat _ _ _ _ (fun z =>
        routeCap d q ^ (pot xs - 1) * weightE q z.1.events) ?_).trans ?_
      · intro z hz
        have hm : z.1 ∈ moves g xs :=
          List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp hz)
        have hpot := (P21.Path.moved hm).2
        have hwi : ∀ w ∈ words xs, lemmaN_WI w := by
          obtain ⟨hg,_,_,hi,hr⟩ := hi
          exact lemmaN_reach SC.Phi.N.lemmaI hi hg hr
        have hj := credit hd hi.1 hi.inv hwi hm
        have hl : (z.1.events.map lengthE).sum + reserve g z.1.work ≤
            reserve g xs + 2 * (z.1.runs.map Run.len).sum := by
          have h := Nat.mul_le_mul_left (2*(g+1)) hpot
          rw [Nat.mul_succ] at h
          unfold reserve
          omega
        have hu := ih (hi.advance hm)
        have hqz := pow_le_pow_of_le_one hq.le hh.le hl
        have hnn : 0 ≤ ((enumerate g n z.1.work).map (weightR q)).sum := by
          apply List.sum_nonneg
          intro x hx
          obtain ⟨p,_,rfl⟩ := List.mem_map.mp hx
          exact pow_nonneg hq.le _
        rw [extend_sum,← mul_assoc,← pow_add]
        refine (mul_le_mul_of_nonneg_right hqz hnn).trans ?_
        rw [pow_add,mul_assoc,mul_comm (routeCap d q ^ _)]
        exact mul_le_mul_of_nonneg_left (hu.trans (pow_le_pow_right₀ hcap (by omega)))
          (pow_nonneg hq.le _)
      · rw [scale_sum]
        have he : ((moves g xs).zipIdx.map (fun z => weightE q z.1.events)).sum =
            ((moves g xs).map fun z => weightE q z.events).sum := by
          have hm := List.map_map (l := (moves g xs).zipIdx) (f := Prod.fst)
            (g := fun z : Move d => weightE q z.events)
          rw [List.zipIdx_map_fst] at hm
          exact congrArg List.sum hm.symm
        rw [he]
        refine (mul_le_mul_of_nonneg_left ((moves_bound hq.le hh g xs).trans
          (show eventCap d q ≤ routeCap d q from le_max_right _ _)) (pow_nonneg (zero_le_one.trans hcap) _)).trans ?_
        rw [← pow_succ,Nat.sub_add_cancel hp]
    · exact leaf hq hh

theorem bounded_routes (hd : 2 ≤ d) (hq : 0 < q) (hh : q < 1) (hi : Sound g xs) (n T : ℕ)
    (A : Finset (List (Choice d))) (ha : ∀ p ∈ A, p ∈ enumerate g n xs ∧ duration p ≤ T) :
    (A.card : ℝ) ≤ routeCap d q ^ pot xs * q⁻¹ ^ reserve g xs * (q⁻¹ ^ 2)^T := by
  classical
  have hb : (A.card : ℝ) * q^(2*T) ≤ ((enumerate g n xs).map (weightR q)).sum := by
    rw [← List.sum_toFinset _ (enumerate_nd g n xs)]
    calc
      _ = ∑ _ ∈ A, q^(2*T) := by simp
      _ ≤ ∑ p ∈ A, weightR q p := sum_le_sum fun p hp =>
        pow_le_pow_of_le_one hq.le hh.le (Nat.mul_le_mul_left _ (ha p hp).2)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (fun p hp => List.mem_toFinset.mpr (ha p hp).1)
        (fun _ _ _ => pow_nonneg hq.le _)
  rw [← pow_mul, inv_pow,inv_pow,← div_eq_mul_inv,← div_eq_mul_inv,
    le_div_iff₀ (by positivity),le_div_iff₀ (by positivity),mul_comm _ (q^reserve g xs)]
  exact (mul_le_mul_of_nonneg_left hb (pow_nonneg hq.le _)).trans (path_weight hd hq hh hi n)

end CritFPTAS.CA1V2J.P16.P16K3.Spread
end
