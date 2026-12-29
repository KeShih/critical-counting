import CritFPTAS.CA1V2_P3

/-! # Weighted branch count for one D3 step

The offsets in rows B1/C1/C3 and continuation lengths are the only
unbounded labels. Charge a geometric weight for each such label.
-/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.Spread
open AH ReadoutAsm CA2 SC.Phi SC.Words SC.Phi.N SC.Phi.N.lemmaB_inj_aux D3
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 4096

variable {d : ℕ} {q : ℝ}

def lengthE : Ev d → ℕ
  | .succ _ j _ | .exh _ j | .rowB1 j _ | .rowC1 _ j _ | .rowC3 j _ => j
  | _ => 0

def weightE (q : ℝ) (E : List (Ev d)) := q ^ (E.map lengthE).sum

private def total (q : ℝ) (X : List (List (Ev d))) := (X.map (weightE q)).sum

private def unit (d : ℕ) (q : ℝ) := (d:ℝ) * (1-q)⁻¹ + 1
def eventCap (d : ℕ) (q : ℝ) := 32 * (2:ℝ)^d * unit d q ^ 3

private theorem ux (hq : 0 ≤ q) (hh : q < 1) :
    (d : ℝ) ≤ unit d q ∧ 1 ≤ unit d q := by
  have hn : 0 < 1-q := sub_pos.mpr hh
  have hv : 1 ≤ (1-q)⁻¹ := (one_le_inv₀ hn).mpr (by linarith)
  unfold unit
  have := le_mul_of_one_le_right (Nat.cast_nonneg (α := ℝ) d) hv
  constructor <;> linarith

private theorem upper (hq : 0 ≤ q) (hh : q < 1) (n : ℕ) :
    ((List.range n).map fun a => q^a).sum ≤ (1-q)⁻¹ := by
  have aux : ∀ n : ℕ, ((List.range n).map fun a => q^a).sum * (1-q) = 1 - q^n := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [List.range_succ,List.map_append,List.sum_append,add_mul,ih]
      simp [pow_succ]; ring
  rw [← one_div,le_div_iff₀ (by linarith : 0 < 1-q),aux]
  exact sub_le_self _ (pow_nonneg hq _)

private theorem flattened {α β : Type} (xs : List α) (f : α → List β) (w : β → ℝ) :
    ((xs.flatMap f).map w).sum = (xs.map fun x => ((f x).map w).sum).sum := by
  induction xs <;> simp_all

private theorem const_list {α : Type} (xs : List α) (f : α → ℝ) (u : ℝ)
    (h : ∀ a, f a ≤ u) : (xs.map f).sum ≤ xs.length * u := by
  induction xs with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    linarith [h a]

private theorem map_const {α : Type} (xs : List α) (u : ℝ) :
    (xs.map fun _ => u).sum = xs.length * u := by
  induction xs with
  | nil => simp
  | cons a as ih => simp; ring

private theorem map_scale {α : Type} (xs : List α) (u : ℝ) (f : α → ℝ) :
    (xs.map fun a => u * f a).sum = u * (xs.map f).sum := by
  induction xs <;> simp_all [mul_add]

private theorem map_mono {α : Type} (xs : List α) (f g : α → ℝ)
    (h : ∀ a, f a ≤ g a) : (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons a as ih => exact add_le_add (h a) ih

private theorem label_count (d : ℕ) : ((labels d).length : ℝ) ≤ d := by
  simp [labels]

private theorem lr (hq : 0 ≤ q) (hh : q < 1) (g p b n : ℕ) (dir : Dir) :
    ((runOut (d := d) g p b n dir).map fun a => weightE q (runEv dir a)).sum ≤ unit d q := by
  have ha : 0 ≤ unit d q := zero_le_one.trans (ux hq hh).2
  unfold runOut
  split
  · rw [List.map_append,List.sum_append,flattened]
    unfold unit
    apply add_le_add
    · simp only [List.map_map,Function.comp_def,runEv,weightE,List.map_cons,
        List.map_nil,List.sum_cons,List.sum_nil,lengthE,add_zero]
      simp_rw [map_const]
      rw [map_scale]
      exact mul_le_mul (label_count d) (upper hq hh _)
        (List.sum_nonneg fun z hz => by obtain ⟨a,_,rfl⟩ := List.mem_map.mp hz; positivity)
        (Nat.cast_nonneg _)
    · simp [runEv,weightE,lengthE]
      exact pow_le_one₀ hq hh.le
  · simpa using ha

private theorem pair_total (hq : 0 ≤ q) (hh : q < 1) (g : ℕ)
    (L : Item d) (w : WWord d) (R : Item d) (a b : Option (ℕ × ℕ)) :
    total q (pairEvs g L w R a b) ≤ unit d q ^ 2 := by
  have hl : ((oLs g L w a).map fun z => weightE q (runEv .L z)).sum ≤ unit d q := by
    rcases a with _|⟨p,n⟩
    · simpa [oLs,runEv,weightE] using (ux (d := d) hq hh).2
    exact lr hq hh _ _ _ _ _
  have hr : ((oRs g w R b).map fun z => weightE q (runEv .R z)).sum ≤ unit d q := by
    rcases b with _|⟨p,n⟩
    · simpa [oRs,runEv,weightE] using (ux (d := d) hq hh).2
    exact lr hq hh _ _ _ _ _
  unfold total pairEvs
  rw [flattened,sq]
  simp only [List.map_map,Function.comp_def,weightE,List.map_append,List.sum_append,pow_add]
  simp_rw [map_scale]
  rw [show ∀ f : ROut d → ℝ, ∀ c : ℝ, ((oLs g L w a).map fun z => f z * c).sum =
    ((oLs g L w a).map f).sum * c by
      intro f c; simp_rw [mul_comm _ c]; rw [map_scale]]
  exact mul_le_mul hl hr (List.sum_nonneg fun z hz => by
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hz
    positivity) (zero_le_one.trans (ux hq hh).2)

private theorem tsum_append (X Y : List (List (Ev d))) :
    total q (X ++ Y) = total q X + total q Y := by simp [total]

private theorem tsum_cons (z : Ev d) (X : List (List (Ev d))) :
    total q (X.map (z :: ·)) = q ^ lengthE z * total q X := by
  unfold total
  simp only [List.map_map,Function.comp_def,weightE,List.map_cons,List.sum_cons,pow_add]
  rw [map_scale]
  rfl

private theorem sd_count (d : ℕ) : ((sdProducts d).length : ℝ) ≤ 4 * (2:ℝ)^d := by
  apply Nat.cast_le (α := ℝ) |>.mpr (List.length_filter_le ..) |>.trans
  have aux (xs : List (List (Fin (d-1)))) :
      (xs.flatMap fun sl => [true,false].flatMap fun bk =>
        [true,false].map fun fw => (sl,bk,fw)).length = 4 * xs.length := by
    induction xs <;> simp_all; omega
  rw [aux,List.length_sublists]
  simp only [labels,List.length_finRange]
  push_cast
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (Nat.sub_le d 1)) (by norm_num)

private theorem chain_total (hq : 0 ≤ q) (hh : q < 1) (g : ℕ)
    (L : Item d) (w : WWord d) (R : Item d) (p : ℕ) :
    total q (chainEvs g L w R p) ≤ 3 + 4 * (2:ℝ)^d * unit d q ^ 2 := by
  have hss : total q ((sdProducts d).flatMap fun x =>
      (sdEvs g L w R p x).map (.sD x.1 x.2.1 x.2.2 :: ·)) ≤ 4 * (2:ℝ)^d * unit d q ^ 2 := by
    unfold total
    rw [flattened]
    refine (const_list _ _ (unit d q ^ 2) ?_).trans
      (mul_le_mul_of_nonneg_right (sd_count d) (sq_nonneg _))
    intro x
    change total q ((sdEvs g L w R p x).map (.sD x.1 x.2.1 x.2.2 :: ·)) ≤ _
    simp only [tsum_cons,lengthE,pow_zero,one_mul]
    unfold sdEvs
    split
    · simpa [total,weightE] using one_le_pow₀ (n := 2) (ux (d := d) hq hh).2
    exact pair_total hq hh _ _ _ _ _ _
  unfold chainEvs
  rw [tsum_append,tsum_append,tsum_append]
  have h₁ : total q [[Ev.sM (d:=d)]] = 1 := by simp [total,weightE,lengthE]
  have h₂ : total q (if gapB (.wd w) R = g then [[Ev.sTp (d:=d)]] else []) ≤ 1 := by
    split <;> simp [total,weightE,lengthE]
  have h₃ : total q (if gapB L (.wd w) = g then [[Ev.sTm (d:=d)]] else []) ≤ 1 := by
    split <;> simp [total,weightE,lengthE]
  linarith

private theorem sides (hq : 0 ≤ q) (hh : q < 1) (a n : ℕ) :
    ((sidesRange d a n).map fun y => q ^ (y.piv-a)).sum ≤ unit d q := by
  unfold sidesRange
  rw [flattened,List.range'_eq_map_range]
  simp only [List.map_map,Function.comp_def,Nat.add_sub_cancel_left]
  simp_rw [map_const]
  rw [map_scale]
  exact (mul_le_mul (label_count d) (upper hq hh _)
    (List.sum_nonneg fun z hz => by obtain ⟨i,_,rfl⟩ := List.mem_map.mp hz; positivity)
    (Nat.cast_nonneg _)).trans (le_add_of_nonneg_right zero_le_one)

private theorem filtered {α : Type} (xs : List α) (f : α → ℝ)
    (p : α → Bool) (hf : ∀ x, 0 ≤ f x) :
    ((xs.filter p).map f).sum ≤ (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.filter_cons,List.map_cons,List.sum_cons]
    split
    · exact add_le_add le_rfl ih
    · exact ih.trans (le_add_of_nonneg_left (hf x))

private theorem core_total (hq : 0 ≤ q) (hh : q < 1) (g : ℕ)
    (L : Item d) (w : WWord d) (R : Item d) :
    total q (coreEvs g L w R) ≤ eventCap d q := by
  let U := unit d q
  let D := (2:ℝ)^d
  have hD : 1 ≤ D := one_le_pow₀ (by norm_num)
  have hd : (d : ℝ) ≤ U := (ux hq hh).1
  have hu : 1 ≤ U := (ux hq hh).2
  have h0 : 0 ≤ U := zero_le_one.trans hu
  have hu2 : U ≤ U^2 := by nlinarith
  have hu3 : U^2 ≤ U^3 := pow_le_pow_right₀ hu (by decide)
  have hmax : U^3 ≤ D * U^3 := le_mul_of_one_le_left (by positivity) hD
  have hc : 1 ≤ eventCap d q := by
    change 1 ≤ 32 * D * U^3
    nlinarith
  have h₂ : D*U^2 ≤ D*U^3 := mul_le_mul_of_nonneg_left hu3 (zero_le_one.trans hD)
  have spine (p : ℕ) :
      total q (chainEvs g L w R p) ≤ 3 + 4 * D * U ^ 2 := chain_total hq hh _ _ _ _ _
  have pair (a b : Option (ℕ × ℕ)) : total q (pairEvs g L w R a b) ≤ U^2 :=
    pair_total hq hh _ _ _ _ _ _
  have B₁ (x : Side d) :
      total q (((sidesRange d w.s (w.e + 1 - w.s)).filter fun y => decide (y ≠ x)).map
        fun y => [.rowB1 (y.piv - w.s) y.lab]) ≤ U := by
    simp only [total,List.map_map,Function.comp_def,weightE,List.map_cons,List.map_nil,
      List.sum_cons,List.sum_nil,lengthE,add_zero]
    exact (filtered _ _ _ (fun y => by positivity)).trans (sides hq hh _ _)
  have C₁ (i : ℕ) :
      total q ((labels d).flatMap fun ℓ => (sidesRange d w.s (i-w.s)).map fun y =>
        [.rowC1 ℓ (y.piv-w.s) y.lab]) ≤ U^2 := by
    unfold total
    rw [flattened,sq]
    refine (const_list _ _ U ?_).trans (mul_le_mul_of_nonneg_right
      ((label_count d).trans hd) h0)
    intro z
    simpa [Function.comp_def,weightE,lengthE] using sides (d := d) hq hh w.s (i-w.s)
  have C₂ :
      total q ((labels d).flatMap fun ℓ =>
        (pairEvs g L w R (some (w.s,0)) none).map (.rowC2 ℓ :: ·)) ≤ U^3 := by
    unfold total
    rw [flattened,show U^3 = U * U^2 by ring]
    refine (const_list _ _ (U^2) ?_).trans (mul_le_mul_of_nonneg_right
      ((label_count d).trans hd) (sq_nonneg _))
    intro z
    change total q _ ≤ _
    simp only [tsum_cons,lengthE,pow_zero,one_mul]
    exact pair _ _
  have C₃ (i : ℕ) :
      total q ((sidesRange d w.s (i-w.s)).flatMap fun y =>
        (pairEvs g L w R none (some (i,w.e-i))).map (.rowC3 (y.piv - w.s) y.lab :: ·)) ≤ U^3 := by
    unfold total
    rw [flattened,show U^3 = U^2 * U by ring]
    have hmul := mul_le_mul_of_nonneg_left (sides (d := d) hq hh w.s (i-w.s)) (sq_nonneg U)
    rw [← map_scale] at hmul
    refine (map_mono _ _ _ ?_).trans hmul
    intro z
    change total q _ ≤ _
    rw [tsum_cons,lengthE,mul_comm]
    exact mul_le_mul_of_nonneg_right (pair _ _) (by positivity)
  have D₁ : total q ((labels d).map fun ℓ => [.rowD1 ℓ]) ≤ U := by
    simpa [total,weightE,lengthE,Function.comp_def,map_const]
      using ((label_count d).trans hd)
  have E₁ : total q ((labels d).map fun ℓ => [.rowE1 ℓ]) ≤ U := by
    simpa [total,weightE,lengthE,Function.comp_def,map_const]
      using ((label_count d).trans hd)
  have hrow : total q [[Ev.rowC0 (d:=d)]] = 1 := by simp [total,weightE,lengthE]
  have hnil : total (d:=d) q [] = 0 := rfl
  have he : eventCap d q = 32 * D * U^3 := rfl
  unfold coreEvs
  cases hm : w.mrk <;> cases hs : w.st <;> simp only [tsum_append,tsum_cons,lengthE,pow_zero,
    one_mul]
  all_goals first
    | simpa [total,weightE,lengthE] using hc
    | skip
  all_goals first
    | rename_i x
      linarith only [he,hu,hu2,hu3,hmax,h₂,spine x.piv,B₁ x,
        pair (some (w.s,0)) none,pair none (some (w.e,0))]
    | rename_i x i
      linarith only [he,hu,hu2,hu3,hmax,E₁,pair none (some (i,w.e-i))]
    | rename_i i f
      cases f <;> simp only [tsum_append,tsum_cons,lengthE,pow_zero,one_mul,hrow,hnil] <;>
        linarith only [he,hu,hu2,hu3,hmax,h₂,spine i,C₁ i,C₂,C₃ i,D₁,
          pair none (some (i,w.e-i)),pair (some (w.s,0)) (some (i,w.e-i))]

private theorem projected {α β : Type} (xs : List α) (f : α → Option β) (u : α → ℝ) (v : β → ℝ)
    (hu : ∀ x, 0 ≤ u x) (hv : ∀ x y, f x = some y → v y = u x) :
    ((xs.filterMap f).map v).sum ≤ (xs.map u).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.filterMap_cons,List.map_cons,List.sum_cons]
    cases h : f x with
    | none => exact ih.trans (le_add_of_nonneg_left (hu x))
    | some y =>
      simp only [List.map_cons,List.sum_cons,hv x y h]
      exact add_le_add le_rfl ih

theorem moves_bound (hq : 0 ≤ q) (hh : q < 1) (g : ℕ) (xs : List (Item d)) :
    ((moves g xs).map fun z => weightE q z.events).sum ≤ eventCap d q := by
  unfold moves
  split
  · simp only [List.map_nil,List.sum_nil]
    unfold eventCap
    have hu := (ux (d:=d) hq hh).2
    positivity
  · rename_i pre L v R post hf
    refine le_trans (projected _ _ (weightE q) _ ?_ ?_) (core_total hq hh g L v R)
    · intro x; unfold weightE; positivity
    intro x y h
    obtain ⟨a,_,rfl⟩ := Option.map_eq_some_iff.mp h
    rfl

end CritFPTAS.CA1V2J.P16.P16K3.Spread
end
