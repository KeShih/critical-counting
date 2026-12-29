import DegreeFree.Ising.Depth

/-! The exact scan and both branches stay in the unit ball. This removes
a factor linear in the number of slots from the accuracy calculation. -/
namespace CriticalCounting.Threshold.Spin.Fast
open Finset Slot CriticalCounting.Walks.Ising CriticalCounting.Walks.Ising.Lists
open CriticalCounting.Walks.Ising.TurnNet (l1)
noncomputable section
variable {D : Type} [Fintype D] [DecidableEq D] {d : ℕ}

omit [DecidableEq D] in
theorem unit_blend (j : Fin d) {x y : D → ℝ} (hx : l1 x ≤ 1) (hy : l1 y ≤ 1) :
    l1 (blended d j.val x y) ≤ 1 := by
  have h := gap_blend j x y 0 0
  have he : (fun _ : D => blend d j.val 0 0) = 0 := by
    funext c
    exact blend_self j.isLt _
  simp only [Pi.zero_apply, he,gap,sub_zero] at h
  refine (div_le_div_iff_of_pos_right (sizeFactor_pos D)).mp ?_
  exact h.trans ((blend_mono j.isLt
    (div_le_div_of_nonneg_right hx (sizeFactor_pos _).le)
    (div_le_div_of_nonneg_right hy (sizeFactor_pos _).le)).trans_eq (blend_self j.isLt _))

theorem solved_unit {r : Rule D} (hr : r.Valid) (hc : r.seed = 0 ∨
    (r.gain = 0 ∧ r.rate = 0 ∧ l1 r.seed ≤ 1))
    {x : D → ℝ} (hx : l1 x ≤ 1) (hp : |r.price x| ≤ 1/3) :
    l1 (r.solve x) ≤ 1 := by
  have h : l1 (r.base x) + |r.price x| ≤ 1 := by
    rcases hc with h|⟨h,h',h''⟩
    · have he : r.base 0 = 0 := by funext c; simp [Rule.base,h,mask]
      have hf : r.price 0 = 0 := by simp [Rule.price]
      have hv := hr.perturb x 0
      rw [he,hf,sub_zero,sub_zero,sub_zero] at hv
      exact hv.trans hx
    · have he : r.base x = r.seed := by funext c; simp [Rule.base,h]
      rw [he,Rule.price,h',zero_mul,abs_zero,add_zero]
      exact h''
  have he : r.solve x = (1 + r.price x)⁻¹ • r.base x := by
    funext c
    simp [Rule.solve,div_eq_inv_mul]
  have hh : 0 < 1 + r.price x := by linarith only [hp,(abs_le.mp hp).1]
  rw [he,l1_smul,abs_of_pos (inv_pos.mpr hh),inv_mul_le_iff₀ hh]
  linarith only [h,neg_le_abs (r.price x)]

variable {V E : Type} [DecidableEq E] [Fintype E] [Fintype V] [DecidableEq V]
  {L : Layout E d} {edge : E → V × V} {a : Slot E} {A : Finset E} {t : E → ℝ}

omit [Fintype E] in
theorem pass_seed (A : Finset E) (a : Slot E) (s : Option (Slot E)) (t : E → ℝ) (k : ℝ) :
    (passRule A a s t k).seed = 0 := by
  cases s <;> simp [passRule,Rule.copy]
  split <;> rfl

theorem take_seed (A : Finset E) (a : Slot E) (P : Finset (Slot E)) (s : Option (Slot E))
    (t : E → ℝ) (d : ℕ) :
    let r := takeRule A a P s t d
    r.seed = 0 ∨ (r.gain = 0 ∧ r.rate = 0 ∧ l1 r.seed ≤ 1) := by
  intro r
  cases s with
  | none => left; rfl
  | some b =>
    by_cases hb : b.1 ∈ A
    · left; simp [r,takeRule,hb]
    · right
      simp [r,takeRule,hb,Rule.stop,l1,apply_ite (abs : ℝ → ℝ)]

variable (h : L.Fits edge) (ha : a.1 ∉ A) (hd : 2 ≤ d) (hf : Feasible A edge d)

include hd hf in
theorem solved_pair (ht : ∀ e ∈ A, |t e| ≤ crit d e) (i j : Fin d)
    {y : Slot E → ℝ} (hy : h.CorrectRight ha t i j y)
    (hl : l1 (h.point ha t i (j.val+1)) ≤ 1) (hr : l1 y ≤ 1) :
    let X := (h.order a A ha).graph i j.val
    let l := passRule X a (L.scan a i j) t ((d:ℝ)-j.val)
    let r := takeRule X a (L.marks a i j.val) (L.scan a i j) t d
    l1 (l.solve (h.point ha t i (j.val+1))) ≤ 1 ∧ l1 (r.solve y) ≤ 1 := by
  intro X l r
  have he := h.equation ha (fun e he => (ht e he).trans_lt (crit_lt hd _)) i j hy
  let p := h.order a A ha
  have ht' : ∀ e ∈ X, |t e| ≤ crit d e := fun e he => ht e (p.graph_subset _ _ he)
  have hh : |p.signed t i j.val| ≤ 1/3 :=
    (p.dominated hd ht i _).trans ((p.row hd hf i).coeff_bounds hd j.isLt).2
  have hj : (j.val:ℝ)+1 ≤ d := by exact_mod_cast j.isLt
  refine ⟨solved_unit (r := l) (pass_valid _ _ (by linarith)
    (by linarith [Nat.cast_nonneg (α := ℝ) j.val]) ht') (.inl (pass_seed ..)) hl ?_,
    solved_unit (r := r) (take_valid _ (by omega) (L.arrival _ _ _) ht') (take_seed ..) hr ?_⟩
  · exact he.left.symm ▸ hh
  · exact he.right.symm ▸ hh

set_option maxHeartbeats 500000 in
include h ha hd hf in
theorem exact_unit [NeZero d] (ht : ∀ e ∈ A, |t e| ≤ crit d e) (i j : Fin d)
    {n : ℕ} (hn : d * A.card + d ≤ n + j.val) : l1 (h.point ha t i j.val) ≤ 1 := by
  induction n generalizing A a i j with
  | zero => omega
  | succ n ih =>
    have hl : l1 (h.point ha t i (j.val+1)) ≤ 1 := by
      by_cases hj : j.val+1 < d
      · exact ih ha hf ht i ⟨_,hj⟩ (by change _ ≤ n + (j.val+1); omega)
      · rw [show j.val+1=d by omega,h.point_end ha]; simp [l1]
    obtain ⟨y,hy,hr⟩ : ∃ y, h.CorrectRight ha t i j y ∧ l1 y ≤ 1 := by
      by_cases hs : ∃ b, L.scan a i j = some b ∧ b.1 ∈ A
      · obtain ⟨b,hb,hm⟩ := hs
        have ha' : (opp b).1 ∉ (h.order a A ha).graph i (j.val+1) := (h.fresh_active ha hb hm).1
        have hdepth := depth_step (P := ⟨L,fun _ => 0,0,0⟩) h ha i j hn hb hm
        have hr := ih (a := opp b) (A := (h.order a A ha).graph i (j.val+1)) ha' (hf.mono ((h.order a A ha).graph_subset _ _))
          (fun e he => ht e ((h.order a A ha).graph_subset _ _ he)) 0 0
          (by rw [Fin.val_zero,Nat.add_zero]; exact hdepth)
        rw [Fin.val_zero,h.point_zero ha'] at hr
        refine ⟨_,?_,hr⟩
        intro c hc _
        rw [hb] at hc
        rw [Option.some.inj hc]
      · exact ⟨0,fun b hb hm => (hs ⟨b,hb,hm⟩).elim,by simp [l1]⟩
    have he := h.equation ha (fun e he => (ht e he).trans_lt (crit_lt hd _)) i j hy
    have hh := ((h.order a A ha).dominated hd ht i j.val).trans
      (((h.order a A ha).row hd hf i).coeff_bounds hd j.isLt).2
    rw [he.solved hh j.isLt]
    exact unit_blend j (solved_pair h ha hd hf ht i j hy hl hr).1
      (solved_pair h ha hd hf ht i j hy hl hr).2

#print axioms exact_unit
end
end CriticalCounting.Threshold.Spin.Fast
