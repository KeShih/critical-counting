import CritFPTAS.SCTransportDefs

/-!
# SC-TRANSPORT-A node [RES] `resolv_basic`: proof

The statement of `resolv_basic_proof` is verbatim the frozen node `SCTransport.resolv_basic`
(`SCTransportNodes.lean`). Sources: transport.md §1 "`R_s = (L+sI)^{-1}` for `s > 0`"; W-K §2.1
"`R_s = (I − P₀ + sI)^{-1} = Σ_j (1+s)^{-j-1} P₀^j`", "`R_s 1_A ≤ R_s 1 = 1/s`". Imports only the
sorry-free `SCTransportDefs`.

Proof: the entries of `P₀^t` are in `[0,1]` with row sums one, so the series
`S = Σ_t (1+s)^{-(t+1)} P₀^t` converges entrywise; `((1+s)I − P₀) S = I` by shifting the series;
hence `S` is the inverse (`Matrix.inv_eq_right_inv`).
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS
namespace SCTransport

open Finset Matrix

section P0

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ}

lemma holdP0_apply (x y : V) : SCGen.holdP0 G d x y =
    (if x = y then SCGen.degDefect G d x else 0) + (if G.Adj x y then 1 / ((d : ℝ) + 1) else 0) := by
  unfold SCGen.holdP0
  by_cases h : x = y
  · subst h; simp
  · simp [h]

lemma degDefect_nonneg (hdeg : ∀ v, G.degree v ≤ d + 1) (x : V) : 0 ≤ SCGen.degDefect G d x := by
  unfold SCGen.degDefect
  have : (G.degree x : ℝ) ≤ d + 1 := by exact_mod_cast hdeg x
  rw [sub_nonneg, div_le_one (by positivity)]; exact this

lemma holdP0_nonneg (hdeg : ∀ v, G.degree v ≤ d + 1) (x y : V) : 0 ≤ SCGen.holdP0 G d x y := by
  rw [holdP0_apply]
  have h1 := degDefect_nonneg G hdeg x
  refine add_nonneg ?_ ?_
  · split_ifs
    · exact h1
    · exact le_rfl
  · split_ifs
    · positivity
    · exact le_rfl

lemma holdP0_rowsum (x : V) : ∑ y, SCGen.holdP0 G d x y = 1 := by
  simp_rw [holdP0_apply]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq, if_pos (Finset.mem_univ x), ← Finset.sum_filter,
    Finset.sum_const, nsmul_eq_mul]
  have hc : (univ.filter (G.Adj x)).card = G.degree x := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter]
  rw [hc]
  unfold SCGen.degDefect
  field_simp
  ring

lemma holdP0_symm (x y : V) : SCGen.holdP0 G d x y = SCGen.holdP0 G d y x := by
  rw [holdP0_apply, holdP0_apply]
  by_cases h : x = y
  · subst h; rfl
  · rw [if_neg h, if_neg (Ne.symm h)]
    by_cases ha : G.Adj x y
    · rw [if_pos ha, if_pos ha.symm]
    · rw [if_neg ha, if_neg (fun h' => ha h'.symm)]

lemma holdP0_transpose : (SCGen.holdP0 G d)ᵀ = SCGen.holdP0 G d := by
  ext x y; rw [Matrix.transpose_apply, holdP0_symm]

lemma holdP0_pow_nonneg (hdeg : ∀ v, G.degree v ≤ d + 1) (t : ℕ) (x y : V) :
    0 ≤ (SCGen.holdP0 G d ^ t) x y := by
  induction t generalizing x y with
  | zero => rw [pow_zero, Matrix.one_apply]; split_ifs <;> norm_num
  | succ t ih =>
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun z _ => mul_nonneg (ih x z) (holdP0_nonneg G hdeg z y)

lemma holdP0_pow_rowsum (t : ℕ) (x : V) : ∑ y, (SCGen.holdP0 G d ^ t) x y = 1 := by
  induction t generalizing x with
  | zero =>
    simp only [pow_zero, Matrix.one_apply]
    rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ x)]
  | succ t ih =>
    simp only [pow_succ, Matrix.mul_apply]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, holdP0_rowsum, mul_one]
    exact ih x

lemma holdP0_pow_le_one (hdeg : ∀ v, G.degree v ≤ d + 1) (t : ℕ) (x y : V) :
    (SCGen.holdP0 G d ^ t) x y ≤ 1 := by
  rw [← holdP0_pow_rowsum G t x]
  exact Finset.single_le_sum (fun z _ => holdP0_pow_nonneg G hdeg t x z) (Finset.mem_univ y)

lemma holdP0_pow_symm (t : ℕ) (x y : V) :
    (SCGen.holdP0 G d ^ t) x y = (SCGen.holdP0 G d ^ t) y x := by
  have h : (SCGen.holdP0 G d ^ t)ᵀ = SCGen.holdP0 G d ^ t := by
    rw [Matrix.transpose_pow, holdP0_transpose]
  have h' := congrFun (congrFun h y) x
  rw [Matrix.transpose_apply] at h'
  exact h'

end P0

/-- **[RES]** (proof of the frozen node `resolv_basic`). -/
theorem resolv_basic_proof {d : ℕ} (hd : 2 ≤ d) {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hdeg : ∀ v, G.degree v ≤ d + 1) {s : ℝ}
    (hs : 0 < s) :
    HasSum (fun t : ℕ => ((1 + s)⁻¹) ^ (t + 1) • (SCGen.holdP0 G d ^ t)) (resolv G d s) ∧
    (∀ x y, 0 ≤ resolv G d s x y) ∧
    (∀ x, ∑ y, resolv G d s x y = 1 / s) ∧
    (∀ x y, resolv G d s x y = resolv G d s y x) ∧
    (∀ x, 1 / (1 + s) ≤ resolv G d s x x) ∧
    ((1 + s) • (1 : Matrix V V ℝ) - SCGen.holdP0 G d) * resolv G d s = 1 ∧
    resolv G d s * ((1 + s) • (1 : Matrix V V ℝ) - SCGen.holdP0 G d) = 1 := by
  set P := SCGen.holdP0 G d with hP
  set c : ℝ := (1 + s)⁻¹ with hc
  have hc0 : 0 < c := by positivity
  have hc1 : c < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have hcs : (1 + s) * c = 1 := by rw [hc]; field_simp
  set a : ℕ → V → V → ℝ := fun t x y => c ^ (t + 1) * (P ^ t) x y with ha
  have ha0 : ∀ t x y, 0 ≤ a t x y := fun t x y =>
    mul_nonneg (by positivity) (holdP0_pow_nonneg G hdeg t x y)
  have hale : ∀ t x y, a t x y ≤ c ^ (t + 1) := fun t x y =>
    mul_le_of_le_one_right (by positivity) (holdP0_pow_le_one G hdeg t x y)
  have hgeom : Summable (fun t : ℕ => c ^ (t + 1)) := by
    simp_rw [pow_succ]
    exact (summable_geometric_of_lt_one hc0.le hc1).mul_right c
  have hsum : ∀ x y, Summable (fun t => a t x y) := fun x y =>
    Summable.of_nonneg_of_le (fun t => ha0 t x y) (fun t => hale t x y) hgeom
  set S : Matrix V V ℝ := fun x y => ∑' t, a t x y with hSdef
  -- the key identity `Σ_z P(x,z) S(z,y) = (1+s) S(x,y) − δ_{xy}`
  have hPS : ∀ x y, ∑ z, P x z * S z y = (1 + s) * S x y - (1 : Matrix V V ℝ) x y := by
    intro x y
    have h1 : ∑ z, P x z * S z y = ∑' t, ∑ z, P x z * a t z y := by
      rw [Summable.tsum_finsetSum (fun z _ => (hsum z y).mul_left (P x z))]
      exact Finset.sum_congr rfl fun z _ => (tsum_mul_left).symm
    have h2 : ∀ t, ∑ z, P x z * a t z y = (1 + s) * a (t + 1) x y := by
      intro t
      have e1 : (1 + s) * c ^ (t + 1 + 1) = c ^ (t + 1) := by
        rw [pow_succ, ← mul_assoc, mul_comm (1 + s), mul_assoc, hcs, mul_one]
      show ∑ z, P x z * (c ^ (t + 1) * (P ^ t) z y) =
        (1 + s) * (c ^ (t + 1 + 1) * (P ^ (t + 1)) x y)
      rw [pow_succ' P t, Matrix.mul_apply, ← mul_assoc, e1, Finset.mul_sum]
      exact Finset.sum_congr rfl fun z _ => by ring
    have h3 : S x y = a 0 x y + ∑' t, a (t + 1) x y := (hsum x y).tsum_eq_zero_add
    have h4 : a 0 x y = c * (1 : Matrix V V ℝ) x y := by simp [ha]
    rw [h1]
    simp_rw [h2]
    rw [tsum_mul_left]
    have : ∑' t, a (t + 1) x y = S x y - c * (1 : Matrix V V ℝ) x y := by
      rw [h3, h4]; ring
    rw [this, mul_sub, ← mul_assoc, hcs, one_mul]
  have hMS : ((1 + s) • (1 : Matrix V V ℝ) - P) * S = 1 := by
    ext x y
    rw [Matrix.sub_mul, Matrix.sub_apply, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_apply,
      smul_eq_mul, Matrix.mul_apply, hPS x y]
    ring
  have hSM : S * ((1 + s) • (1 : Matrix V V ℝ) - P) = 1 := mul_eq_one_comm.1 hMS
  have hRS : resolv G d s = S := by
    unfold resolv
    exact Matrix.inv_eq_right_inv hMS
  -- row sums
  have hrow : ∀ x, ∑ y, S x y = 1 / s := by
    intro x
    have h1 : ∑ y, S x y = ∑' t, ∑ y, a t x y := by
      rw [Summable.tsum_finsetSum (fun y _ => hsum x y)]
    have h2 : ∀ t, ∑ y, a t x y = c ^ (t + 1) := by
      intro t
      simp only [ha]
      rw [← Finset.mul_sum, holdP0_pow_rowsum G t x, mul_one]
    rw [h1]
    simp_rw [h2]
    have h3 : ∑' t : ℕ, c ^ (t + 1) = c * (1 - c)⁻¹ := by
      simp_rw [pow_succ]
      rw [tsum_mul_right, tsum_geometric_of_lt_one hc0.le hc1, mul_comm]
    have e : 1 - c = s * c := by rw [hc]; field_simp; ring
    have hcne := hc0.ne'
    have hsne := hs.ne'
    rw [h3, e]
    field_simp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hRS]
    refine Pi.hasSum.2 fun x => Pi.hasSum.2 fun y => ?_
    have := (hsum x y).hasSum
    simpa [ha, Matrix.smul_apply] using this
  · intro x y; rw [hRS]; exact tsum_nonneg fun t => ha0 t x y
  · intro x; rw [hRS]; exact hrow x
  · intro x y
    rw [hRS]
    show ∑' t, a t x y = ∑' t, a t y x
    exact tsum_congr fun t => by simp only [ha]; rw [holdP0_pow_symm G t x y]
  · intro x
    rw [hRS]
    have h0 : a 0 x x ≤ ∑' t, a t x x :=
      (hsum x x).le_tsum 0 (fun t _ => ha0 t x x)
    have : a 0 x x = 1 / (1 + s) := by simp [ha, hc]
    rw [this] at h0
    exact h0
  · rw [hRS]; exact hMS
  · rw [hRS]; exact hSM

end SCTransport
end CritFPTAS
