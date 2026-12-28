import CritFPTAS.WalksPhi

/-!
# Sanity facts for the definitions of `WalksPhi.lean`

These lemmas pin down the semantics of the definitions against green.tex:
* `KK_one`, `walkP_one`: one step of the unrestricted walk from a fresh vertex start at `v`
  lands at `w` with probability `#{ports p of v : J(v,p) is at w}/(d+1)` (orientation check);
* `KK_nonneg`, `vecMul_one_KK`, `walkP_sum`: `K_t` is (column-)stochastic, `walkP t v ·` is a
  probability distribution;
* `allowedIn_cons_cons`, `allowedIn_start`: allowed departures on a display;
* `Phi_nonneg`.
-/

namespace CritFPTAS
namespace Walks

open Finset Matrix

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {d : ℕ} (σ : SlotLabel G d) (a : V)

lemma KK_one : KK σ 1 = σ.Jm := by simp [KK, Kop]

/-- Orientation check: `walkP 1 v w = #{p : J(v,p) ∈ ports of w}/(d+1)`. -/
lemma walkP_one (v w : V) :
    walkP σ 1 v w = (1 / ((d : ℝ) + 1)) *
      ∑ p : Fin (d + 1), (if (σ.jmap (v, p)).1 = w then 1 else 0) := by
  simp only [walkP, one_ne_zero, if_false, KK_one, SlotLabel.Jm]
  congr 1
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single v]
  · refine Finset.sum_congr rfl fun p _ => ?_
    simp only [if_true]
    rw [Finset.sum_filter]
    rw [Finset.sum_eq_single (σ.jmap (v, p))]
    · simp
    · intro r _ hr; rw [if_neg (Ne.symm hr)]; split_ifs <;> rfl
    · simp
  · intro x _ hx; simp [hx]
  · simp

lemma Cd_nonneg_entries (hd : 1 ≤ d) (p q : V × Fin (d + 1)) : 0 ≤ Cd V d p q := by
  have h := Cd_mulVec_nonneg (V := V) hd (f := Pi.single q 1)
    (fun r => by by_cases h : r = q <;> simp [h]) p
  simpa [Matrix.mulVec_single_one] using h

lemma Jm_nonneg_entries (p q : V × Fin (d + 1)) : 0 ≤ σ.Jm p q := by
  unfold SlotLabel.Jm; split_ifs <;> norm_num

lemma KK_nonneg (hd : 1 ≤ d) (t : ℕ) (p q : V × Fin (d + 1)) : 0 ≤ KK σ t p q := by
  unfold KK Kop
  have hM : ∀ M N : Matrix (V × Fin (d + 1)) (V × Fin (d + 1)) ℝ,
      (∀ i j, 0 ≤ M i j) → (∀ i j, 0 ≤ N i j) → ∀ i j, 0 ≤ (M * N) i j :=
    fun M N hM hN i j => Finset.sum_nonneg fun k _ => mul_nonneg (hM _ _) (hN _ _)
  have hCJ := hM _ _ (Cd_nonneg_entries hd) (Jm_nonneg_entries σ)
  have hpow : ∀ m i j, 0 ≤ ((Cd V d * σ.Jm) ^ m) i j := by
    intro m; induction m with
    | zero => intro i j; rw [pow_zero, Matrix.one_apply]; split_ifs <;> norm_num
    | succ m ih => intro i j; rw [pow_succ]; exact hM _ _ ih hCJ i j
  exact hM _ _ (Jm_nonneg_entries σ) (hpow _) p q

/-- Column sums of `K_t` are one: `1ᵀ K_t = 1ᵀ`. -/
lemma vecMul_one_KK (hd : 1 ≤ d) (t : ℕ) :
    (fun _ => (1 : ℝ)) ᵥ* KK σ t = fun _ => 1 := by
  have hJ : (fun _ => (1 : ℝ)) ᵥ* σ.Jm = fun _ => 1 := by
    rw [← Matrix.mulVec_transpose, σ.Jm_transpose]; funext p; simp [σ.Jm_mulVec]
  have hC : (fun _ => (1 : ℝ)) ᵥ* Cd V d = fun _ => 1 := by
    have hCT : (Cd V d)ᵀ = Cd V d := by
      simp [Cop, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_mul]
    rw [← Matrix.mulVec_transpose, hCT]; funext q
    rw [Cd_mulVec_eq hd]
    have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    simp [Finset.card_erase_of_mem, hd0]
  unfold KK Kop
  induction (t - 1) with
  | zero => simp [hJ]
  | succ m ih =>
    rw [pow_succ, ← Matrix.mul_assoc, ← Matrix.vecMul_vecMul, ih, ← Matrix.vecMul_vecMul, hC, hJ]

/-- `walkP t v ·` is a probability distribution. -/
lemma walkP_sum (hd : 1 ≤ d) (t : ℕ) (v : V) : ∑ w, walkP σ t v w = 1 := by
  unfold walkP
  split_ifs with ht
  · simp
  · rw [← Finset.mul_sum]
    have : ∑ w, ∑ q ∈ Finset.univ.filter (fun q : V × Fin (d + 1) => q.1 = v),
        ∑ p ∈ Finset.univ.filter (fun p : V × Fin (d + 1) => p.1 = w), KK σ t p q =
        ∑ q ∈ Finset.univ.filter (fun q : V × Fin (d + 1) => q.1 = v), ∑ p, KK σ t p q := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun p : V × Fin (d + 1) => p.1)
        (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    rw [this]
    have hcol : ∀ q, ∑ p, KK σ t p q = 1 := by
      intro q
      have := congrFun (vecMul_one_KK σ hd t) q
      simpa [Matrix.vecMul, dotProduct] using this
    simp only [hcol, Finset.sum_const]
    have hc : (Finset.univ.filter (fun q : V × Fin (d + 1) => q.1 = v)).card = d + 1 := by
      rw [show Finset.univ.filter (fun q : V × Fin (d + 1) => q.1 = v) =
        ({v} : Finset V) ×ˢ (Finset.univ : Finset (Fin (d + 1))) by ext ⟨x, p⟩; simp [eq_comm]]
      simp
    rw [hc, nsmul_eq_mul]; push_cast; field_simp

omit [Fintype V] [DecidableRel G.Adj] in
/-- Allowed departures at the newest vertex of a display: all but the arrival port. -/
lemma allowedIn_cons_cons {v u : V} {t : List V} (hnd : (v :: u :: t).Nodup)
    (p : Fin (d + 1)) : allowedIn σ (v :: u :: t) (v, p) ↔ p ≠ σ.slot v u := by
  constructor
  · rintro ⟨τ, ⟨ext, hext⟩, hh, hal⟩
    -- τ is a suffix with head v; by nodup it is the whole list
    cases ext with
    | nil => simp at hext; subst hext; exact hal
    | cons e ext' =>
      exfalso
      have hvτ : v ∈ τ := List.mem_of_mem_head? hh
      simp only [List.cons_append, List.cons.injEq] at hext
      obtain ⟨rfl, h2⟩ := hext
      have : e ∈ u :: t := by rw [← h2]; exact List.mem_append_right _ hvτ
      exact (List.nodup_cons.1 hnd).1 this
  · intro hp; exact ⟨v :: u :: t, List.suffix_refl _, rfl, hp⟩

omit [Fintype V] [DecidableRel G.Adj] in
/-- At the start every port is allowed. -/
lemma allowedIn_start {l : List V} (hl : [a] <:+ l) (p : Fin (d + 1)) :
    allowedIn σ l (a, p) := ⟨[a], hl, rfl, trivial⟩

lemma disp_nonneg (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) {l : List V}
    (hl : l ∈ liveSet G a) : 0 ≤ disp G d l := by
  unfold disp; linarith [sum_fresh_le hd hdeg ((mem_liveSet G).1 hl)]

lemma Qop_nonneg (hd : 1 ≤ d) (D₀ k : ℕ) (p q : V × Fin (d + 1)) : 0 ≤ Qop σ D₀ k p q := by
  unfold Qop
  rw [Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ => KK_nonneg σ hd _ p q)

lemma Phi_nonneg (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) (K₀ : ℝ) (D₀ : ℕ) :
    0 ≤ Phi σ a K₀ D₀ := by
  unfold Phi
  refine Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun l hl => mul_nonneg
    (disp_nonneg a hd hdeg hl) ?_
  have hb : ∀ q, 0 ≤ bP σ a K₀ D₀ k l q := fun q => by unfold bP; split_ifs <;> norm_num
  exact Finset.sum_nonneg fun q _ => mul_nonneg (hb q)
    (Finset.sum_nonneg fun p _ => mul_nonneg (Qop_nonneg σ hd D₀ k q p) (hb p))

end Walks
end CritFPTAS
