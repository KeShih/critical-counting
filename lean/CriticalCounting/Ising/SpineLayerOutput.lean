import CriticalCounting.Ising.SpinePathOutput
import CriticalCounting.Ising.SpineSolver

/-!
# One denominator for a complete postorder layer

Only the empirical normalization changes from shape to shape. The
dyadic mass, signed edge scale and common inverse activity are charged
once. Every partial sum uses the same denominator as the final answer.

Integration notes (review 2026-12-13). The six trailing #print axioms lines of the handoff were removed (audited in Audit.lean). F is a positive clearing witness ≤ cap, not claimed to divide it. Output magnitudes only; no bit complexity of intermediate steps.

Contributed through the Dot helper handoff resumed-forecast-20261213/ising-spine-layer-output (sha256 79b00560...); rechecked here.
-/

open Finset
set_option linter.unusedSectionVars false

namespace CriticalCounting.Ising.Spine.Plan.Output

open PortEvents Denominators Retain Proposal Route

def slab (k B : ℕ) (c : ℚ) := (c⁻¹).den^(k+1) * 2^(B+1)

def cap (Δ N M B k : ℕ) {E : Type} [Fintype E] (q : E → ℚ) (c : ℚ) :=
  slab k B c * ((max 1 (N*M*PathPay.scale Δ B))^(4^k) * PacketQ.signScale q (k+1))

noncomputable def sizeLimit (k : ℕ) (c : ℚ) :=
  ((4^k : ℕ) : ℝ) * |((c⁻¹ : ℚ) : ℝ)|^(k+1)

private theorem power {D : ℕ} {x : ℝ} (h : Clears D x) (k : ℕ) :
    Clears (D^k) (x^k) := by
  induction k with
  | zero => rw [pow_zero,pow_zero]; exact clears_one _
  | succ k ih => rw [pow_succ,pow_succ]; exact PacketQ.clear_mul ih h

private theorem summed {ι : Type} {D : ℕ} {f : ι → ℝ} (s : Finset ι)
    (h : ∀ i ∈ s, Clears D (f i)) : Clears D (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty]; exact clears_zero D
  | @insert a s ha ih =>
    obtain ⟨x,hx⟩ := h a (mem_insert_self _ _)
    obtain ⟨y,hy⟩ := ih (fun j hj => h _ (mem_insert_of_mem hj))
    exact ⟨x+y,by rw [sum_insert ha,add_mul,hx,hy,Int.cast_add]⟩

theorem normalize {k B D : ℕ} (c : ℚ) {w x : ℝ} (hw : Clears (2^(B+1)) w)
    (hx : Clears D x) :
    Clears (slab k B c * D) ((((c⁻¹ : ℚ):ℝ)^(k+1) * w) * ((-1)^k*x)) := by
  have hn : Clears 1 ((-1:ℝ)^k) := ⟨(-1:ℤ)^k,by simp⟩
  exact PacketQ.clear_mul (PacketQ.clear_mul (power (PacketQ.single_clear _) _) hw)
    (by simpa only [one_mul] using PacketQ.clear_mul hn hx)

/-- The result is uniform in the subset of shapes accumulated so far. -/
theorem layer {k B J D : ℕ} (c : ℚ) (w x : PlaneShape → ℚ) (d : PlaneShape → ℕ)
    (hJ : 0 < J) (hD : 0 < D)
    (hw : ∀ t ∈ PlaneShape.layer k, Clears (2^(B+1)) (w t : ℝ) ∧ |(w t : ℝ)| ≤ 1)
    (hx : ∀ t ∈ PlaneShape.layer k,
      0 < d t ∧ d t ≤ J ∧ Clears (d t * D) (x t : ℝ) ∧ |(x t : ℝ)| ≤ 1) :
    ∃ F : ℕ, 0 < F ∧ F ≤ slab k B c * (J^(4^k)*D) ∧
      ∀ S ⊆ PlaneShape.layer k,
        let y := ∑ t ∈ S, ((c⁻¹)^(k+1) * w t) * ((-1)^k*x t)
        Clears F (y : ℝ) ∧ |(y : ℝ)| ≤ sizeLimit k c := by
  let P := ∏ t ∈ PlaneShape.layer k, d t
  have hp : 0 < P := prod_pos (fun t ht => (hx t ht).1)
  have hd : P ≤ J^(4^k) :=
    (Finset.prod_le_pow_card _ _ _ fun t ht => (hx t ht).2.1).trans
      (Nat.pow_le_pow_right hJ (PlaneShape.card_layer_le k))
  refine ⟨slab k B c * (P*D),?_,?_,?_⟩
  · exact Nat.mul_pos (Nat.mul_pos (pow_pos (Rat.den_pos _) _) (by positivity)) (Nat.mul_pos hp hD)
  · exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hd)
  · intro S hS
    dsimp only
    simp only [Rat.cast_sum,Rat.cast_mul,Rat.cast_pow,Rat.cast_neg,Rat.cast_one]
    constructor
    · apply summed
      intro t ht
      have hm : d t ∣ P := Finset.dvd_prod_of_mem _ (hS ht)
      have h0 := clears_dvd (hx t (hS ht)).2.2.1 (mul_dvd_mul_right hm D)
      have hc := normalize (k := k) (B := B) c (hw t (hS ht)).1 h0
      simpa only [Rat.cast_inv] using hc
    · refine (abs_sum_le_sum_abs _ _).trans ?_
      calc
        _ ≤ ∑ _t ∈ S, |((c⁻¹ : ℚ):ℝ)|^(k+1) := by
          apply sum_le_sum
          intro t ht
          rw [abs_mul, abs_mul, abs_pow, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
          exact (mul_le_of_le_one_right (by positivity) (hx t (hS ht)).2.2.2).trans
            (mul_le_of_le_one_right (by positivity) (hw t (hS ht)).2)
        _ ≤ sizeLimit k c := by
          rw [sum_const,nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
            ((card_le_card hS).trans (PlaneShape.card_layer_le k))) (by positivity)

section Graph

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {Δ B M : ℕ} (G : WeightedMultigraph V E) (pf ps : E → Fin Δ)
  (U : Finset (V × Fin Δ)) (p : V × Fin Δ) (rank : XDart V E Δ → ℕ)
  (q : E → ℚ)
local notation "Port" => V × Fin Δ
local notation "NP" => Fintype.card (V × Fin Δ)

/-- In particular, the weight of an empty root row is exactly zero. -/
theorem layer_cap (hΔ : 2 ≤ Δ) (dom : List Port) (cover : ∀ v, v ∈ dom)
    (k : ℕ) (c : ℚ) (w : PlaneShape → PlaneShape → Port → ℚ)
    (emit : PlaneShape → Draw V E Δ B M)
    (hw : ∀ t ∈ PlaneShape.layer k, Clears (2^(B+1)) (w t t p : ℝ) ∧ |(w t t p : ℝ)| ≤ 1) :
    ∃ F : ℕ, 0 < F ∧ F ≤ cap Δ NP M B k q c ∧
      Clears F (coefficient G pf ps U p rank q dom k c w emit : ℝ) ∧
      |(coefficient G pf ps U p rank q dom k c w emit : ℝ)| ≤ sizeLimit k c := by
  let x := fun t => solve G pf ps U rank q (w t) (emit t) dom t p
  let R := fun t => sheet G pf ps U rank q (w t) (emit t) t []
  let d := fun t => PathPay.payDen (weight (R t) p)
  let J := max 1 (NP*M*PathPay.scale Δ B)
  let D := PacketQ.signScale q (k+1)
  have hx (t : PlaneShape) (ht : t ∈ PlaneShape.layer k) :
      0 < d t ∧ d t ≤ J ∧ Clears (d t*D) (x t : ℝ) ∧ |(x t : ℝ)| ≤ 1 := by
    have hf := program_packet_fits G pf ps U rank q (w t) (emit t) (Visit.start (r := t)) p
    rw [PlaneShape.mem_layer.mp ht] at hf
    unfold x
    rw [solve_eq G pf ps U rank q (w t) (emit t) dom cover]
    exact ⟨PathPay.payDen_pos _, PathPay.payDen_bound _
      (program_weights_cap G pf ps U rank q (w t) (emit t) hΔ (Visit.start (r := t)) p),
      read_clear _ _ hf,read_bound _ _ hf⟩
  obtain ⟨a,ha,hb,hc⟩ := layer (k := k) (B := B) c (fun t => w t t p) x d
    (show 0 < J from Nat.zero_lt_one.trans_le (le_max_left _ _)) (PacketQ.scale_pos q _) hw hx
  exact ⟨a,ha,hb,hc _ (Finset.Subset.refl _)⟩

end Graph
end CriticalCounting.Ising.Spine.Plan.Output
