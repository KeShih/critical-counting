import CritFPTAS.WalksDefs

/-!
# The Green tail `G_{[l,∞)}(x,y) ≤ B_*/l` (walks.md §2, green.tex §`sec:splice`)

Split each simple path of length `≥ l` at each of its first `l` positions `k = 0, …, l-1`.
The two pieces are simple paths `x → z` and `z → y`, the weights multiply, and the path and `k`
are recovered from the pair (`k` is the length of the first piece, the path is the
concatenation). Hence `l · G_{[l,∞)}(x,y) ≤ Σ_z G(x,z) G(z,y)`, and Cauchy–Schwarz with the
symmetry `G(z,y) = G(y,z)` bounds the right side by `max_x Σ_z G(x,z)²`.
-/

namespace CritFPTAS
namespace Walks

open Finset SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Splitting a path at position `k`. -/
private def splitAt {x y : V} (k : ℕ) (p : G.Path x y) :
    Σ z : V, G.Path x z × G.Path z y :=
  ⟨p.1.getVert k, ⟨p.1.take k, p.2.take k⟩, ⟨p.1.drop k, p.2.drop k⟩⟩

/-- Recovering the length of the first piece and the concatenated walk. -/
private def joinPieces {x y : V} (q : Σ z : V, G.Path x z × G.Path z y) : ℕ × G.Walk x y :=
  (q.2.1.1.length, q.2.1.1.append q.2.2.1)

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private lemma joinPieces_splitAt {x y : V} (k : ℕ) (p : G.Path x y) (hk : k ≤ p.1.length) :
    joinPieces G (splitAt G k p) = (k, p.1) := by
  simp [joinPieces, splitAt, Walk.take_length, hk]

/-- Combinatorial half of the tail bound: `l · G_{[l,∞)}(x,y) ≤ Σ_z G(x,z) G(z,y)`. -/
theorem tail_mul_le_sum_green (d l : ℕ) (x y : V) :
    (l : ℝ) * greenTail G d l x y ≤ ∑ z, greenFn G d x z * greenFn G d z y := by
  set w : ℕ → ℝ := fun n => ((d : ℝ)⁻¹) ^ n with hw
  have hw0 : ∀ n, 0 ≤ w n := fun n => pow_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) _
  set s : Finset (ℕ × G.Path x y) :=
    (range l) ×ˢ ((univ : Finset (G.Path x y)).filter (fun p => l ≤ p.1.length)) with hs
  set φ : ℕ × G.Path x y → Σ z : V, G.Path x z × G.Path z y := fun kp => splitAt G kp.1 kp.2
  set W : (Σ z : V, G.Path x z × G.Path z y) → ℝ := fun q => w q.2.1.1.length * w q.2.2.1.length
  have hLHS : (l : ℝ) * greenTail G d l x y = ∑ kp ∈ s, w kp.2.1.length := by
    rw [hs, Finset.sum_product]
    simp [greenTail, hw]
  have hinj : Set.InjOn φ s := by
    intro a ha b hb hab
    simp only [hs, Finset.coe_product, Set.mem_prod, Finset.coe_range, Set.mem_Iio,
      Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at ha hb
    have h1 := joinPieces_splitAt G a.1 a.2 (by omega)
    have h2 := joinPieces_splitAt G b.1 b.2 (by omega)
    have : joinPieces G (φ a) = joinPieces G (φ b) := by rw [hab]
    simp only [φ] at this
    rw [h1, h2] at this
    simp only [Prod.mk.injEq] at this
    exact Prod.ext this.1 (Subtype.ext this.2)
  have hval : ∀ kp ∈ s, W (φ kp) = w kp.2.1.length := by
    intro kp hkp
    simp only [hs, Finset.mem_product, Finset.mem_range, Finset.mem_filter, Finset.mem_univ,
      true_and] at hkp
    simp only [W, φ, splitAt, Walk.take_length, Walk.drop_length, hw]
    rw [← pow_add]
    congr 1
    omega
  have hRHS : ∑ q : (Σ z : V, G.Path x z × G.Path z y), W q =
      ∑ z, greenFn G d x z * greenFn G d z y := by
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Fintype.sum_prod_type, greenFn, greenFn, Finset.sum_mul_sum]
  rw [hLHS, ← hRHS, ← Finset.sum_congr rfl hval, ← Finset.sum_image hinj]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    fun q _ _ => mul_nonneg (hw0 _) (hw0 _)

/-- **Green tail** (walks.md §2, green.tex §`sec:splice`): if every squared Green row sum is at
most `B` then `l · G_{[l,∞)}(x,y) ≤ B` for every `l`, `x`, `y`. -/
theorem tail_le_of_sq_bound (d : ℕ) (B : ℝ) (hB : ∀ x, ∑ y, greenFn G d x y ^ 2 ≤ B)
    (l : ℕ) (x y : V) : (l : ℝ) * greenTail G d l x y ≤ B := by
  refine (tail_mul_le_sum_green G d l x y).trans ?_
  have hsym : ∑ z, greenFn G d x z * greenFn G d z y = ∑ z, greenFn G d x z * greenFn G d y z :=
    Finset.sum_congr rfl fun z _ => by rw [greenFn_symm G d z y]
  rw [hsym]
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset V) (greenFn G d x) (greenFn G d y)
  have hB0 : 0 ≤ B := (Finset.sum_nonneg fun z _ => sq_nonneg (greenFn G d x z)).trans (hB x)
  have hS0 : 0 ≤ ∑ z, greenFn G d x z * greenFn G d y z :=
    Finset.sum_nonneg fun z _ => mul_nonneg (greenFn_nonneg G d x z) (greenFn_nonneg G d y z)
  have h2 : (∑ z, greenFn G d x z * greenFn G d y z) ^ 2 ≤ B ^ 2 := by
    refine hCS.trans ?_
    have := mul_le_mul (hB x) (hB y) (Finset.sum_nonneg fun z _ => sq_nonneg _) hB0
    simpa [sq] using this
  exact (sq_le_sq₀ hS0 hB0).1 h2

end Walks
end CritFPTAS
