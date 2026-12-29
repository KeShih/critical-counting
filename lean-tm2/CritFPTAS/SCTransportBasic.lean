import CritFPTAS.SCTransportN_res
import CritFPTAS.SCTransportN_max
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# SC-TRANSPORT-A (obligation `sctransport`): proved exports in a sorry-free module

Design report: `formalization/reports/SCTRANSPORT-design.md` §13 (statement review, round 1). This
module is **sorry-free**. It holds the proved TRANSPORT-A exports that the provers of the open nodes
may import. They were moved here verbatim (statements unchanged) from `SCTransport.lean`, which
imports the open nodes and so cannot be imported by a node proof file:

* `pc_charge` ([T-PC-CHG], `1 + Σ_A g` is a path cost for every charge with bounded Green potential);
* `resolv_basic'`, `resolv_shift`, `resolv_mulVec_mono`, `maxPrinciple_ret` (resolvent exports),
  now proved from the sorry-free node proofs `resolv_basic_proof` (`SCTransportN_res`) and
  `max_principle_proof` (`SCTransportN_max`) instead of the frozen nodes `resolv_basic`,
  `max_principle` (the statements are identical; checked by `rfl` in `NodeProofCheck.lean`).

All of this is AI work; nothing here is human-reviewed.
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS
namespace SCTransport

open Finset Walks Matrix

/-! ## Path costs (Q1): the charge instance -/

/-- **[T-PC-CHG]** transport.md §2: "Its sum on `A` is a path cost up to addition of one, by
bounded potential and the ordered moment estimate for the remaining path after every live prefix";
G2 §8 item 1: "`1 + Σ_A h` for every charge `h` with `Gh ≤ C`". Any charge family `g ≥ 0` with
`Gg ≤ M` on every graph. Assembled from [CHG], [NBRS], [SETA] (all proved, `SCTransportDefs`). -/
theorem pc_charge {d : ℕ} (hd : 2 ≤ d) (M : ℝ) (g : ChargeFam)
    (hg0 : ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ v, 0 ≤ g V G v)
    (hgM : ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ x, ∑ v, greenFn G d x v * g V G v ≤ M) :
    IsPathCost d (fun V _ _ G _ P => 1 + ∑ v ∈ setA G P, g V G v) := by
  obtain ⟨B₀, hB₀⟩ := green_square_sum.{0} d hd
  set B : ℝ := max B₀ 0 with hBdef
  set Mp : ℝ := max M 0 with hMp
  set M' : ℝ := (1 + ((d : ℝ) + 1) * ((d : ℝ) + Real.sqrt B)) * Mp + 1 with hM'def
  have hMp0 : 0 ≤ Mp := le_max_right _ _
  have hM' : 0 < M' := by positivity
  set c : ℝ := min 1 (1 / (2 * M')) with hc
  have hc0 : 0 < c := lt_min one_pos (by positivity)
  have hc1 : c ≤ 1 := min_le_left _ _
  have hc2 : c ≤ 1 / (2 * M') := min_le_right _ _
  refine isPathCost_of_vert (by omega) (c := c) (C := 3) hc0
    (fun V _ _ G _ hdeg => ⟨fun P => ?_, fun a t => ?_⟩)
  · show 1 ≤ 1 + ∑ v ∈ setA G P, g V G v
    have : 0 ≤ ∑ v ∈ setA G P, g V G v := Finset.sum_nonneg fun v _ => hg0 V G hdeg v
    linarith
  · have hB : ∀ x, ∑ y, greenFn G d x y ^ 2 ≤ B := fun x => (hB₀ V G hdeg x).trans (le_max_left _ _)
    set g1 : V → ℝ := g V G with hg1
    set g' : V → ℝ := fun x => g1 x + ∑ y ∈ G.neighborFinset x, g1 y with hg'
    have hg10 : ∀ v, 0 ≤ g1 v := hg0 V G hdeg
    have hg'0 : ∀ v, 0 ≤ g' v := fun v =>
      add_nonneg (hg10 v) (Finset.sum_nonneg fun y _ => hg10 y)
    have hGg' : ∀ x, ∑ v, greenFn G d x v * g' v ≤ M' := by
      intro x
      have e : ∑ v, greenFn G d x v * g' v = ∑ v, greenFn G d x v * g1 v +
          ∑ v, greenFn G d x v * ∑ y ∈ G.neighborFinset v, g1 y := by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun v _ => by rw [hg']; ring
      have h1 : ∑ v, greenFn G d x v * g1 v ≤ Mp := (hgM V G hdeg x).trans (le_max_left _ _)
      have h2 := green_nbrSum_le (by omega) hdeg hB g1 hg10 x
      have hK0 : 0 ≤ ((d : ℝ) + 1) * ((d : ℝ) + Real.sqrt B) := by positivity
      rw [e, hM'def]
      nlinarith [mul_le_mul_of_nonneg_left h1 hK0]
    have hch := charge_pathCost hd hdeg hM' g' hg'0 hGg' a t
    have hpt : ∀ l ∈ liveSet G a, Real.exp (c * (1 + ∑ v ∈ setA G l.reverse, g1 v)) ≤
        Real.exp c * Real.exp (1 / (2 * M') * pathSum g' l) := by
      intro l hl
      rw [← Real.exp_add, Real.exp_le_exp]
      have hs := setA_sum_le (G := G) g1 hg10 (isSimplePath_reverse_of_live hl).1
      have hrev : pathSum g' l.reverse = pathSum g' l := by
        unfold pathSum; rw [List.map_reverse, List.sum_reverse]
      have hps0 : 0 ≤ pathSum g' l := by
        unfold pathSum
        exact List.sum_nonneg fun y hy => by
          obtain ⟨v, _, rfl⟩ := List.mem_map.1 hy; exact hg'0 v
      have hle : ∑ v ∈ setA G l.reverse, g1 v ≤ pathSum g' l := by
        rw [← hrev]; exact hs
      have h3 : c * ∑ v ∈ setA G l.reverse, g1 v ≤ 1 / (2 * M') * pathSum g' l :=
        (mul_le_mul_of_nonneg_left hle hc0.le).trans
          (mul_le_mul_of_nonneg_right hc2 hps0)
      linarith
    show vertE G d a t (fun l => Real.exp (c * (1 + ∑ v ∈ setA G l.reverse, g1 v))) ≤ _
    refine (vertE_mono_live a t hpt).trans ?_
    rw [vertE_smul (F := fun l => Real.exp (1 / (2 * M') * pathSum g' l))]
    have he : Real.exp c ≤ 3 :=
      (Real.exp_le_exp.2 hc1).trans (Real.exp_one_lt_three).le
    have hn : (0 : ℝ) ≤ Fintype.card V := Nat.cast_nonneg _
    calc Real.exp c * vertE G d a t (fun l => Real.exp (1 / (2 * M') * pathSum g' l))
        ≤ 3 * 2 := mul_le_mul he hch (by
          unfold vertE
          exact Finset.sum_nonneg fun l _ => mul_nonneg (liveWt_nonneg d l) (Real.exp_pos _).le)
          (by norm_num)
      _ ≤ (2 * (Fintype.card V : ℝ) + 2) ^ 3 := by
          have h2 : (2 : ℝ) ≤ 2 * (Fintype.card V : ℝ) + 2 := by linarith
          have := pow_le_pow_left₀ (by norm_num) h2 3
          norm_num at this ⊢; linarith

/-! ## The resolvent: exports -/

/-- **[T-RES]** = [RES] (exported for consumers: nonnegativity, row sums `1/s`, symmetry). -/
theorem resolv_basic' {d : ℕ} (hd : 2 ≤ d) {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hdeg : ∀ v, G.degree v ≤ d + 1) {s : ℝ}
    (hs : 0 < s) :
    (∀ x y, 0 ≤ resolv G d s x y) ∧ (∀ x, ∑ y, resolv G d s x y = 1 / s) ∧
    (∀ x y, resolv G d s x y = resolv G d s y x) := by
  obtain ⟨-, h1, h2, h3, -⟩ := resolv_basic_proof hd G hdeg hs
  exact ⟨h1, h2, h3⟩

/-- **[T-SHIFT]** transport.md §2: "Bounded shifts by neighboring edges in either estimate are
allowed, by `P₀ R_s ≤ (1+s) R_s`." -/
theorem resolv_shift {d : ℕ} (hd : 2 ≤ d) {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hdeg : ∀ v, G.degree v ≤ d + 1) {s : ℝ}
    (hs : 0 < s) (x y : V) :
    (SCGen.holdP0 G d * resolv G d s) x y ≤ (1 + s) * resolv G d s x y := by
  obtain ⟨-, -, -, -, -, hinv, -⟩ := resolv_basic_proof hd G hdeg hs
  have e : SCGen.holdP0 G d * resolv G d s = (1 + s) • resolv G d s - 1 := by
    rw [sub_mul, smul_mul_assoc, one_mul] at hinv
    rw [← hinv]; abel
  rw [e, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  have : (0 : ℝ) ≤ (1 : Matrix V V ℝ) x y := by
    rw [Matrix.one_apply]; split_ifs <;> norm_num
  linarith

lemma resolv_mulVec_mono {d : ℕ} (hd : 2 ≤ d) {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hdeg : ∀ v, G.degree v ≤ d + 1) {s : ℝ}
    (hs : 0 < s) {B A : Finset V} (hBA : B ⊆ A) (x : V) :
    (resolv G d s *ᵥ ind B) x ≤ (resolv G d s *ᵥ ind A) x := by
  obtain ⟨-, h0, -⟩ := resolv_basic_proof hd G hdeg hs
  simp only [Matrix.mulVec, dotProduct]
  refine Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left ?_ (h0 x y)
  unfold ind
  by_cases hy : y ∈ B
  · rw [if_pos hy, if_pos (hBA hy)]
  · rw [if_neg hy]; split_ifs <;> norm_num

/-- **[T-MAXRET]** The maximum principle for retained sources (transport.md §2: "If we retain only
the sources with `t_x ≤ 1/R` then `w_R ≤ C_B/R` by the maximum principle"; cuts §3 retention):
for `B ⊆ A ∖ H_s`, `R_s 1_B ≤ K` everywhere. -/
theorem maxPrinciple_ret {d : ℕ} (hd : 2 ≤ d) {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hdeg : ∀ v, G.degree v ≤ d + 1) {s : ℝ}
    (hs : 0 < s) {K : ℝ} (hK : 0 ≤ K) (A B : Finset V) (hB : B ⊆ A \ Hset G d K s A) :
    ∀ x, (resolv G d s *ᵥ ind B) x ≤ K := by
  refine max_principle_proof hd G hdeg hs B hK fun x hx => ?_
  have hxA : x ∈ A := (Finset.mem_sdiff.1 (hB hx)).1
  have hxH : x ∉ Hset G d K s A := (Finset.mem_sdiff.1 (hB hx)).2
  have hBA : B ⊆ A := fun y hy => (Finset.mem_sdiff.1 (hB hy)).1
  have h1 := resolv_mulVec_mono hd G hdeg hs hBA x
  have h2 : ¬ K < (resolv G d s *ᵥ ind A) x := fun h => hxH (Finset.mem_filter.2 ⟨hxA, h⟩)
  linarith [not_lt.1 h2]

end SCTransport
end CritFPTAS
