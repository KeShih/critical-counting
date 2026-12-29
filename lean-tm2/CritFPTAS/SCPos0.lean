import CritFPTAS.sngreenFinal

/-!
# POS-0 (obligation `scforest`, small node): the discounted cycle charge `e` of positive §1

Design report: `formalization/reports/SCFOREST-design.md` (§2.2, §5). Source, verbatim
(`proof/positive.md` §1, preamble of (F1)):

> "Take `G, D` from [clocks]. … Put
> `e = 2 Σ_{l≥0} d^{-l} G_l D,  e'(x) = e(x) + Σ_{y∼x} e(y),  a_x = (1+e(x))^{-1},
> r_{xy} = d^{-1} √(a_x a_y)`. By (C1) and splicing, `Ge' ≤ C 1`."

and (`proof/positive.md` §1, proof of (F2)) "`Ge ≤ C 1` even at zero discount".

`G_l(x,z)` is the weight `d^{-l}` summed over simple paths of length `l` (`Walks.greenLen`), `G = Σ_l G_l`
(`Walks.greenFn`), and `D(x)` is the cycle sum `Σ_{C ∋ x} d^{-|C|}` (`cycleSum`, clocks.md line 7).
Simple paths have fewer than `|V|` edges, so `Σ_{l ≥ 0}` is the finite sum over `l < |V|`
(`greenLen_eq_zero_of_card_le`).

## Consumers

* TRANSPORT-A (transport.md line 51, (Q4)): `V₀` must dominate `e`, and the list of charges `h` fed
  to `𝒮` must be "bounded nonnegative charges `h` with `Gh ≤ C`": `0 ≤ e ≤ C`, `Ge ≤ C`.
* POSITIVE (positive.md (F1), (F2), line 75): `e'`, `a`, `r`, and `Ge' ≤ C 1`, `Ge ≤ C 1`.

## Statements (all proved here; no `sorry`)

* `pos0_bundle` (the export): for `d ≥ 2` there is `C` (chosen before the graph) such that on every
  finite simple graph of maximum degree `≤ d + 1`: `0 ≤ e ≤ C`, `2D ≤ e`, `Ge ≤ C`, `0 ≤ e'`,
  `Ge' ≤ C`.
* `green_posE_le`, `green_posE'_le`: the explicit forms with the bubble constant `B` and the
  cycle-potential constant `C_D`: `Ge ≤ 8 B C_D`, `Ge' ≤ (1 + (d+1)(d+√B)) 8 B C_D`.
* `posA_pos`, `posA_le_one`, `one_sub_posA`, `posR_le`: elementary facts on `a` and `r`.

## Reused (exact names)

`Walks.greenFn`, `Walks.greenLen`, `Walks.greenFn_symm`, `Walks.greenFn_nonneg`,
`Walks.greenTail_nonneg`, `Walks.green_square_sum`, `CritFPTAS.cycleSum`,
`CritFPTAS.green_cycle_bound` (WALKS-14), `SCGreen.greenLe`, `SCGreen.splice_green_le` ([GA-SPLICE],
clocks.md line 14 "splicing"), `SCGreen.nbr_green_le` (neighbour comparison).
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS
namespace SCPos0

open Finset Walks SimpleGraph

section defs

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ)

/-- `e(x) = 2 Σ_{l ≥ 0} d^{-l} (G_l D)(x)` (positive.md §1). The terms with `l ≥ |V|` vanish
(`greenLen_eq_zero_of_card_le`). -/
noncomputable def posE (x : V) : ℝ :=
  2 * ∑ l ∈ range (Fintype.card V), ∑ z, ((d : ℝ)⁻¹) ^ l * greenLen G d l x z * cycleSum G d z

/-- `e'(x) = e(x) + Σ_{y ∼ x} e(y)` (positive.md §1). -/
noncomputable def posE' (x : V) : ℝ := posE G d x + ∑ y ∈ univ.filter (G.Adj x), posE G d y

/-- `a_x = (1 + e(x))^{-1}` (positive.md §1). -/
noncomputable def posA (x : V) : ℝ := (1 + posE G d x)⁻¹

/-- `r_{xy} = d^{-1} √(a_x a_y)` (positive.md §1). -/
noncomputable def posR (x y : V) : ℝ := (d : ℝ)⁻¹ * Real.sqrt (posA G d x * posA G d y)

end defs

section basic

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ)

lemma cycleSum_nonneg (v : V) : 0 ≤ cycleSum G d v := by
  unfold cycleSum
  refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun u _ => ?_)
  exact mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) (greenTail_nonneg G d 2 u v)

lemma greenLen_nonneg (l : ℕ) (x y : V) : 0 ≤ greenLen G d l x y :=
  Finset.sum_nonneg fun _ _ => pow_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) _

/-- Simple paths have fewer than `|V|` edges: `G_l = 0` for `l ≥ |V|`. -/
lemma greenLen_eq_zero_of_card_le {l : ℕ} (hl : Fintype.card V ≤ l) (x y : V) :
    greenLen G d l x y = 0 := by
  unfold greenLen
  rw [Finset.filter_false_of_mem fun p _ => by have := p.2.length_lt; omega]
  simp

/-- `Σ_{l < |V|} G_l = G`. -/
lemma sum_greenLen (x y : V) :
    ∑ l ∈ range (Fintype.card V), greenLen G d l x y = greenFn G d x y := by
  unfold greenLen greenFn
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_ite_eq (range (Fintype.card V)) p.1.length]
  rw [if_pos (Finset.mem_range.2 p.2.length_lt)]

/-- `G_l ≤ G_{≤ l}` entrywise. -/
lemma greenLen_le_greenLe (l : ℕ) (x y : V) : greenLen G d l x y ≤ SCGreen.greenLe G d l x y :=
  Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.monotone_filter_right _ fun _ _ hp => le_of_eq hp)
    fun _ _ _ => pow_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) _

lemma posE_nonneg (x : V) : 0 ≤ posE G d x := by
  unfold posE
  refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun l _ => Finset.sum_nonneg fun z _ => ?_)
  exact mul_nonneg (mul_nonneg (pow_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) _)
    (greenLen_nonneg G d l x z)) (cycleSum_nonneg G d z)

lemma posE'_nonneg (x : V) : 0 ≤ posE' G d x :=
  add_nonneg (posE_nonneg G d x) (Finset.sum_nonneg fun y _ => posE_nonneg G d y)

/-- `e ≤ 2 GD` (discount `d^{-l} ≤ 1`). -/
lemma posE_le (hd : 1 ≤ d) (x : V) : posE G d x ≤ 2 * ∑ z, greenFn G d x z * cycleSum G d z := by
  unfold posE
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  have hdi : (d : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hd)
  calc ∑ l ∈ range (Fintype.card V), ∑ z, ((d : ℝ)⁻¹) ^ l * greenLen G d l x z * cycleSum G d z
      ≤ ∑ l ∈ range (Fintype.card V), ∑ z, greenLen G d l x z * cycleSum G d z := by
        refine Finset.sum_le_sum fun l _ => Finset.sum_le_sum fun z _ => ?_
        refine mul_le_mul_of_nonneg_right ?_ (cycleSum_nonneg G d z)
        exact mul_le_of_le_one_left (greenLen_nonneg G d l x z)
          (pow_le_one₀ (inv_nonneg.2 (Nat.cast_nonneg _)) hdi)
    _ = ∑ z, greenFn G d x z * cycleSum G d z := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [← Finset.sum_mul, sum_greenLen]

/-- The `l = 0` term: `2D ≤ e` (`G_0 = I`). -/
lemma two_cycleSum_le_posE (x : V) : 2 * cycleSum G d x ≤ posE G d x := by
  unfold posE
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.2 ⟨x⟩
  have h0 : greenLen G d 0 x x = 1 := by
    unfold greenLen
    have : (univ : Finset (G.Path x x)).filter (fun p => p.1.length = 0) = {Path.nil} := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hp
        exact Subtype.ext (SimpleGraph.Walk.eq_nil_iff_nil.2 (SimpleGraph.Walk.length_eq_zero_iff.1 hp))
      · rintro rfl; rfl
    rw [this]; simp
  have hterm : ((d : ℝ)⁻¹) ^ 0 * greenLen G d 0 x x * cycleSum G d x = cycleSum G d x := by
    rw [h0]; ring
  calc cycleSum G d x = ∑ z ∈ ({x} : Finset V), ((d : ℝ)⁻¹) ^ 0 * greenLen G d 0 x z *
        cycleSum G d z := by rw [Finset.sum_singleton, hterm]
    _ ≤ ∑ z, ((d : ℝ)⁻¹) ^ 0 * greenLen G d 0 x z * cycleSum G d z :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun z _ _ =>
          mul_nonneg (mul_nonneg (by simp) (greenLen_nonneg G d 0 x z)) (cycleSum_nonneg G d z)
    _ ≤ ∑ l ∈ range (Fintype.card V), ∑ z, ((d : ℝ)⁻¹) ^ l * greenLen G d l x z *
        cycleSum G d z := by
        refine Finset.single_le_sum (f := fun l => ∑ z, ((d : ℝ)⁻¹) ^ l * greenLen G d l x z *
          cycleSum G d z) (fun l _ => Finset.sum_nonneg fun z _ => ?_) (Finset.mem_range.2 hpos)
        exact mul_nonneg (mul_nonneg (pow_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) _)
          (greenLen_nonneg G d l x z)) (cycleSum_nonneg G d z)

end basic

/-- `Σ_{l < m} (l+1) 2^{-l} + 2(m+2) 2^{-m} = 4`. -/
lemma sum_succ_half_pow (m : ℕ) :
    ∑ l ∈ range m, ((l : ℝ) + 1) * ((1 : ℝ) / 2) ^ l + 2 * ((m : ℝ) + 2) * ((1 : ℝ) / 2) ^ m = 4 := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [Finset.sum_range_succ]
    have e : 2 * (((m + 1 : ℕ) : ℝ) + 2) * ((1 : ℝ) / 2) ^ (m + 1) =
        ((m : ℝ) + 3) * ((1 : ℝ) / 2) ^ m := by
      rw [pow_succ]; push_cast; ring
    rw [add_assoc, e]
    linarith

/-- `Σ_{l < m} (l+1) d^{-l} ≤ 4` for `d ≥ 2`. -/
lemma sum_succ_inv_pow_le {d : ℕ} (hd : 2 ≤ d) (m : ℕ) :
    ∑ l ∈ range m, ((l : ℝ) + 1) * ((d : ℝ)⁻¹) ^ l ≤ 4 := by
  have hdi : (d : ℝ)⁻¹ ≤ 1 / 2 := by
    rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast hd)
  have h4 := sum_succ_half_pow m
  have hrest : 0 ≤ 2 * ((m : ℝ) + 2) * ((1 : ℝ) / 2) ^ m := by positivity
  calc ∑ l ∈ range m, ((l : ℝ) + 1) * ((d : ℝ)⁻¹) ^ l
      ≤ ∑ l ∈ range m, ((l : ℝ) + 1) * ((1 : ℝ) / 2) ^ l :=
        Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (inv_nonneg.2 (Nat.cast_nonneg _)) hdi l) (by positivity)
    _ ≤ 4 := by linarith

section green

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}

/-- **`Ge ≤ 8 B (GD)`** (positive.md §1 "By (C1) and splicing"; clocks.md line 14
`G G_{≤h} ≤ (h+1) B G`): with `B` a bound on the squared Green rows. -/
theorem green_posE_le (hd : 2 ≤ d) {B : ℝ} (hB : ∀ x, ∑ y, greenFn G d x y ^ 2 ≤ B) (x : V) :
    ∑ y, greenFn G d x y * posE G d y ≤ 8 * B * ∑ z, greenFn G d x z * cycleSum G d z := by
  have hB0 : 0 ≤ B := le_trans (Finset.sum_nonneg fun y _ => sq_nonneg _) (hB x)
  have hsp : ∀ (l : ℕ) (z : V), ∑ y, greenFn G d x y * greenLen G d l y z ≤
      ((l : ℝ) + 1) * B * greenFn G d x z := fun l z =>
    le_trans (Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left
      (greenLen_le_greenLe G d l y z) (greenFn_nonneg G d x y))
      (SCGreen.splice_green_le hB l x z)
  unfold posE
  have e1 : ∑ y, greenFn G d x y * (2 * ∑ l ∈ range (Fintype.card V), ∑ z, ((d : ℝ)⁻¹) ^ l *
        greenLen G d l y z * cycleSum G d z) =
      ∑ l ∈ range (Fintype.card V), ∑ z, 2 * ((d : ℝ)⁻¹) ^ l *
        (∑ y, greenFn G d x y * greenLen G d l y z) * cycleSum G d z := by
    calc ∑ y, greenFn G d x y * (2 * ∑ l ∈ range (Fintype.card V), ∑ z, ((d : ℝ)⁻¹) ^ l *
          greenLen G d l y z * cycleSum G d z)
        = ∑ y, ∑ l ∈ range (Fintype.card V), ∑ z, 2 * ((d : ℝ)⁻¹) ^ l *
            (greenFn G d x y * greenLen G d l y z) * cycleSum G d z := by
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun z _ => by ring
      _ = ∑ l ∈ range (Fintype.card V), ∑ z, ∑ y, 2 * ((d : ℝ)⁻¹) ^ l *
            (greenFn G d x y * greenLen G d l y z) * cycleSum G d z := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun l _ => Finset.sum_comm
      _ = ∑ l ∈ range (Fintype.card V), ∑ z, 2 * ((d : ℝ)⁻¹) ^ l *
            (∑ y, greenFn G d x y * greenLen G d l y z) * cycleSum G d z := by
          refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun z _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul]
  have e2 : ∑ l ∈ range (Fintype.card V), ∑ z, 2 * ((d : ℝ)⁻¹) ^ l *
        (((l : ℝ) + 1) * B * greenFn G d x z) * cycleSum G d z =
      2 * B * (∑ l ∈ range (Fintype.card V), ((l : ℝ) + 1) * ((d : ℝ)⁻¹) ^ l) *
        ∑ z, greenFn G d x z * cycleSum G d z := by
    calc ∑ l ∈ range (Fintype.card V), ∑ z, 2 * ((d : ℝ)⁻¹) ^ l *
          (((l : ℝ) + 1) * B * greenFn G d x z) * cycleSum G d z
        = ∑ l ∈ range (Fintype.card V), (2 * B * (((l : ℝ) + 1) * ((d : ℝ)⁻¹) ^ l)) *
            ∑ z, greenFn G d x z * cycleSum G d z := by
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun z _ => by ring
      _ = (∑ l ∈ range (Fintype.card V), 2 * B * (((l : ℝ) + 1) * ((d : ℝ)⁻¹) ^ l)) *
            ∑ z, greenFn G d x z * cycleSum G d z := by rw [Finset.sum_mul]
      _ = 2 * B * (∑ l ∈ range (Fintype.card V), ((l : ℝ) + 1) * ((d : ℝ)⁻¹) ^ l) *
            ∑ z, greenFn G d x z * cycleSum G d z := by rw [← Finset.mul_sum]
  have hGD0 : 0 ≤ ∑ z, greenFn G d x z * cycleSum G d z :=
    Finset.sum_nonneg fun z _ => mul_nonneg (greenFn_nonneg G d x z) (cycleSum_nonneg G d z)
  rw [e1]
  calc ∑ l ∈ range (Fintype.card V), ∑ z, 2 * ((d : ℝ)⁻¹) ^ l *
          (∑ y, greenFn G d x y * greenLen G d l y z) * cycleSum G d z
      ≤ ∑ l ∈ range (Fintype.card V), ∑ z, 2 * ((d : ℝ)⁻¹) ^ l *
          (((l : ℝ) + 1) * B * greenFn G d x z) * cycleSum G d z := by
        refine Finset.sum_le_sum fun l _ => Finset.sum_le_sum fun z _ => ?_
        refine mul_le_mul_of_nonneg_right ?_ (cycleSum_nonneg G d z)
        exact mul_le_mul_of_nonneg_left (hsp l z) (by positivity)
    _ = 2 * B * (∑ l ∈ range (Fintype.card V), ((l : ℝ) + 1) * ((d : ℝ)⁻¹) ^ l) *
          ∑ z, greenFn G d x z * cycleSum G d z := e2
    _ ≤ 2 * B * 4 * ∑ z, greenFn G d x z * cycleSum G d z := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (sum_succ_inv_pow_le hd _) (by positivity)) hGD0
    _ = 8 * B * ∑ z, greenFn G d x z * cycleSum G d z := by ring

/-- Neighbour comparison summed over the neighbours: `Σ_{y ∼ z} G(x,y) ≤ (d+1)(d+√B) G(x,z)`. -/
lemma sum_nbr_green_le (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) {B : ℝ}
    (hB : ∀ x, ∑ y, greenFn G d x y ^ 2 ≤ B) (x z : V) :
    ∑ y ∈ univ.filter (G.Adj z), greenFn G d x y ≤
      ((d : ℝ) + 1) * (((d : ℝ) + Real.sqrt B) * greenFn G d x z) := by
  have hy : ∀ y ∈ univ.filter (G.Adj z), greenFn G d x y ≤
      ((d : ℝ) + Real.sqrt B) * greenFn G d x z := by
    intro y hy
    have hyz : G.Adj y z := (Finset.mem_filter.1 hy).2.symm
    rw [greenFn_symm G d x y, greenFn_symm G d x z]
    exact SCGreen.nbr_green_le (by omega) hB hyz x
  refine le_trans (Finset.sum_le_sum hy) ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (by positivity) (greenFn_nonneg G d x z))
  have hc : (univ.filter (G.Adj z)).card = G.degree z := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    congr 1; ext y; simp
  rw [hc]; exact_mod_cast hdeg z

/-- **`Ge' ≤ (1 + (d+1)(d+√B)) 8 B (GD)`** (positive.md §1: "By (C1) and splicing, `Ge' ≤ C1`"). -/
theorem green_posE'_le (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) {B : ℝ}
    (hB : ∀ x, ∑ y, greenFn G d x y ^ 2 ≤ B) (x : V) :
    ∑ y, greenFn G d x y * posE' G d y ≤
      (1 + ((d : ℝ) + 1) * ((d : ℝ) + Real.sqrt B)) * (8 * B *
        ∑ z, greenFn G d x z * cycleSum G d z) := by
  have hE := green_posE_le hd hB x
  have hsw : ∑ y, greenFn G d x y * ∑ z ∈ univ.filter (G.Adj y), posE G d z =
      ∑ z, posE G d z * ∑ y ∈ univ.filter (G.Adj z), greenFn G d x y := by
    simp_rw [Finset.mul_sum, Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun y _ => ?_
    by_cases h : G.Adj y z
    · rw [if_pos h, if_pos h.symm]; ring
    · rw [if_neg h, if_neg (fun h' => h h'.symm)]
  have hN : ∑ z, posE G d z * ∑ y ∈ univ.filter (G.Adj z), greenFn G d x y ≤
      ((d : ℝ) + 1) * ((d : ℝ) + Real.sqrt B) * ∑ z, greenFn G d x z * posE G d z := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun z _ => ?_
    have := mul_le_mul_of_nonneg_left (sum_nbr_green_le hd hdeg hB x z) (posE_nonneg G d z)
    linarith
  have hK : 0 ≤ ((d : ℝ) + 1) * ((d : ℝ) + Real.sqrt B) := by positivity
  unfold posE'
  calc ∑ y, greenFn G d x y * (posE G d y + ∑ z ∈ univ.filter (G.Adj y), posE G d z)
      = ∑ y, greenFn G d x y * posE G d y +
          ∑ y, greenFn G d x y * ∑ z ∈ univ.filter (G.Adj y), posE G d z := by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun y _ => by ring
    _ ≤ (8 * B * ∑ z, greenFn G d x z * cycleSum G d z) +
          ((d : ℝ) + 1) * ((d : ℝ) + Real.sqrt B) * (8 * B *
            ∑ z, greenFn G d x z * cycleSum G d z) := by
        rw [hsw]
        exact add_le_add hE (hN.trans (mul_le_mul_of_nonneg_left hE hK))
    _ = (1 + ((d : ℝ) + 1) * ((d : ℝ) + Real.sqrt B)) * (8 * B *
          ∑ z, greenFn G d x z * cycleSum G d z) := by ring

end green

section afacts

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ)

lemma posA_pos (x : V) : 0 < posA G d x := by
  unfold posA; have := posE_nonneg G d x; positivity

lemma posA_le_one (x : V) : posA G d x ≤ 1 := by
  unfold posA
  exact inv_le_one_of_one_le₀ (by linarith [posE_nonneg G d x])

/-- `1 - a_x = e(x) a_x` (positive.md §1, proof of (F2)). -/
lemma one_sub_posA (x : V) : 1 - posA G d x = posE G d x * posA G d x := by
  unfold posA
  have h : (1 + posE G d x) ≠ 0 := by linarith [posE_nonneg G d x]
  field_simp
  ring

lemma posR_nonneg (x y : V) : 0 ≤ posR G d x y :=
  mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) (Real.sqrt_nonneg _)

/-- `r_{xy} ≤ 1/d`. -/
lemma posR_le (x y : V) : posR G d x y ≤ (d : ℝ)⁻¹ := by
  unfold posR
  have h1 : Real.sqrt (posA G d x * posA G d y) ≤ 1 := by
    rw [Real.sqrt_le_one]
    exact mul_le_one₀ (posA_le_one G d x) (posA_pos G d y).le (posA_le_one G d y)
  exact mul_le_of_le_one_right (inv_nonneg.2 (Nat.cast_nonneg _)) h1

end afacts

/-- **POS-0** (positive.md §1 preamble; `SPINCORE-SIMPLIFIED.md` §3.5 item 3, "POS-0 (the charge `e`,
with `Ge′ ≤ C`)"). For `d ≥ 2` there is `C`, chosen before the graph, such that on every finite simple
graph of maximum degree `≤ d + 1` the discounted cycle charge `e = 2 Σ_l d^{-l} G_l D` and
`e' = e + Σ_{y∼·} e(y)` satisfy: `0 ≤ e ≤ C`; `2D ≤ e`; `Ge ≤ C` ("`Ge ≤ C1` even at zero
discount", positive.md (F2)); `0 ≤ e'`; and `Ge' ≤ C` ("By (C1) and splicing, `Ge' ≤ C1`"). -/
theorem pos0_bundle {d : ℕ} (hd : 2 ≤ d) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) →
        (∀ x, 0 ≤ posE G d x ∧ posE G d x ≤ C) ∧
        (∀ x, 2 * cycleSum G d x ≤ posE G d x) ∧
        (∀ x, ∑ y, greenFn G d x y * posE G d y ≤ C) ∧
        (∀ x, 0 ≤ posE' G d x) ∧
        (∀ x, ∑ y, greenFn G d x y * posE' G d y ≤ C) := by
  obtain ⟨B₀, hB₀⟩ := green_square_sum.{0} d hd
  obtain ⟨CD₀, hCD₀⟩ := green_cycle_bound hd
  set B := max B₀ 0 with hBdef
  set CD := max CD₀ 0 with hCDdef
  have hB0 : 0 ≤ B := le_max_right _ _
  have hCD0 : 0 ≤ CD := le_max_right _ _
  set K := (1 + ((d : ℝ) + 1) * ((d : ℝ) + Real.sqrt B)) * (8 * B * CD) with hK
  refine ⟨max (2 * CD) K, le_trans (by positivity) (le_max_left _ _), ?_⟩
  intro V _ _ G _ hdeg
  have hB : ∀ x, ∑ y, greenFn G d x y ^ 2 ≤ B := fun x => (hB₀ V G hdeg x).trans (le_max_left _ _)
  have hGD : ∀ x, ∑ z, greenFn G d x z * cycleSum G d z ≤ CD :=
    fun x => (hCD₀ V G hdeg x).trans (le_max_left _ _)
  have hGD0 : ∀ x, 0 ≤ ∑ z, greenFn G d x z * cycleSum G d z := fun x =>
    Finset.sum_nonneg fun z _ => mul_nonneg (greenFn_nonneg G d x z) (cycleSum_nonneg G d z)
  have h8 : ∀ x, ∑ y, greenFn G d x y * posE G d y ≤ 8 * B * CD := fun x =>
    (green_posE_le hd hB x).trans (mul_le_mul_of_nonneg_left (hGD x) (by positivity))
  have hK1 : 8 * B * CD ≤ K := by
    rw [hK]
    have : (0 : ℝ) ≤ ((d : ℝ) + 1) * ((d : ℝ) + Real.sqrt B) := by positivity
    nlinarith [mul_nonneg hB0 hCD0]
  refine ⟨fun x => ⟨posE_nonneg G d x, ?_⟩, fun x => two_cycleSum_le_posE G d x,
    fun x => ((h8 x).trans hK1).trans (le_max_right _ _), fun x => posE'_nonneg G d x, fun x => ?_⟩
  · exact ((posE_le G d (by omega) x).trans (by linarith [hGD x])).trans (le_max_left _ _)
  · refine le_trans (green_posE'_le hd hdeg hB x) (le_trans ?_ (le_max_right _ _))
    rw [hK]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact mul_le_mul_of_nonneg_left (hGD x) (by positivity)

end SCPos0
end CritFPTAS
