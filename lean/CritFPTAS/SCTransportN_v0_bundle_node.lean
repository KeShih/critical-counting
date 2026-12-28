import CritFPTAS.SCTransportStmts

/-!
# SC-TRANSPORT-A node [V0] `v0_bundle_node`: proof

`v0_bundle_node_proof hd h_sop_splice h_sop_green : V0Stmt d`, where `V0Stmt d` is the Prop form
of the frozen node `SCTransport.v0_bundle_node` (`SCTransportNodes.lean:197`, sha `bc8fbc2d…`;
identity with the frozen text checked by `rfl` below and in `StmtCheck.lean`). The hypotheses are
exactly the `may_assume` nodes of the plan (report §14): `SPLStmt d` (`[SPL] sop_splice`) and
`SGRStmt d` (`[SGR] sop_green`), both verbatim Prop forms of frozen statements. Imports only the
sorry-free `SCTransportStmts` (hence `SCTransportDefs`, `SCPos0`). AI work, not human-reviewed.

Source, transport.md §2: "take a fixed function `V₀` with `GV₀ ≤ C`, `1/n ≤ V₀ ≤ 1`, dominating
`e` up to constants, such that `G_jV₀ ≤ C(1+j)^5 V₀`. We can include any fixed finite list of
bounded nonnegative charges `h` with `Gh ≤ C`. … In particular `V₀` is comparable across
neighbors."

**Proof.** Write `f = e + 1/n + h ≥ 0`, `S = 𝒮f`, so `V₀ = min(1, S)`; `q = (d+1)/d`.
* `f ≤ S` from the `l = 0` term of `𝒮` (`G_0(x,x) = 1`): gives `1/n ≤ V₀`, `e ≤ C V₀` and
  `h ≤ C V₀` (with `e ≤ C_e` from `SCPos0.pos0_bundle`, `h ≤ C_h`).
* Row sums `Σ_y G_l(x,y) ≤ q` (`v0b_rowSum`: symmetry of `G_l` by path reversal, then a simple
  path is a live prefix, `G_l(y,x) ≤ q S_l(x,y)`, and `Σ_y S_l(x,y) = survLen ≤ 1`). Hence
  `G(1/n) ≤ q` (`l < n`), `Gf ≤ C_e + q + C_h`, and `GV₀ ≤ GS ≤ C_g (C_e + q + C_h)` by [SGR].
* `G_jV₀ ≤ min(G_j1, G_jS) ≤ min(q, C_s(1+j)^5 S) ≤ (q + C_s)(1+j)^5 min(1,S)` by [SPL].
* Neighbours: `G_1(y,x) ≥ 1/d` (the one-edge path), so `V₀(x) ≤ d·G_1V₀(y) ≤ 32 d (q + C_s) V₀(y)`.
* `C = 1 + C_e + C_h⁺ + C_g(C_e + q + C_h⁺) + (q + C_s) + 32 d (q + C_s)`, chosen after `d, C_h`
  and before the graph.

Reused: `SCPos0.pos0_bundle`, `SCPos0.sum_greenLen`, `SCPos0.greenLen_nonneg`,
`Walks.sum_path_eq_sum_live`, `Walks.Ssurv`, `Walks.sum_Ssurv`, `Walks.survLen_le_one`,
`Walks.liveWt`, `Walks.live_ne_nil`, `Walks.mem_liveSet`, `SimpleGraph.Path.reverse`,
`SimpleGraph.Path.singleton`. Adapted (copied with `v0b_` names, because the parallel node files
`SCTransportN_sop_l1` / `SCTransportN_greenLen_le_nbMat` may not be imported in round 1):
`sl1_pow_le_liveWt`, `sl1_greenLen_le_Ssurv`, `gn_greenLen_symm` (itself from
`SCGreen.greenLe_symm`), and the `l = 0` argument of `SCPos0.two_cycleSum_le_posE`.
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS
namespace SCTransport

open Finset Walks

section v0b

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Reversal of paths: `G_l(x,y) = G_l(y,x)` (adapted from `SCGreen.greenLe_symm`). -/
lemma v0b_greenLen_symm (d l : ℕ) (x y : V) : greenLen G d l x y = greenLen G d l y x := by
  unfold greenLen
  rw [Finset.sum_filter, Finset.sum_filter]
  refine Fintype.sum_equiv
    ⟨SimpleGraph.Path.reverse, SimpleGraph.Path.reverse, fun p => by ext1; simp,
      fun p => by ext1; simp⟩ _ _ ?_
  intro p
  simp [SimpleGraph.Path.reverse]

/-- The live-prefix weight bound `d^{-l} ≤ ((d+1)/d) π(l')` for a live prefix with `l + 1`
vertices (adapted from `sl1_pow_le_liveWt`). -/
lemma v0b_pow_le_liveWt {d : ℕ} (hd : 1 ≤ d) (l : ℕ) (l' : List V) (hlen : l'.length = l + 1) :
    ((d : ℝ)⁻¹) ^ l ≤ ((d : ℝ) + 1) / d * liveWt d l' := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  unfold liveWt
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · rw [if_pos (by omega), pow_zero, mul_one, le_div_iff₀ hd0]
    linarith
  · rw [if_neg (by omega)]
    obtain ⟨k, rfl⟩ : ∃ k, l = k + 1 := ⟨l - 1, by omega⟩
    rw [show l'.length - 2 = k by omega]
    have hd1' : ((d : ℝ) + 1) ≠ 0 := by positivity
    have e : ((d : ℝ) + 1) / d * (((d : ℝ) + 1)⁻¹ * ((d : ℝ)⁻¹) ^ k) =
        ((d : ℝ)⁻¹) ^ k * (((d : ℝ) + 1) * ((d : ℝ) + 1)⁻¹) * (d : ℝ)⁻¹ := by ring
    rw [e, mul_inv_cancel₀ hd1', mul_one, pow_succ]

/-- `G_l(x,y) ≤ ((d+1)/d) S_l(y,x)`: a simple path `x → y` of length `l` is a live prefix from
`y` with head `x` and `l + 1` vertices (adapted from `sl1_greenLen_le_Ssurv`). -/
lemma v0b_greenLen_le_Ssurv {d : ℕ} (hd : 1 ≤ d) (l : ℕ) (x y : V) :
    greenLen G d l x y ≤ ((d : ℝ) + 1) / d * Ssurv G d l y x := by
  have e1 : greenLen G d l x y =
      ∑ p : G.Path x y, (fun n : ℕ => if n = l then ((d : ℝ)⁻¹) ^ n else 0) p.1.length := by
    unfold greenLen
    rw [Finset.sum_filter]
  rw [e1, sum_path_eq_sum_live G (fun n : ℕ => if n = l then ((d : ℝ)⁻¹) ^ n else 0) x y]
  unfold Ssurv
  rw [Finset.mul_sum]
  have hset : (liveSet G y).filter (fun l' => l'.length = l + 1 ∧ l'.head? = some x) =
      ((liveSet G y).filter (fun l' => l'.head? = some x)).filter
        (fun l' => l'.length = l + 1) := by
    rw [Finset.filter_filter]
    exact Finset.filter_congr fun _ _ => and_comm
  rw [hset, Finset.sum_filter (s := (liveSet G y).filter (fun l' => l'.head? = some x))
    (fun l' : List V => l'.length = l + 1)]
  refine Finset.sum_le_sum fun l' hl' => ?_
  have hne : l' ≠ [] := live_ne_nil ((mem_liveSet G).1 (Finset.mem_filter.1 hl').1)
  have hpos : 1 ≤ l'.length := List.length_pos_iff.2 hne
  by_cases h1 : l'.length - 1 = l
  · have h2 : l'.length = l + 1 := by omega
    rw [if_pos h1, if_pos h2, h1]
    exact v0b_pow_le_liveWt hd l l' h2
  · have h2 : ¬ l'.length = l + 1 := by omega
    rw [if_neg h1, if_neg h2]

/-- **Row sums of `G_l`**: `Σ_y G_l(x,y) ≤ (d+1)/d` (maximum degree `≤ d + 1`). -/
lemma v0b_rowSum {d : ℕ} (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) (l : ℕ) (x : V) :
    ∑ y, greenLen G d l x y ≤ ((d : ℝ) + 1) / d := by
  calc ∑ y, greenLen G d l x y = ∑ y, greenLen G d l y x :=
        Finset.sum_congr rfl fun y _ => v0b_greenLen_symm G d l x y
    _ ≤ ∑ y, ((d : ℝ) + 1) / d * Ssurv G d l x y :=
        Finset.sum_le_sum fun y _ => v0b_greenLen_le_Ssurv G hd l y x
    _ = ((d : ℝ) + 1) / d * survLen G d x (l + 1) := by
        rw [← Finset.mul_sum, sum_Ssurv (G := G) (d := d) l x]
    _ ≤ ((d : ℝ) + 1) / d * 1 :=
        mul_le_mul_of_nonneg_left (survLen_le_one (G := G) hd hdeg x (l + 1)) (by positivity)
    _ = ((d : ℝ) + 1) / d := mul_one _

/-- `G_0(x,x) = 1` (the trivial path; as in `SCPos0.two_cycleSum_le_posE`). -/
lemma v0b_greenLen_zero_self (d : ℕ) (x : V) : greenLen G d 0 x x = 1 := by
  unfold greenLen
  have : (univ : Finset (G.Path x x)).filter (fun p => p.1.length = 0) =
      {SimpleGraph.Path.nil} := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hp
      exact Subtype.ext
        (SimpleGraph.Walk.eq_nil_iff_nil.2 (SimpleGraph.Walk.length_eq_zero_iff.1 hp))
    · rintro rfl; rfl
  rw [this]; simp

/-- `G_1(x,y) ≥ 1/d` for an edge `x ∼ y` (the one-edge path). -/
lemma v0b_inv_le_greenLen_one (d : ℕ) {x y : V} (hxy : G.Adj x y) :
    (d : ℝ)⁻¹ ≤ greenLen G d 1 x y := by
  unfold greenLen
  have hmem : SimpleGraph.Path.singleton hxy ∈
      (univ : Finset (G.Path x y)).filter (fun p => p.1.length = 1) := by
    simp [SimpleGraph.Path.singleton]
  have := Finset.single_le_sum (f := fun p : G.Path x y => ((d : ℝ)⁻¹) ^ p.1.length)
    (fun p _ => pow_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) _) hmem
  simpa [SimpleGraph.Path.singleton] using this

/-- `𝒮f ≥ 0` for `f ≥ 0`. -/
lemma v0b_Sop_nonneg (d : ℕ) (f : V → ℝ) (hf : ∀ y, 0 ≤ f y) (x : V) : 0 ≤ Sop G d f x :=
  Finset.sum_nonneg fun l _ => mul_nonneg (by positivity)
    (Finset.sum_nonneg fun y _ => mul_nonneg (SCPos0.greenLen_nonneg G d l x y) (hf y))

/-- The `l = 0` term of `𝒮`: `f ≤ 𝒮f` for `f ≥ 0`. -/
lemma v0b_le_Sop (d : ℕ) (f : V → ℝ) (hf : ∀ y, 0 ≤ f y) (x : V) : f x ≤ Sop G d f x := by
  unfold Sop
  have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.2 ⟨x⟩
  have hterm : ∀ l ∈ range (Fintype.card V),
      0 ≤ (((1 : ℝ) + l) ^ 4)⁻¹ * ∑ y, greenLen G d l x y * f y :=
    fun l _ => mul_nonneg (by positivity)
      (Finset.sum_nonneg fun y _ => mul_nonneg (SCPos0.greenLen_nonneg G d l x y) (hf y))
  refine le_trans ?_ (Finset.single_le_sum hterm (Finset.mem_range.2 hpos))
  simp only [Nat.cast_zero, add_zero, one_pow, inv_one, one_mul]
  have h0 := Finset.single_le_sum (f := fun y => greenLen G d 0 x y * f y)
    (fun y _ => mul_nonneg (SCPos0.greenLen_nonneg G d 0 x y) (hf y)) (Finset.mem_univ x)
  rw [v0b_greenLen_zero_self, one_mul] at h0
  exact h0

/-- `a ≤ C min(1,b)` from `a ≤ b`, `a ≤ C`, `1 ≤ C`, `0 ≤ b`. -/
lemma v0b_le_mul_min {a b C : ℝ} (hC : 1 ≤ C) (hb : 0 ≤ b) (hab : a ≤ b) (haC : a ≤ C) :
    a ≤ C * min 1 b := by
  rcases le_total 1 b with h | h
  · rw [min_eq_left h, mul_one]; exact haC
  · rw [min_eq_right h]
    nlinarith [mul_nonneg (sub_nonneg.2 hC) hb]

end v0b

/-- **[V0] The bundle of `V₀`** (frozen node `v0_bundle_node`, `SCTransportNodes.lean:197`), from
the frozen [SPL] `sop_splice` and [SGR] `sop_green`. transport.md §2: "take a fixed function `V₀`
with `GV₀ ≤ C`, `1/n ≤ V₀ ≤ 1`, dominating `e` up to constants, such that `G_jV₀ ≤ C(1+j)^5 V₀`.
… In particular `V₀` is comparable across neighbors." -/
theorem v0_bundle_node_proof {d : ℕ} (hd : 2 ≤ d) (h_sop_splice : SPLStmt d)
    (h_sop_green : SGRStmt d) : V0Stmt d := by
  intro Ch
  obtain ⟨Cs, hCs0, hCs⟩ := h_sop_splice
  obtain ⟨Cg, hCg0, hCg⟩ := h_sop_green
  obtain ⟨Ce, hCe0, hCe⟩ := SCPos0.pos0_bundle hd
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hd1 : 1 ≤ d := by omega
  set q : ℝ := ((d : ℝ) + 1) / d with hq
  have hq1 : 1 ≤ q := by rw [hq, le_div_iff₀ hd0]; linarith
  set Ch' : ℝ := max Ch 0 with hCh'
  have hCh'0 : 0 ≤ Ch' := le_max_right _ _
  have hChCh' : Ch ≤ Ch' := le_max_left _ _
  set C4 : ℝ := q + Cs with hC4
  have hC41 : 1 ≤ C4 := by rw [hC4]; linarith
  have hCgM : 0 ≤ Cg * (Ce + q + Ch') := mul_nonneg hCg0 (by linarith)
  have h32 : 0 ≤ 32 * (d : ℝ) * C4 := by positivity
  refine ⟨1 + Ce + Ch' + Cg * (Ce + q + Ch') + C4 + 32 * d * C4, by linarith, ?_⟩
  intro V _ _ G _ hdeg h hh hGh
  obtain ⟨he, -, hGe, -, -⟩ := hCe V G hdeg
  set f : V → ℝ := fun y => SCPos0.posE G d y + (Fintype.card V : ℝ)⁻¹ + h y with hf
  have hninv : (0 : ℝ) ≤ (Fintype.card V : ℝ)⁻¹ := by positivity
  have hf0 : ∀ y, 0 ≤ f y := fun y => by
    have h1 := (he y).1
    have h2 := (hh y).1
    simp only [hf]; linarith
  have hV0 : ∀ x, V0 G d h x = min 1 (Sop G d f x) := fun x => rfl
  have hS0 : ∀ x, 0 ≤ Sop G d f x := v0b_Sop_nonneg G d f hf0
  have hfS : ∀ x, f x ≤ Sop G d f x := v0b_le_Sop G d f hf0
  have hV00 : ∀ x, 0 ≤ V0 G d h x := fun x => by rw [hV0]; exact le_min zero_le_one (hS0 x)
  have hV01 : ∀ x, V0 G d h x ≤ 1 := fun x => by rw [hV0]; exact min_le_left _ _
  have hV0S : ∀ x, V0 G d h x ≤ Sop G d f x := fun x => by rw [hV0]; exact min_le_right _ _
  -- the `G_j` comparison with the constant `C4 = q + C_s`
  have h4 : ∀ (j : ℕ) (x : V), ∑ y, greenLen G d j x y * V0 G d h y ≤
      C4 * (1 + (j : ℝ)) ^ 5 * V0 G d h x := by
    intro j x
    have hP : 1 ≤ (1 + (j : ℝ)) ^ 5 :=
      one_le_pow₀ (by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)])
    have hA1 : ∑ y, greenLen G d j x y * V0 G d h y ≤ q :=
      le_trans (Finset.sum_le_sum fun y _ =>
        mul_le_of_le_one_right (SCPos0.greenLen_nonneg G d j x y) (hV01 y))
        (by simpa only [mul_one] using v0b_rowSum G hd1 hdeg j x)
    have hA2 : ∑ y, greenLen G d j x y * V0 G d h y ≤ Cs * (1 + (j : ℝ)) ^ 5 * Sop G d f x :=
      le_trans (Finset.sum_le_sum fun y _ =>
        mul_le_mul_of_nonneg_left (hV0S y) (SCPos0.greenLen_nonneg G d j x y))
        (hCs V G hdeg f hf0 j x)
    rw [hV0 x]
    rcases le_total 1 (Sop G d f x) with hs | hs
    · rw [min_eq_left hs, mul_one]
      have : C4 ≤ C4 * (1 + (j : ℝ)) ^ 5 := le_mul_of_one_le_right (by linarith) hP
      linarith
    · rw [min_eq_right hs]
      have : Cs * (1 + (j : ℝ)) ^ 5 * Sop G d f x ≤ C4 * (1 + (j : ℝ)) ^ 5 * Sop G d f x :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by rw [hC4]; linarith) (by positivity)) (hS0 x)
      linarith
  -- `G(1/n) ≤ q`
  have hGn : ∀ x, ∑ y, greenFn G d x y * (Fintype.card V : ℝ)⁻¹ ≤ q := by
    intro x
    have hn : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos_iff.2 ⟨x⟩
    rw [← Finset.sum_mul]
    have hsum : ∑ y, greenFn G d x y ≤ (Fintype.card V : ℝ) * q := by
      calc ∑ y, greenFn G d x y
          = ∑ y, ∑ l ∈ range (Fintype.card V), greenLen G d l x y :=
            Finset.sum_congr rfl fun y _ => (SCPos0.sum_greenLen G d x y).symm
        _ = ∑ l ∈ range (Fintype.card V), ∑ y, greenLen G d l x y := Finset.sum_comm
        _ ≤ ∑ l ∈ range (Fintype.card V), q :=
            Finset.sum_le_sum fun l _ => v0b_rowSum G hd1 hdeg l x
        _ = (Fintype.card V : ℝ) * q := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    calc (∑ y, greenFn G d x y) * (Fintype.card V : ℝ)⁻¹
        ≤ ((Fintype.card V : ℝ) * q) * (Fintype.card V : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_right hsum hninv
      _ = q := by field_simp
  -- `Gf ≤ C_e + q + C_h⁺`
  have hGf : ∀ x, ∑ y, greenFn G d x y * f y ≤ Ce + q + Ch' := by
    intro x
    have e1 : ∑ y, greenFn G d x y * f y = ∑ y, greenFn G d x y * SCPos0.posE G d y +
        ∑ y, greenFn G d x y * (Fintype.card V : ℝ)⁻¹ + ∑ y, greenFn G d x y * h y := by
      simp only [hf, mul_add, Finset.sum_add_distrib]
    rw [e1]
    linarith [hGe x, hGn x, hGh x]
  refine ⟨fun x => ⟨?_, hV01 x⟩, fun x => ⟨?_, ?_⟩, fun x => ?_, fun j x => ?_,
    fun x y hxy => ?_⟩
  · -- `1/n ≤ V₀`
    rw [hV0]
    have hn1 : (1 : ℝ) ≤ Fintype.card V := Nat.one_le_cast.2 (Fintype.card_pos_iff.2 ⟨x⟩)
    refine le_min (inv_le_one_of_one_le₀ hn1) (le_trans ?_ (hfS x))
    have h1 := (he x).1
    have h2 := (hh x).1
    simp only [hf]; linarith
  · -- `e ≤ C V₀`
    rw [hV0]
    refine v0b_le_mul_min (by linarith) (hS0 x) (le_trans ?_ (hfS x)) (by linarith [(he x).2])
    have h2 := (hh x).1
    simp only [hf]; linarith
  · -- `h ≤ C V₀`
    rw [hV0]
    refine v0b_le_mul_min (by linarith) (hS0 x) (le_trans ?_ (hfS x)) (by linarith [(hh x).2])
    have h1 := (he x).1
    simp only [hf]; linarith
  · -- `GV₀ ≤ C`, by [SGR]
    have hG := hCg V G hdeg f hf0 (Ce + q + Ch') hGf x
    have hle : ∑ y, greenFn G d x y * V0 G d h y ≤ ∑ y, greenFn G d x y * Sop G d f y :=
      Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hV0S y) (greenFn_nonneg G d x y)
    linarith
  · -- `G_jV₀ ≤ C(1+j)^5 V₀`
    refine le_trans (h4 j x) (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) (hV00 x))
  · -- neighbour comparison, from `j = 1`
    have h1' : ∑ z, greenLen G d 1 y z * V0 G d h z ≤ 32 * C4 * V0 G d h y := by
      have := h4 1 y
      norm_num at this
      linarith
    have hle : (d : ℝ)⁻¹ * V0 G d h x ≤ ∑ z, greenLen G d 1 y z * V0 G d h z :=
      le_trans (mul_le_mul_of_nonneg_right (v0b_inv_le_greenLen_one G d hxy.symm) (hV00 x))
        (Finset.single_le_sum (f := fun z => greenLen G d 1 y z * V0 G d h z)
          (fun z _ => mul_nonneg (SCPos0.greenLen_nonneg G d 1 y z) (hV00 z)) (Finset.mem_univ x))
    have hx : V0 G d h x ≤ (d : ℝ) * (32 * C4 * V0 G d h y) := by
      calc V0 G d h x = (d : ℝ) * ((d : ℝ)⁻¹ * V0 G d h x) := by
            rw [← mul_assoc, mul_inv_cancel₀ hd0.ne', one_mul]
        _ ≤ (d : ℝ) * (32 * C4 * V0 G d h y) :=
            mul_le_mul_of_nonneg_left (le_trans hle h1') hd0.le
    calc V0 G d h x ≤ (32 * d * C4) * V0 G d h y := by linarith [hx]
      _ ≤ (1 + Ce + Ch' + Cg * (Ce + q + Ch') + C4 + 32 * d * C4) * V0 G d h y :=
          mul_le_mul_of_nonneg_right (by linarith) (hV00 y)

/-- The theorem in the verbatim shape of the frozen `v0_bundle_node` (`SCTransportNodes.lean:197`),
with the two `may_assume` inputs as explicit hypotheses. -/
theorem v0_bundle_node_proof' {d : ℕ} (hd : 2 ≤ d) (h_sop_splice : SPLStmt d)
    (h_sop_green : SGRStmt d) (Ch : ℝ) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ (h : V → ℝ), (∀ x, 0 ≤ h x ∧ h x ≤ Ch) →
        (∀ x, ∑ y, greenFn G d x y * h y ≤ Ch) →
        (∀ x, (Fintype.card V : ℝ)⁻¹ ≤ V0 G d h x ∧ V0 G d h x ≤ 1) ∧
        (∀ x, SCPos0.posE G d x ≤ C * V0 G d h x ∧ h x ≤ C * V0 G d h x) ∧
        (∀ x, ∑ y, greenFn G d x y * V0 G d h y ≤ C) ∧
        (∀ (j : ℕ) (x : V), ∑ y, greenLen G d j x y * V0 G d h y ≤
          C * (1 + (j : ℝ)) ^ 5 * V0 G d h x) ∧
        (∀ x y, G.Adj x y → V0 G d h x ≤ C * V0 G d h y) :=
  v0_bundle_node_proof hd h_sop_splice h_sop_green Ch

/-- Statement check: `V0Stmt d` is the frozen text of `v0_bundle_node` after `(hd : 2 ≤ d)`
(verbatim from `SCTransportNodes.lean:197`, sha `bc8fbc2d…`). -/
example {d : ℕ} : V0Stmt d = ∀ (Ch : ℝ), ∃ C : ℝ, 1 ≤ C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ (h : V → ℝ), (∀ x, 0 ≤ h x ∧ h x ≤ Ch) →
        (∀ x, ∑ y, greenFn G d x y * h y ≤ Ch) →
        (∀ x, (Fintype.card V : ℝ)⁻¹ ≤ V0 G d h x ∧ V0 G d h x ≤ 1) ∧
        (∀ x, SCPos0.posE G d x ≤ C * V0 G d h x ∧ h x ≤ C * V0 G d h x) ∧
        (∀ x, ∑ y, greenFn G d x y * V0 G d h y ≤ C) ∧
        (∀ (j : ℕ) (x : V), ∑ y, greenLen G d j x y * V0 G d h y ≤
          C * (1 + (j : ℝ)) ^ 5 * V0 G d h x) ∧
        (∀ x y, G.Adj x y → V0 G d h x ≤ C * V0 G d h y) := rfl

end SCTransport
end CritFPTAS
