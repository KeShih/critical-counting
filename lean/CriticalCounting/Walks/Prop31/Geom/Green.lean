import CriticalCounting.HardCore.Walk.AppendixC

/-!
# Walks paper, Lemma 5.1, the three Green bounds (eq:bubble)

Paper (*Critical Ising and hard-core counting by compressing walks*, §5 "Geometry of simple
paths"):

> We need two facts about the path matrix. [...] All estimates hold on arbitrary induced
> subgraphs. We write `G_I` for a sum over lengths in `I`, and `G(x, A)` for the sum over a list.
>
> **Lemma 5.1.** Put `ℓ = log(2n+2)`. For `r ≥ 1`,
>   `Σ_y G(x,y)² ≲ ℓ,   G_{≥r}(x,y) ≲ ℓ/r,   G G_{≤r} ≲ (r+1) ℓ G`             (eq:bubble)
> entrywise. [...]

and (§4, eq:green) `G_j(x,y) = Σ_{π : x → y simple, |π| = j} d^{-j}`, `G = Σ_{j ≥ 0} G_j`;
"From here on `G` denotes the path matrix of the current graph."

## What is proved (every finite simple graph of maximum degree `≤ d + 1`, `d ≥ 2`)

* `bubble`: `Σ_y G(x,y)² ≤ K_d ℓ` with `K_d = bubbleConst d` (old (G1), `Visits.G1_unconditional`).
* `greenGe_le`: `G_{≥r}(x,y) ≤ H_d / r` (`H_d = ptConst d`), from the old pointwise bound
  `G_j ≤ H_d/(j+1)²`; this is *stronger* than the paper's `ℓ/r`, which is `greenGe_le_ell`
  (`G_{≥r} ≤ (H_d / log 2) ℓ / r`).
* `conv`: `Σ_w G(x,w) G_{≤r}(w,z) ≤ (r+1) K_d ℓ G(x,z)` and the twice-capped form `conv_cap`
  (old (G3), `appendixC_G3`).
* The current graph: `onSet G S` is `G` with only the edges inside the alive set `S` (vertices
  outside `S` become isolated). Its maximum degree is still `≤ d + 1` (`degree_onSet_le`), so all
  bounds hold for it with the same `n = |V|` (`bubble_onSet`, `greenGe_onSet_le`, `conv_onSet`).
  For `x, y ∈ S` its path matrix is the path matrix of the induced subgraph on `S`.
* `greenJ_mono`, `green_mono`, `green_onSet_le`: deleting edges (in particular vertices) can only
  decrease `G_j` and `G` ("dropping earlier restrictions").

## Deviations

* `ℓ = log(2n+2)` with `n = |V|`; the old bounds use `log(2n)`, which is smaller (`log_card_le_ell`).
* Constants are explicit: `K_d = bubbleConst d = 2(3e¹²(1+32(4d+5)))²(d+2)`,
  `H_d = ptConst d = g1Const d (3e¹²(1+32(4d+5))) 242`.
* `G_{≥r}` is the sum over lengths in `[r, n)`; longer simple paths do not exist.
* On `onSet G S` a vertex `x ∉ S` keeps the length-zero path, `G(x,x) = 1`; the paper never
  evaluates the path matrix of the current graph at deleted sites.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset Real

namespace CriticalCounting.Walks.Prop31.Geom

open CriticalCounting.HardCore.Walk CriticalCounting.HardCore.Geometry

/-- `ℓ = log(2n+2)`. -/
def ell (n : ℕ) : ℝ := log (2 * (n : ℝ) + 2)

lemma ell_pos (n : ℕ) : 0 < ell n :=
  log_pos (by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith)

lemma log_two_le_ell (n : ℕ) : log 2 ≤ ell n :=
  log_le_log (by norm_num) (by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith)

/-- The old bounds carry `log(2n)`, which is at most `ℓ`. -/
lemma log_card_le_ell (n : ℕ) : log (2 * (n : ℝ)) ≤ ell n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [Nat.cast_zero, mul_zero, log_zero]; exact (ell_pos 0).le
  · have : (0 : ℝ) < n := by exact_mod_cast hn
    exact log_le_log (by positivity) (by linarith)

/-- The pointwise constant `H_d` of (G1): `G_j(x,y) ≤ H_d/(j+1)²`. -/
def ptConst (d : ℕ) : ℝ :=
  g1Const d (3 * exp 12 * (1 + 2 / (1 / (16 * (4 * (d : ℝ) + 5))))) 242

lemma ptConst_pos (d : ℕ) : 0 < ptConst d := by
  unfold ptConst g1Const; positivity

lemma bubbleConst_pos (d : ℕ) : 0 < bubbleConst d := by
  unfold bubbleConst; positivity

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ}

/-! ### The three bounds -/

/-- **(eq:bubble), first bound**: `Σ_y G(x,y)² ≤ K_d ℓ`. -/
theorem bubble (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) (x : V) :
    ∑ y, green G d x y ^ 2 ≤ bubbleConst d * ell (Fintype.card V) := by
  have h : ∑ y, green G d x y ^ 2 ≤ bubbleConst d * log (2 * (Fintype.card V : ℝ)) :=
    (Visits.G1_unconditional hd hdeg).2.2 x
  exact h.trans (mul_le_mul_of_nonneg_left (log_card_le_ell _) (bubbleConst_pos d).le)

/-- The pointwise bound of (G1): `G_j(x,y) ≤ H_d/(j+1)²`. -/
theorem greenJ_le (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) (j : ℕ) (x y : V) :
    greenJ G d j x y ≤ ptConst d / ((j : ℝ) + 1) ^ 2 :=
  (Visits.G1_unconditional hd hdeg).2.1 j x y

/-- `G_{≥r}(x,y)`: the sum of `G_j(x,y)` over lengths `j ≥ r` (lengths `≥ n` vanish). -/
def greenGe (G : SimpleGraph V) [DecidableRel G.Adj] (d r : ℕ) (x y : V) : ℝ :=
  greenS G d (Ico r (Fintype.card V)) x y

lemma greenGe_nonneg (r : ℕ) (x y : V) : 0 ≤ greenGe G d r x y := greenS_nonneg _ _ _

private lemma sum_inv_sq_le {r : ℕ} (hr : 1 ≤ r) (N : ℕ) :
    ∑ j ∈ Ico r (r + N), (((j : ℝ) + 1) ^ 2)⁻¹ ≤ (r : ℝ)⁻¹ - ((r + N : ℕ) : ℝ)⁻¹ := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show r + (N + 1) = (r + N) + 1 by omega, Finset.sum_Ico_succ_top (by omega)]
    have ha : (1 : ℝ) ≤ ((r + N : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ r + N by omega)
    have key : ((((r + N : ℕ) : ℝ) + 1) ^ 2)⁻¹ ≤
        (((r + N : ℕ) : ℝ))⁻¹ - (((r + N + 1 : ℕ) : ℝ))⁻¹ := by
      push_cast
      set a : ℝ := (r : ℝ) + N
      have ha' : 1 ≤ a := by simpa [a] using ha
      rw [inv_sub_inv (by positivity) (by positivity)]
      rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith

/-- **(eq:bubble), second bound, strong form**: `G_{≥r}(x,y) ≤ H_d / r` for `r ≥ 1`. -/
theorem greenGe_le (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) {r : ℕ} (hr : 1 ≤ r)
    (x y : V) : greenGe G d r x y ≤ ptConst d / r := by
  have hH := ptConst_pos d
  unfold greenGe greenS
  calc ∑ j ∈ Ico r (Fintype.card V), greenJ G d j x y
      ≤ ∑ j ∈ Ico r (Fintype.card V), ptConst d * (((j : ℝ) + 1) ^ 2)⁻¹ :=
        sum_le_sum fun j _ => (greenJ_le hd hdeg j x y).trans_eq (div_eq_mul_inv _ _)
    _ ≤ ∑ j ∈ Ico r (r + Fintype.card V), ptConst d * (((j : ℝ) + 1) ^ 2)⁻¹ :=
        sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico_right (by omega))
          fun _ _ _ => by positivity
    _ = ptConst d * ∑ j ∈ Ico r (r + Fintype.card V), (((j : ℝ) + 1) ^ 2)⁻¹ := by
        rw [mul_sum]
    _ ≤ ptConst d * ((r : ℝ)⁻¹ - ((r + Fintype.card V : ℕ) : ℝ)⁻¹) :=
        mul_le_mul_of_nonneg_left (sum_inv_sq_le hr _) hH.le
    _ ≤ ptConst d * (r : ℝ)⁻¹ :=
        mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) hH.le
    _ = ptConst d / r := (div_eq_mul_inv _ _).symm

/-- **(eq:bubble), second bound, the paper's form**: `G_{≥r}(x,y) ≤ (H_d / log 2) · ℓ / r`. -/
theorem greenGe_le_ell (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) {r : ℕ} (hr : 1 ≤ r)
    (x y : V) :
    greenGe G d r x y ≤ ptConst d / log 2 * ell (Fintype.card V) / r := by
  refine (greenGe_le hd hdeg hr x y).trans ?_
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hl2 : 0 < log 2 := log_pos (by norm_num)
  rw [div_le_div_iff_of_pos_right hr', div_mul_eq_mul_div, le_div_iff₀ hl2]
  exact mul_le_mul_of_nonneg_left (log_two_le_ell _) (ptConst_pos d).le

/-- **(eq:bubble), third bound**: `Σ_w G(x,w) G_{≤r}(w,z) ≤ (r+1) K_d ℓ G(x,z)`. -/
theorem conv (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) (r : ℕ) (x z : V) :
    ∑ w, green G d x w * greenLe G d r w z ≤
      (r + 1) * (bubbleConst d * ell (Fintype.card V)) * green G d x z := by
  refine (appendixC_G3 hd hdeg r x z).1.trans ?_
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity))
    (green_nonneg _ _)
  exact mul_le_mul_of_nonneg_left (log_card_le_ell _) (bubbleConst_pos d).le

/-- The twice-capped convolution: `Σ_w G_{≤r}(x,w) G_{≤r}(w,z) ≤ (r+1) K_d ℓ G_{≤2r}(x,z)`. -/
theorem conv_cap (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) (r : ℕ) (x z : V) :
    ∑ w, greenLe G d r x w * greenLe G d r w z ≤
      (r + 1) * (bubbleConst d * ell (Fintype.card V)) * greenLe G d (2 * r) x z := by
  refine (appendixC_G3 hd hdeg r x z).2.trans ?_
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity))
    (greenS_nonneg _ _ _)
  exact mul_le_mul_of_nonneg_left (log_card_le_ell _) (bubbleConst_pos d).le

/-! ### Monotonicity under deletions -/

/-- Fewer edges, fewer simple paths: `G_j` is monotone in the graph. -/
theorem greenJ_mono {H : SimpleGraph V} [DecidableRel H.Adj]
    (hHG : ∀ x y, H.Adj x y → G.Adj x y) (j : ℕ) (x y : V) :
    greenJ H d j x y ≤ greenJ G d j x y := by
  unfold greenJ
  refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by split_ifs <;> positivity
  intro l hl
  rw [mem_spaths] at hl ⊢
  exact ⟨hl.1, hl.2.1, hl.2.2.1, hl.2.2.2.imp fun a b h => hHG a b h⟩

theorem greenS_mono_graph {H : SimpleGraph V} [DecidableRel H.Adj]
    (hHG : ∀ x y, H.Adj x y → G.Adj x y) (S : Finset ℕ) (x y : V) :
    greenS H d S x y ≤ greenS G d S x y :=
  sum_le_sum fun j _ => greenJ_mono hHG j x y

theorem green_mono {H : SimpleGraph V} [DecidableRel H.Adj]
    (hHG : ∀ x y, H.Adj x y → G.Adj x y) (x y : V) :
    green H d x y ≤ green G d x y :=
  sum_le_sum fun j _ => greenJ_mono hHG j x y

/-! ### The current graph of an alive set -/

variable (G) in
/-- The current graph of the alive set `S`: the edges of `G` with both ends in `S`. -/
def onSet (S : Finset V) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ x ∈ S ∧ y ∈ S
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => G.irrefl h.1⟩

instance onSet.decAdj (S : Finset V) : DecidableRel (onSet G S).Adj := fun x y =>
  inferInstanceAs (Decidable (G.Adj x y ∧ x ∈ S ∧ y ∈ S))

lemma onSet_adj {S : Finset V} {x y : V} :
    (onSet G S).Adj x y ↔ G.Adj x y ∧ x ∈ S ∧ y ∈ S := Iff.rfl

lemma degree_onSet_le (S : Finset V) (v : V) : (onSet G S).degree v ≤ G.degree v := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  refine card_le_card fun w hw => ?_
  rw [SimpleGraph.mem_neighborFinset] at hw ⊢
  exact hw.1

lemma onSet_degree (hdeg : ∀ v, G.degree v ≤ d + 1) (S : Finset V) (v : V) :
    (onSet G S).degree v ≤ d + 1 :=
  (degree_onSet_le S v).trans (hdeg v)

/-- Erasing vertices can only decrease the path matrix. -/
theorem green_onSet_le (S : Finset V) (x y : V) : green (onSet G S) d x y ≤ green G d x y :=
  green_mono (H := onSet G S) (fun _ _ h => h.1) x y

/-- Shrinking the alive set can only decrease the path matrix. -/
theorem green_onSet_anti {S T : Finset V} (hST : S ⊆ T) (x y : V) :
    green (onSet G S) d x y ≤ green (onSet G T) d x y :=
  green_mono (H := onSet G S) (G := onSet G T) (fun _ _ h => ⟨h.1, hST h.2.1, hST h.2.2⟩) x y

theorem bubble_onSet (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) (S : Finset V) (x : V) :
    ∑ y, green (onSet G S) d x y ^ 2 ≤ bubbleConst d * ell (Fintype.card V) :=
  bubble hd (onSet_degree hdeg S) x

theorem greenGe_onSet_le (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) (S : Finset V)
    {r : ℕ} (hr : 1 ≤ r) (x y : V) : greenGe (onSet G S) d r x y ≤ ptConst d / r :=
  greenGe_le hd (onSet_degree hdeg S) hr x y

theorem conv_onSet (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) (S : Finset V) (r : ℕ)
    (x z : V) :
    ∑ w, green (onSet G S) d x w * greenLe (onSet G S) d r w z ≤
      (r + 1) * (bubbleConst d * ell (Fintype.card V)) * green (onSet G S) d x z :=
  conv hd (onSet_degree hdeg S) r x z

end CriticalCounting.Walks.Prop31.Geom
