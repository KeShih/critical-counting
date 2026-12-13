import CriticalCounting.HardCore.Walk.Bootstrap

/-!
# Completion to a regular graph and the general form of (G1) (Appendix C.1)

Paper, Appendix C.1:

> Complete to a regular graph if necessary: use copies indexed by the `Δ`-cube, with a distinct
> cube direction for each missing slot at a given vertex. A physical simple path is among the
> completed paths, but only physical paths are counted in `G`.

## Contents

* `greenJ_le_of_hom`, `green_le_of_hom`, `sum_green_sq_le_of_hom`: monotonicity of `G_j`, `G`
  and the row bubble under injective adjacency-preserving maps (a physical simple path is a
  completed simple path of the same weight).
* `cube G d`: the `Δ`-cube completion on `V × (Fin Δ → Bool)`, `Δ = d + 1`: copies of `G` (same
  cube label), and at a vertex `v` of degree `deg v` the cube directions `0, …, Δ − deg v − 1`
  join `(v, σ)` to `(v, σ with that coordinate flipped)`.
* `cube_degree`: the completion is `(d + 1)`-regular; `cubeEmb_adj`: `v ↦ (v, 0)` preserves
  adjacency; `card_cube`: it has `2^Δ n` vertices.
* `G1_of_completion`: **(G1) for every graph of maximum degree `≤ d + 1`**, assuming the paper's
  two analytic claims (expected restricted visits and the heat bound) only for its regular
  completion `cube G d`; `G1_of_completion_tail`: the same from the tail form of restricted
  visits.

No deviation from the paper (the log factor becomes `log(2 · 2^Δ n) ≤ (Δ + 1) log(2n)`).
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset Real

namespace CriticalCounting.HardCore.Walk

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ}

/-! ### Monotonicity under injective homomorphisms -/

section Hom

variable {W : Type*} [Fintype W] [DecidableEq W] {H : SimpleGraph W} [DecidableRel H.Adj]
  (φ : V → W) (hφ : Function.Injective φ) (hadj : ∀ {u v}, G.Adj u v → H.Adj (φ u) (φ v))
include hφ hadj

lemma map_mem_spaths {j : ℕ} {x : V} {l : List V} (hl : l ∈ spaths G j x) :
    l.map φ ∈ spaths H j (φ x) := by
  obtain ⟨hlen, hsuf, hnd, hc⟩ := mem_spaths.1 hl
  refine mem_spaths.2 ⟨by simp [hlen], hsuf.map φ, hnd.map hφ, ?_⟩
  rw [List.isChain_map]
  exact hc.imp fun a b h => hadj h

lemma greenJ_eq_card (j : ℕ) (x y : V) :
    greenJ G d j x y =
      ((spaths G j x).filter (fun l => l.head? = some y)).card * ((d : ℝ) ^ j)⁻¹ := by
  rw [greenJ, ← sum_filter, sum_const, nsmul_eq_mul]

omit hφ hadj in
lemma greenJ_eq_card' (j : ℕ) (x y : V) :
    greenJ G d j x y =
      ((spaths G j x).filter (fun l => l.head? = some y)).card * ((d : ℝ) ^ j)⁻¹ := by
  rw [greenJ, ← sum_filter, sum_const, nsmul_eq_mul]

/-- `G_j(x, y) ≤ G'_j(φ x, φ y)`. -/
theorem greenJ_le_of_hom (j : ℕ) (x y : V) :
    greenJ G d j x y ≤ greenJ H d j (φ x) (φ y) := by
  rw [greenJ_eq_card', greenJ_eq_card']
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  norm_cast
  refine card_le_card_of_injOn (List.map φ) ?_ (List.map_injective_iff.2 hφ).injOn
  intro l hl
  rw [coe_filter] at hl ⊢
  refine ⟨map_mem_spaths φ hφ hadj hl.1, ?_⟩
  rw [List.head?_map, hl.2]
  rfl

/-- `G(x, y) ≤ G'(φ x, φ y)`. -/
theorem green_le_of_hom (x y : V) : green G d x y ≤ green H d (φ x) (φ y) := by
  unfold green
  calc ∑ j ∈ range (Fintype.card V), greenJ G d j x y
      ≤ ∑ j ∈ range (Fintype.card V), greenJ H d j (φ x) (φ y) :=
        sum_le_sum fun j _ => greenJ_le_of_hom φ hφ hadj j x y
    _ ≤ ∑ j ∈ range (Fintype.card W), greenJ H d j (φ x) (φ y) :=
        sum_le_sum_of_subset_of_nonneg
          (range_subset_range.2 (Fintype.card_le_of_injective φ hφ))
          fun j _ _ => greenJ_nonneg _ _ _

/-- The row bubble is monotone. -/
theorem sum_green_sq_le_of_hom (x : V) :
    ∑ y, green G d x y ^ 2 ≤ ∑ z, green H d (φ x) z ^ 2 := by
  calc ∑ y, green G d x y ^ 2 ≤ ∑ y, green H d (φ x) (φ y) ^ 2 :=
        sum_le_sum fun y _ => pow_le_pow_left₀ (green_nonneg _ _)
          (green_le_of_hom φ hφ hadj x y) 2
    _ = ∑ z ∈ univ.map ⟨φ, hφ⟩, green H d (φ x) z ^ 2 := by rw [sum_map]; rfl
    _ ≤ ∑ z, green H d (φ x) z ^ 2 :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _

end Hom

/-! ### The cube completion -/

/-- Flip coordinate `i` of a cube label. -/
def flipAt {n : ℕ} (σ : Fin n → Bool) (i : Fin n) : Fin n → Bool :=
  Function.update σ i (!σ i)

lemma flipAt_flipAt {n : ℕ} (σ : Fin n → Bool) (i : Fin n) : flipAt (flipAt σ i) i = σ := by
  funext k
  by_cases hk : k = i
  · subst hk; simp [flipAt]
  · simp [flipAt, Function.update_of_ne hk]

lemma flipAt_ne {n : ℕ} (σ : Fin n → Bool) (i : Fin n) : flipAt σ i ≠ σ := by
  intro h
  have := congrFun h i
  simp [flipAt] at this

lemma flipAt_injective {n : ℕ} (σ : Fin n → Bool) : Function.Injective (flipAt σ) := by
  intro i i' h
  by_contra hne
  have := congrFun h i
  simp [flipAt, Function.update_of_ne hne] at this

variable (G d)

/-- The cube adjacency: copies of `G` with equal labels, and cube edges at missing slots. -/
def cubeAdj (p q : V × (Fin (d + 1) → Bool)) : Prop :=
  (G.Adj p.1 q.1 ∧ p.2 = q.2) ∨
    (p.1 = q.1 ∧ ∃ i : Fin (d + 1 - G.degree p.1),
      q.2 = flipAt p.2 (Fin.castLE (Nat.sub_le _ _) i))

/-- **The `Δ`-cube completion** of `G` (`Δ = d + 1`). -/
def cube : SimpleGraph (V × (Fin (d + 1) → Bool)) where
  Adj := cubeAdj G d
  symm := ⟨by
    rintro ⟨v, σ⟩ ⟨w, τ⟩ h
    rcases h with ⟨h1, h2⟩ | ⟨h1, i, hi⟩
    · exact Or.inl ⟨h1.symm, h2.symm⟩
    · simp only at h1 hi
      subst h1
      refine Or.inr ⟨rfl, i, ?_⟩
      simp only
      rw [hi, flipAt_flipAt]⟩
  loopless := ⟨by
    rintro ⟨v, σ⟩ h
    rcases h with ⟨h1, -⟩ | ⟨-, i, hi⟩
    · exact G.loopless.irrefl v h1
    · exact flipAt_ne σ _ hi.symm⟩

noncomputable instance : DecidableRel (cube G d).Adj := Classical.decRel _

/-- The embedding of `G` as the label-`0` copy. -/
def cubeEmb (v : V) : V × (Fin (d + 1) → Bool) := (v, fun _ => false)

variable {G d}

lemma cubeEmb_injective : Function.Injective (cubeEmb (V := V) d) := fun _ _ h => congrArg Prod.fst h

lemma cubeEmb_adj {u v : V} (h : G.Adj u v) : (cube G d).Adj (cubeEmb d u) (cubeEmb d v) :=
  Or.inl ⟨h, rfl⟩

lemma card_cube : Fintype.card (V × (Fin (d + 1) → Bool)) = Fintype.card V * 2 ^ (d + 1) := by
  simp [Fintype.card_prod]

/-- **The completion is `(d + 1)`-regular.** -/
theorem cube_degree (hdeg : ∀ v, G.degree v ≤ d + 1) (p : V × (Fin (d + 1) → Bool)) :
    (cube G d).degree p = d + 1 := by
  obtain ⟨v, σ⟩ := p
  rw [← (cube G d).card_neighborFinset_eq_degree]
  have hset : (cube G d).neighborFinset (v, σ) =
      (G.neighborFinset v).image (fun w => (w, σ)) ∪
        (univ : Finset (Fin (d + 1 - G.degree v))).image
          (fun i => (v, flipAt σ (Fin.castLE (Nat.sub_le _ _) i))) := by
    ext ⟨w, τ⟩
    rw [SimpleGraph.mem_neighborFinset, mem_union, mem_image, mem_image]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, i, hi⟩)
      · exact Or.inl ⟨w, (G.mem_neighborFinset _ _).2 h1, by simp only at h2; rw [h2]⟩
      · simp only at h1 hi
        subst h1
        exact Or.inr ⟨i, mem_univ _, by rw [hi]⟩
    · rintro (⟨w', hw', hw⟩ | ⟨i, -, hi⟩)
      · simp only [Prod.mk.injEq] at hw
        obtain ⟨rfl, rfl⟩ := hw
        exact Or.inl ⟨(G.mem_neighborFinset _ _).1 hw', rfl⟩
      · simp only [Prod.mk.injEq] at hi
        obtain ⟨rfl, rfl⟩ := hi
        exact Or.inr ⟨rfl, i, rfl⟩
  rw [hset, card_union_of_disjoint]
  · rw [card_image_of_injective _ (fun a b h => congrArg Prod.fst h),
      card_image_of_injective _ (fun a b h => Fin.castLE_injective _
        (flipAt_injective σ (congrArg Prod.snd h))),
      card_univ, Fintype.card_fin, G.card_neighborFinset_eq_degree]
    have := hdeg v
    omega
  · rw [disjoint_left]
    rintro ⟨w, τ⟩ h1 h2
    rw [mem_image] at h1 h2
    obtain ⟨w', hw', hw⟩ := h1
    obtain ⟨i, -, hi⟩ := h2
    simp only [Prod.mk.injEq] at hw hi
    have : G.Adj v w' := (G.mem_neighborFinset _ _).1 hw'
    exact G.ne_of_adj this (hi.1.trans hw.1.symm)

/-- `log(2 · 2^{d+1} n) ≤ (d + 2) log(2n)` for `n ≥ 1`. -/
lemma log_two_mul_cube_le {n : ℕ} (hn : 1 ≤ n) :
    log (2 * ((n * 2 ^ (d + 1) : ℕ) : ℝ)) ≤ ((d : ℝ) + 2) * log (2 * n) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hl2 : log 2 ≤ log (2 * (n : ℝ)) := log_le_log (by norm_num) (by linarith)
  have hl20 : 0 ≤ log 2 := log_nonneg (by norm_num)
  push_cast
  rw [show (2 : ℝ) * (n * 2 ^ (d + 1)) = (2 * n) * 2 ^ (d + 1) by ring,
    log_mul (by positivity) (by positivity), log_pow]
  push_cast
  nlinarith

/-- **(G1) for every graph of maximum degree `≤ d + 1`**, assuming expected restricted visits
and the heat bound for its `(d + 1)`-regular completion `cube G d` (both are the paper's claims
for regular graphs; `cube_degree` shows the completion is regular). -/
theorem G1_of_completion (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) {K C : ℝ} (hK : 0 < K)
    (hC : 0 ≤ C) (hvis : RestrictedVisitsMean (cube G d) d K) (hheat : HeatBound (cube G d) d C) :
    (∀ j x, ∑ y, greenJ G d j x y ≤ ((d : ℝ) + 1) / d) ∧
    (∀ j x y, greenJ G d j x y ≤ g1Const d K C / ((j : ℝ) + 1) ^ 2) ∧
    (∀ x, ∑ y, green G d x y ^ 2 ≤ 2 * K ^ 2 * ((d : ℝ) + 2) * log (2 * Fintype.card V)) := by
  have hreg : ∀ p, (cube G d).degree p ≤ d + 1 := fun p => (cube_degree hdeg p).le
  obtain ⟨_, hpt, hbub⟩ := G1 hd hreg hK hC hvis hheat
  refine ⟨fun j x => sum_greenJ_le hd hdeg j x, ?_, ?_⟩
  · intro j x y
    exact (greenJ_le_of_hom (cubeEmb d) cubeEmb_injective cubeEmb_adj j x y).trans
      (hpt j _ _)
  · intro x
    have hn : 1 ≤ Fintype.card V := Fintype.card_pos_iff.2 ⟨x⟩
    refine (sum_green_sq_le_of_hom (cubeEmb d) cubeEmb_injective cubeEmb_adj x).trans
      ((hbub _).trans ?_)
    rw [card_cube]
    calc 2 * K ^ 2 * log (2 * ((Fintype.card V * 2 ^ (d + 1) : ℕ) : ℝ))
        ≤ 2 * K ^ 2 * (((d : ℝ) + 2) * log (2 * Fintype.card V)) :=
          mul_le_mul_of_nonneg_left (log_two_mul_cube_le hn) (by positivity)
      _ = _ := by ring

/-- **(G1) from the paper's two claims as stated:** the restricted-visits tail
`C e^{−c k²/m}` and the heat bound, both for the regular completion. -/
theorem G1_of_completion_tail (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) {Ct ct C : ℝ}
    (hCt : 0 < Ct) (hct : 0 < ct) (hC : 0 ≤ C)
    (htail : RestrictedVisitsTail (cube G d) d Ct ct) (hheat : HeatBound (cube G d) d C) :
    (∀ j x, ∑ y, greenJ G d j x y ≤ ((d : ℝ) + 1) / d) ∧
    (∀ j x y, greenJ G d j x y ≤ g1Const d (Ct * (1 + 2 / ct)) C / ((j : ℝ) + 1) ^ 2) ∧
    (∀ x, ∑ y, green G d x y ^ 2 ≤
      2 * (Ct * (1 + 2 / ct)) ^ 2 * ((d : ℝ) + 2) * log (2 * Fintype.card V)) :=
  G1_of_completion hd hdeg (by positivity) hC (restrictedVisitsMean_of_tail hCt.le hct htail)
    hheat

end CriticalCounting.HardCore.Walk
