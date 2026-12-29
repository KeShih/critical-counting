import CritFPTAS.engaDefsEng

/-!
# enga node `exInt_gram_rep` (Node E-REP: the vectors `Φ` and `Λ` of Corollary 3)

Frozen statement: `lean/CritFPTAS/EngANodes.lean:44`, theorem `CritFPTAS.EngA.exInt_gram_rep`
(v1); its type is `P_exInt_gram_rep` (`engaDefsEng.lean:70`). Proved here as `N.exInt_gram_rep`
(and, with the verbatim frozen type, as `N.exInt_gram_rep_proof`), with no assumed node.

Source (contact.md §5.3, Corollary 3): "`H_{j,u} = L²(raw continuation law from the dart of u)`.
`Φ_j(p) = live(p)·Π_{i<j}a_i · α_p`, with `α_p(x) = Π_l 1{y_l(x) ∉ E(p)}` … `Λ_{j,u}(x)` is the
product of the internal factors of `x`, its unary weights and `f`, read along `x` from `u`. … Then
`‖Φ‖ ≤ 1`, `|Λ| ≤ 1` and the consistency identity holds … with the **exact** Gram
`⟨Φ_j(p),Φ_j(p')⟩ = w(p)w(p')·Pr_x[x avoids E(p) ∪ E(p')]`." Here `w(p)` is factored out:
`Φ E = α_E`.

## Proof

The space is `EuclideanSpace ℝ (Fin r → Fin L)`, indexed by the raw words `x` of length `r`; put
`κ = √(L^{-r})`.
* `Φ E x = κ · wAv E x`, where `wAv E x = Π_l 1{arr(u_l, x_l) ∉ E}` along the walk `u_0 = u`,
  `u_{l+1} = next u_l x_l` (`0/1`-valued);
* `Λ x = κ · wInt [] x`, where `wInt E x = Π_l 1{arr(u_l,x_l) ∉ E ∪ ers(u_0,x_0) ∪ … ∪
  ers(u_{l−1},x_{l−1})} · wt(j+l, u_l, x_l) · fin(u_r)` (the integrand of `exInt`).

1. `exInt I j r u E = L^{-r} Σ_x wInt E x` (induction on `r`, splitting a word by `Fin.cons`).
2. `wInt (E ++ E') = wAv E · wInt E'` and `wAv (E ++ E') = wAv E · wAv E'`, since
   `hit a (E ++ E') = hit a E || hit a E'`.
3. `avoid I F u r = L^{-r} Σ_x wAv F x`: the forward merged rows are a linear functional
   `ev row g = Σ m · g(state)`; merging and the `flatMap` step turn `ev row_{r+1} g` into
   `ev row_r (T g)` with the backward transfer `T`, so `ev row_r g = T^r g (u)` (`bw`); with
   `g = 1` this is the word sum (the `mrow_sum` pattern of the previous project, run backward).
4. Inner products: `⟪Φ E, Λ⟫ = κ² Σ wAv E · wInt [] = L^{-r} Σ wInt E = exInt` and
   `⟪Φ E, Φ E'⟫ = L^{-r} Σ wAv (E ++ E') = avoid (E ++ E')`.
5. Norms: `|wAv|, |wInt| ≤ 1` (`WtBd`), so `‖·‖² ≤ κ² L^r ≤ 1` (the case `L = 0` is included:
   then `L^r · (L^r)⁻¹ ≤ 1` still holds).

## Reuse

`CriticalCounting.Walks.HardCore.Sample.sum_groupK` (merged rows). Adapted (copied, a few lines
each, to avoid importing `SampleGram`, whose closure brings in `HardCore.Moments`):
`Sample.sum_mergeQ` (as `ev_mergeR`), `Sample.sum_map_flatMap`, `Sample.sum_finRange`, and the
`Hist.sum_snoc` pattern (here `Fin.consEquiv` instead of `Fin.snocEquiv`). Mathlib:
`PiLp.inner_apply`, `PiLp.toLp_apply`, `Real.inner_apply`, `EuclideanSpace.norm_eq`,
`Real.sqrt_le_one`, `Real.mul_self_sqrt`, `Fin.consEquiv`, `Fintype.sum_prod_type`,
`Fintype.card_fun`, `sq_le_one_iff_abs_le_one`.
-/

namespace CritFPTAS.EngA.N

open CritFPTAS.EngA
open CriticalCounting.Walks.HardCore.Sample (groupK sum_groupK)
open scoped RealInnerProductSpace

section ExIntGramRep

variable {U X : Type} [DecidableEq X]

/-! ### Generic sums -/

/-- Splitting a word of length `r + 1` into its first letter and the rest (the `Hist.sum_snoc`
pattern with `Fin.consEquiv`). -/
private theorem sum_cons_word {L r : ℕ} {M : Type*} [AddCommMonoid M]
    (f : (Fin (r + 1) → Fin L) → M) :
    ∑ x, f x = ∑ ℓ : Fin L, ∑ y : Fin r → Fin L, f (Fin.cons ℓ y) := by
  rw [← (Fin.consEquiv fun _ => Fin L).sum_comp, Fintype.sum_prod_type]
  rfl

/-- Adapted from `CriticalCounting.Walks.HardCore.Sample.sum_map_flatMap`. -/
private theorem sum_map_flatMap' {γ δ M : Type*} [AddCommMonoid M] (L : List γ)
    (F : γ → List δ) (h : δ → M) :
    ((L.flatMap F).map h).sum = (L.map fun x => ((F x).map h).sum).sum := by
  induction L with
  | nil => simp
  | cons x L ih => simp [List.flatMap_cons, ih]

/-- Adapted from `CriticalCounting.Walks.HardCore.Sample.sum_finRange`. -/
private theorem sum_finRange' {M : Type*} [AddCommMonoid M] (n : ℕ) (f : Fin n → M) :
    ((List.finRange n).map f).sum = ∑ i, f i := (Fin.sum_univ_def f).symm

/-! ### The crossing test on a union -/

private theorem hit_append (a : Option X) (E E' : List X) :
    hit a (E ++ E') = (hit a E || hit a E') := by
  cases a <;> simp [hit]

private theorem ite_hit_append (a : Option X) (E E' : List X) (w : ℚ) :
    (if hit a (E ++ E') then 0 else w) =
      (if hit a E then 0 else 1) * (if hit a E' then 0 else w) := by
  rw [hit_append]
  cases hit a E <;> cases hit a E' <;> simp

/-! ### Word functions -/

/-- The avoidance indicator `Π_l 1{arr(u_l, x_l) ∉ F}` of a raw word `x` from `u`. -/
private def wAv (I : Inst U X) (F : List X) : (r : ℕ) → U → (Fin r → Fin I.L) → ℚ
  | 0, _, _ => 1
  | r + 1, u, x =>
    (if hit (I.arr u (x 0)) F then 0 else 1) * wAv I F r (I.next u (x 0)) (Fin.tail x)

/-- The integrand of `exInt` on a raw word `x` from `u` at cut `j`. -/
private def wInt (I : Inst U X) : ℕ → (r : ℕ) → U → List X → (Fin r → Fin I.L) → ℚ
  | _, 0, u, _, _ => I.fin u
  | j, r + 1, u, E, x =>
    (if hit (I.arr u (x 0)) E then 0 else I.wt j u (x 0)) *
      wInt I (j + 1) r (I.next u (x 0)) (E ++ I.ers u (x 0)) (Fin.tail x)

private theorem wInt_append (I : Inst U X) :
    ∀ (r j : ℕ) (u : U) (E E' : List X) (x : Fin r → Fin I.L),
      wInt I j r u (E ++ E') x = wAv I E r u x * wInt I j r u E' x
  | 0, j, u, E, E', x => by simp [wInt, wAv]
  | r + 1, j, u, E, E', x => by
    simp only [wInt, wAv]
    rw [List.append_assoc, wInt_append I r, ite_hit_append]
    ring

private theorem wAv_append (I : Inst U X) :
    ∀ (r : ℕ) (u : U) (E E' : List X) (x : Fin r → Fin I.L),
      wAv I (E ++ E') r u x = wAv I E r u x * wAv I E' r u x
  | 0, u, E, E', x => by simp [wAv]
  | r + 1, u, E, E', x => by
    simp only [wAv]
    rw [wAv_append I r, ite_hit_append]
    ring

private theorem wAv_bounds (I : Inst U X) (F : List X) :
    ∀ (r : ℕ) (u : U) (x : Fin r → Fin I.L), 0 ≤ wAv I F r u x ∧ wAv I F r u x ≤ 1
  | 0, u, x => by simp [wAv]
  | r + 1, u, x => by
    obtain ⟨h0, h1⟩ := wAv_bounds I F r (I.next u (x 0)) (Fin.tail x)
    simp only [wAv]
    split_ifs <;> simp [h0, h1]

private theorem wInt_abs_le (I : Inst U X) (hI : WtBd I) :
    ∀ (r j : ℕ) (u : U) (E : List X) (x : Fin r → Fin I.L), |wInt I j r u E x| ≤ 1
  | 0, j, u, E, x => by simpa [wInt] using hI.2 u
  | r + 1, j, u, E, x => by
    simp only [wInt]
    rw [abs_mul]
    have h2 := wInt_abs_le I hI r (j + 1) (I.next u (x 0)) (E ++ I.ers u (x 0)) (Fin.tail x)
    have h1 : |(if hit (I.arr u (x 0)) E then 0 else I.wt j u (x 0))| ≤ 1 := by
      split_ifs
      · simp
      · exact hI.1 j u (x 0)
    calc _ ≤ 1 * 1 := mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1

/-! ### Step 1: `exInt` is the word sum of `wInt` -/

private theorem exInt_eq_wsum (I : Inst U X) :
    ∀ (r j : ℕ) (u : U) (E : List X),
      exInt I j r u E = (∑ x, wInt I j r u E x) / (I.L : ℚ) ^ r
  | 0, j, u, E => by simp [exInt, wInt]
  | r + 1, j, u, E => by
    rw [sum_cons_word]
    simp only [exInt, wInt, Fin.cons_zero, Fin.tail_cons, exInt_eq_wsum I r]
    rw [pow_succ, ← div_div]
    congr 1
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    rw [← Finset.mul_sum, mul_div_assoc]

/-! ### Step 3: the avoidance program is the word sum of `wAv` -/

/-- The linear functional `g ↦ Σ m · g(state)` of a weighted row. -/
private def ev (l : List (U × ℚ)) (g : U → ℚ) : ℚ := (l.map fun p => p.2 * g p.1).sum

/-- Adapted from `CriticalCounting.Walks.HardCore.Sample.sum_mergeQ`. -/
private theorem ev_mergeR [DecidableEq U] (l : List (U × ℚ)) (g : U → ℚ) : ev (mergeR l) g = ev l g := by
  have := sum_groupK l (fun a (x : ℚ) => x * g a)
  unfold ev
  rw [← this, mergeR, List.map_map]
  congr 1
  refine List.map_congr_left fun aL _ => ?_
  simp [List.sum_map_mul_right]

private theorem ev_flatMap {γ : Type} (L : List γ) (F : γ → List (U × ℚ)) (g : U → ℚ) :
    ev (L.flatMap F) g = (L.map fun x => ev (F x) g).sum :=
  sum_map_flatMap' L F _

/-- The backward transfer of one raw step killed on hitting `F`. -/
private def tr (I : Inst U X) (F : List X) (g : U → ℚ) (v : U) : ℚ :=
  (∑ ℓ : Fin I.L, if hit (I.arr v ℓ) F then 0 else g (I.next v ℓ)) / I.L

private theorem ev_avoidMove (I : Inst U X) (F : List X) (p : U × ℚ) (g : U → ℚ) :
    ev (avoidMove I F p) g = p.2 * tr I F g p.1 := by
  unfold ev avoidMove tr
  rw [sum_map_flatMap', sum_finRange', mul_div_assoc', Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  split_ifs
  · simp
  · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    ring

/-- `T^r g` evaluated at a state (backward recursion). -/
private def bw (I : Inst U X) (F : List X) : ℕ → (U → ℚ) → U → ℚ
  | 0, g, v => g v
  | r + 1, g, v =>
    (∑ ℓ : Fin I.L, if hit (I.arr v ℓ) F then 0 else bw I F r g (I.next v ℓ)) / I.L

private theorem bw_succ (I : Inst U X) (F : List X) (g : U → ℚ) :
    ∀ (r : ℕ) (v : U), bw I F (r + 1) g v = bw I F r (tr I F g) v
  | 0, v => rfl
  | r + 1, v => by
    show (∑ ℓ : Fin I.L, if hit (I.arr v ℓ) F then 0 else bw I F (r + 1) g (I.next v ℓ)) / I.L =
      (∑ ℓ : Fin I.L, if hit (I.arr v ℓ) F then 0 else bw I F r (tr I F g) (I.next v ℓ)) / I.L
    simp only [bw_succ I F g r]

private theorem ev_avoidRow [DecidableEq U] (I : Inst U X) (F : List X) (u : U) :
    ∀ (r : ℕ) (g : U → ℚ), ev (avoidRow I F u r) g = bw I F r g u
  | 0, g => by simp [ev, avoidRow, bw]
  | r + 1, g => by
    rw [bw_succ, ← ev_avoidRow I F u r (tr I F g)]
    show ev (avoidStep I F (avoidRow I F u r)) g = _
    rw [avoidStep, ev_mergeR, ev_flatMap]
    simp only [ev_avoidMove]
    rfl

private theorem bw_one (I : Inst U X) (F : List X) :
    ∀ (r : ℕ) (u : U), bw I F r (fun _ => 1) u = (∑ x, wAv I F r u x) / (I.L : ℚ) ^ r
  | 0, u => by simp [bw, wAv]
  | r + 1, u => by
    rw [sum_cons_word]
    simp only [bw, wAv, Fin.cons_zero, Fin.tail_cons, bw_one I F r]
    rw [pow_succ, ← div_div]
    congr 1
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    split_ifs <;> simp

private theorem avoid_eq_wsum [DecidableEq U] (I : Inst U X) (F : List X) (u : U) (r : ℕ) :
    avoid I F u r = (∑ x, wAv I F r u x) / (I.L : ℚ) ^ r := by
  rw [← bw_one, ← ev_avoidRow]
  simp [avoid, ev]

/-! ### Step 5: norms -/

private theorem norm_toLp_le_one {ι : Type} [Fintype ι] (κ : ℝ)
    (hκ : κ * κ * (Fintype.card ι : ℝ) ≤ 1) (f : ι → ℝ) (hf : ∀ i, |f i| ≤ 1) :
    ‖(WithLp.toLp 2 (fun i => κ * f i) : EuclideanSpace ℝ ι)‖ ≤ 1 := by
  rw [EuclideanSpace.norm_eq, Real.sqrt_le_one]
  calc ∑ i, ‖(WithLp.toLp 2 (fun i => κ * f i) : EuclideanSpace ℝ ι) i‖ ^ 2
      ≤ ∑ _i : ι, κ * κ := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [PiLp.toLp_apply, Real.norm_eq_abs, sq_abs]
        have h1 : f i ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one _).2 (hf i)
        have h2 : 0 ≤ κ * κ := mul_self_nonneg κ
        nlinarith
    _ = κ * κ * (Fintype.card ι : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring
    _ ≤ 1 := hκ

end ExIntGramRep

/-- **Node E-REP (Corollary 3, choice of `Φ` and `Λ`).** contact.md §5.3: "`H_{j,u} = L²(raw
continuation law from the dart of u)`. `Φ_j(p) = live(p)·Π_{i<j}a_i · α_p`, with
`α_p(x) = Π_l 1{y_l(x) ∉ E(p)}` … `Λ_{j,u}(x)` is the product of the internal factors of `x`, its
unary weights and `f`, read along `x` from `u`. … Then `‖Φ‖ ≤ 1`, `|Λ| ≤ 1` and the consistency
identity holds … with the **exact** Gram `⟨Φ_j(p),Φ_j(p')⟩ = w(p)w(p')·Pr_x[x avoids
E(p) ∪ E(p')]`." Here `w(p)` is factored out: `Φ E = α_E`. -/
theorem exInt_gram_rep : P_exInt_gram_rep := by
  intro U X _ _ I hI j r u
  set κ : ℝ := Real.sqrt (((I.L : ℝ) ^ r)⁻¹) with hκ
  have hκ2 : κ * κ = ((I.L : ℝ) ^ r)⁻¹ := Real.mul_self_sqrt (by positivity)
  have hκc : κ * κ * (Fintype.card (Fin r → Fin I.L) : ℝ) ≤ 1 := by
    rw [hκ2, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    push_cast
    rcases eq_or_ne ((I.L : ℝ) ^ r) 0 with h | h
    · simp [h]
    · rw [inv_mul_cancel₀ h]
  refine ⟨WithLp.toLp 2 (fun x => κ * (wInt I j r u [] x : ℝ)),
    fun E => WithLp.toLp 2 (fun x => κ * (wAv I E r u x : ℝ)), ?_, ?_, ?_, ?_⟩
  · refine norm_toLp_le_one κ hκc _ fun x => ?_
    exact_mod_cast wInt_abs_le I hI r j u [] x
  · intro E
    refine norm_toLp_le_one κ hκc _ fun x => ?_
    obtain ⟨h0, h1⟩ := wAv_bounds I E r u x
    have h0' : (0 : ℝ) ≤ (wAv I E r u x : ℝ) := by exact_mod_cast h0
    have h1' : (wAv I E r u x : ℝ) ≤ 1 := by exact_mod_cast h1
    rw [abs_le]
    exact ⟨by linarith, h1'⟩
  · intro E
    rw [PiLp.inner_apply]
    simp only [Real.inner_apply]
    have hx : ∀ x : Fin r → Fin I.L,
        (κ * (wAv I E r u x : ℝ)) * (κ * (wInt I j r u [] x : ℝ)) =
          ((I.L : ℝ) ^ r)⁻¹ * (wInt I j r u E x : ℝ) := by
      intro x
      have h := wInt_append I r j u E [] x
      rw [List.append_nil] at h
      rw [h]
      push_cast
      rw [← hκ2]
      ring
    rw [Finset.sum_congr rfl fun x _ => hx x, ← Finset.mul_sum, exInt_eq_wsum]
    push_cast
    rw [div_eq_inv_mul]
  · intro E E'
    rw [PiLp.inner_apply]
    simp only [Real.inner_apply]
    have hx : ∀ x : Fin r → Fin I.L,
        (κ * (wAv I E r u x : ℝ)) * (κ * (wAv I E' r u x : ℝ)) =
          ((I.L : ℝ) ^ r)⁻¹ * (wAv I (E ++ E') r u x : ℝ) := by
      intro x
      rw [wAv_append]
      push_cast
      rw [← hκ2]
      ring
    rw [Finset.sum_congr rfl fun x _ => hx x, ← Finset.mul_sum, avoid_eq_wsum]
    push_cast
    rw [div_eq_inv_mul]

/-- The frozen statement `CritFPTAS.EngA.exInt_gram_rep` (`EngANodes.lean:44`), verbatim. -/
theorem exInt_gram_rep_proof {U X : Type} [DecidableEq U] [DecidableEq X] (I : Inst U X)
    (hI : WtBd I) (j r : ℕ) (u : U) :
    ∃ (Λ : EuclideanSpace ℝ (Fin r → Fin I.L)) (Φ : List X → EuclideanSpace ℝ (Fin r → Fin I.L)),
      ‖Λ‖ ≤ 1 ∧ (∀ E, ‖Φ E‖ ≤ 1) ∧ (∀ E, (exInt I j r u E : ℝ) = ⟪Φ E, Λ⟫) ∧
      ∀ E E', (avoid I (E ++ E') u r : ℝ) = ⟪Φ E, Φ E'⟫ :=
  exInt_gram_rep I hI j r u

end CritFPTAS.EngA.N
