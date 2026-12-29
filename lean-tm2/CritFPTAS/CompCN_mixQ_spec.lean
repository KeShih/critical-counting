import CritFPTAS.CompCSem

/-!
# COMP-C node `mixQ_spec` (proof)

Frozen statement: `CompCNodes.lean` (`CompC.mixQ_spec`), frozen copy
`frozen/compc/CompCNodes.lean`.  Source: compress.md §4.1 (MIX-Q).
The proof follows `I5.exists_dsum` (IntegT5Nodes.lean:162) with `finSigmaFinEquiv` and the
rational weights `sqrtLo |c_i|`.  Restated verbatim below as `CompC.N.mixQ_spec`.
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS.CompC.N

open Finset Matrix
open scoped RealInnerProductSpace
open CritFPTAS.KLA

variable {d : ℕ}

/-- The MIX-Q weight error: `0 ≤ |c| − a² ≤ 2τ` and `σ a² − c = σ(a² − |c|)` for `|c| ≤ 1`. -/
theorem mix_weight {c τ : ℚ} (hc : |c| ≤ 1) (hτ : 0 < τ) :
    |(c : ℝ) - (sgnQ c : ℝ) * ((sqrtLo |c| τ : ℚ) : ℝ) ^ 2| ≤ 2 * τ ∧
      ((sqrtLo |c| τ : ℚ) : ℝ) ^ 2 ≤ |(c : ℝ)| := by
  obtain ⟨h0, h1, h2, h3⟩ := sqrt_bracket (abs_nonneg c) hτ
  set a : ℝ := ((sqrtLo |c| τ : ℚ) : ℝ) with ha
  have ha0 : 0 ≤ a := by rw [ha]; exact_mod_cast h0
  set s : ℝ := √((|c| : ℚ) : ℝ) with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hss : s ^ 2 = |(c : ℝ)| := by
    rw [hs, Real.sq_sqrt (by positivity)]; push_cast; rfl
  have hs1 : s ≤ 1 := by
    rw [hs, Real.sqrt_le_one]; exact_mod_cast hc
  have hsa : s - a ≤ τ := by
    have : ((sqrtHi |c| τ : ℚ) : ℝ) - ((sqrtLo |c| τ : ℚ) : ℝ) = τ := by exact_mod_cast h3
    linarith
  have hle : a ≤ s := h1
  have hd1 : 0 ≤ |(c : ℝ)| - a ^ 2 := by rw [← hss]; nlinarith
  have hd2 : |(c : ℝ)| - a ^ 2 ≤ 2 * τ := by
    rw [← hss]
    have : s ^ 2 - a ^ 2 = (s - a) * (s + a) := by ring
    rw [this]
    have hτ' : (0 : ℝ) < τ := by exact_mod_cast hτ
    nlinarith
  refine ⟨?_, by linarith⟩
  unfold sgnQ
  split_ifs with h
  · have hc0 : (0 : ℝ) ≤ c := by exact_mod_cast h
    rw [abs_of_nonneg hc0] at hd1 hd2
    push_cast
    rw [abs_le]; constructor <;> linarith
  · have hc0 : (c : ℝ) < 0 := by exact_mod_cast not_le.1 h
    rw [abs_of_neg hc0] at hd1 hd2
    push_cast
    rw [abs_le]; constructor <;> linarith

/-- **Node `mixQ_spec`** (verbatim restatement of the frozen node). -/
theorem mixQ_spec {V : Type} [DecidableEq V] (m : MixRepT V d) (hm : m.Admissible)
    (hg : m.gauge ≤ 1) (τ : ℚ) (hτ : 0 < τ) :
    (∀ κ, IsContrQ ((mixQ m τ).A κ)) ∧ ‖ratVec (mixQ m τ).u‖ ≤ 1 ∧ ‖ratVec (mixQ m τ).v‖ ≤ 1 ∧
      ∀ (P : DirectedProblem V d) (𝔗 : PublicTable V d) (t : ℕ) (w : Word d t),
        |m.eval P 𝔗 t w - readFn P 𝔗 (ratVec (mixQ m τ).u) (ratVec (mixQ m τ).v)
          (fun κ => ratOp ((mixQ m τ).A κ)) t w| ≤ 2 * (τ : ℝ) * m.len := by
  set rr : Fin m.len → ℕ := fun i => (m.comp i).r with hrr
  let ι := Σ i, Fin (rr i)
  let e : ι ≃ Fin (∑ i, rr i) := finSigmaFinEquiv
  let B : TKey V d → Matrix ι ι ℚ := fun κ => Matrix.blockDiagonal' fun i => (m.comp i).mat κ
  let a : Fin m.len → ℚ := fun i => sqrtLo |m.coef i| τ
  let xu : ι → ℚ := fun y => a y.1 * (m.comp y.1).u y.2
  let xv : ι → ℚ := fun y => sgnQ (m.coef y.1) * a y.1 * (m.comp y.1).v y.2
  have hA : ∀ κ, (mixQ m τ).A κ = LOT.reM e (B κ) := fun κ => rfl
  have hU : (mixQ m τ).u = LOT.reV e xu := rfl
  have hV : (mixQ m τ).v = LOT.reV e xv := rfl
  have hc1 : ∀ i, |m.coef i| ≤ 1 := fun i =>
    (Finset.single_le_sum (f := fun j => |m.coef j|) (fun j _ => abs_nonneg _)
      (Finset.mem_univ i)).trans hg
  have hsum1 : ∑ i, |((m.coef i : ℚ) : ℝ)| ≤ 1 := by
    have : ((m.gauge : ℚ) : ℝ) ≤ 1 := by exact_mod_cast hg
    simpa [MixRepT.gauge] using this
  have hw := fun i => mix_weight (hc1 i) hτ
  -- the block vectors
  have hbu : ∀ i, I5.blockRes rr i (LOT.ratVecI xu) =
      ((a i : ℚ) : ℝ) • ratVec (m.comp i).u := by
    intro i; ext b; simp [I5.blockRes_apply, LOT.ratVecI_apply, ratVec, xu]
  have hbv : ∀ i, I5.blockRes rr i (LOT.ratVecI xv) =
      (((sgnQ (m.coef i) * a i : ℚ)) : ℝ) • ratVec (m.comp i).v := by
    intro i; ext b; simp [I5.blockRes_apply, LOT.ratVecI_apply, ratVec, xv]
  have hnorm : ∀ x : ι → ℚ, ‖ratVec (LOT.reV e x)‖ = ‖LOT.ratVecI x‖ := by
    intro x
    rw [← I5.norm_pullE e (ratVec (LOT.reV e x)), LOT.pullE_vec]
  refine ⟨fun κ x => ?_, ?_, ?_, fun P 𝔗 t w => ?_⟩
  · -- the block sum is a contraction
    have hB : ∀ y : EuclideanSpace ℝ ι, ‖LOT.ratOpI (B κ) y‖ ≤ ‖y‖ := by
      intro y
      have key : ‖LOT.ratOpI (B κ) y‖ ^ 2 ≤ ‖y‖ ^ 2 := by
        rw [I5.norm_sq_sigma rr, I5.norm_sq_sigma rr]
        refine Finset.sum_le_sum fun i _ => ?_
        have hc := congrArg (fun f : EuclideanSpace ℝ ι →L[ℝ]
            EuclideanSpace ℝ (Fin (m.comp i).r) => f y)
          (I5.blockRes_comm rr (fun i => (m.comp i).mat κ) i)
        simp only [ContinuousLinearMap.comp_apply] at hc
        rw [hc]
        exact pow_le_pow_left₀ (norm_nonneg _) (CPRepT.isContrQ_mat (hm i) κ _) 2
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 key
    have key : ∀ x' : EuclideanSpace ℝ (Fin (∑ i, rr i)),
        ‖ratOp (LOT.reM e (B κ)) x'‖ ≤ ‖x'‖ := by
      intro x'
      have hc := congrArg (fun f : EuclideanSpace ℝ (Fin (∑ i, rr i)) →L[ℝ]
          EuclideanSpace ℝ ι => f x') (LOT.pullE_comm e (B κ))
      simp only [ContinuousLinearMap.comp_apply] at hc
      rw [← I5.norm_pullE e (ratOp (LOT.reM e (B κ)) x'), hc, ← I5.norm_pullE e x']
      exact hB _
    exact key x
  · -- `‖u‖ ≤ 1`
    show ‖ratVec (LOT.reV e xu)‖ ≤ 1
    rw [hnorm]
    have key : ‖LOT.ratVecI xu‖ ^ 2 ≤ 1 ^ 2 := by
      rw [I5.norm_sq_sigma rr, one_pow]
      calc ∑ i, ‖I5.blockRes rr i (LOT.ratVecI xu)‖ ^ 2 ≤ ∑ i, |((m.coef i : ℚ) : ℝ)| :=
            Finset.sum_le_sum fun i _ => by
              rw [hbu i, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
              have h1 : ‖ratVec (m.comp i).u‖ ≤ 1 := (CPRepT.unitData (hm i)).1
              have h2 : ‖ratVec (m.comp i).u‖ ^ 2 ≤ 1 := by
                nlinarith [norm_nonneg (ratVec (m.comp i).u)]
              have h3 := (hw i).2
              nlinarith [abs_nonneg ((m.coef i : ℚ) : ℝ), sq_nonneg (((a i : ℚ) : ℝ))]
        _ ≤ 1 := hsum1
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) zero_le_one two_ne_zero).1 key
  · -- `‖v‖ ≤ 1`
    show ‖ratVec (LOT.reV e xv)‖ ≤ 1
    rw [hnorm]
    have key : ‖LOT.ratVecI xv‖ ^ 2 ≤ 1 ^ 2 := by
      rw [I5.norm_sq_sigma rr, one_pow]
      calc ∑ i, ‖I5.blockRes rr i (LOT.ratVecI xv)‖ ^ 2 ≤ ∑ i, |((m.coef i : ℚ) : ℝ)| :=
            Finset.sum_le_sum fun i _ => by
              rw [hbv i, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
              have h1 : ‖ratVec (m.comp i).v‖ ≤ 1 := (CPRepT.unitData (hm i)).2.1
              have h2 : ‖ratVec (m.comp i).v‖ ^ 2 ≤ 1 := by
                nlinarith [norm_nonneg (ratVec (m.comp i).v)]
              have h3 := (hw i).2
              have hsg : ((sgnQ (m.coef i) : ℚ) : ℝ) ^ 2 = 1 := by
                unfold sgnQ; split_ifs <;> norm_num
              have e1 : (((sgnQ (m.coef i) * a i : ℚ)) : ℝ) ^ 2 = ((a i : ℚ) : ℝ) ^ 2 := by
                push_cast; rw [mul_pow, hsg, one_mul]
              rw [e1]
              nlinarith [abs_nonneg ((m.coef i : ℚ) : ℝ), sq_nonneg (((a i : ℚ) : ℝ))]
        _ ≤ 1 := hsum1
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) zero_le_one two_ne_zero).1 key
  · -- the reading
    have h1 : readFn P 𝔗 (ratVec (mixQ m τ).u) (ratVec (mixQ m τ).v)
        (fun κ => ratOp ((mixQ m τ).A κ)) =
        readFn P 𝔗 (LOT.ratVecI xu) (LOT.ratVecI xv) (fun κ => LOT.ratOpI (B κ)) := by
      exact I5.readFn_intertwine (E := EuclideanSpace ℝ ι)
        (E' := EuclideanSpace ℝ (Fin (∑ i, rr i))) P 𝔗 (LOT.pullE e)
        (M := fun κ => LOT.ratOpI (B κ)) (M' := fun κ => ratOp (LOT.reM e (B κ)))
        (fun κ => LOT.pullE_comm e (B κ)) (LOT.pullE_vec e xu) (LOT.inner_reV e xv)
    have hblk : ∀ i, I5.blockRes rr i
        (tableAgg P 𝔗 (LOT.ratVecI xu) (toTM (fun κ => LOT.ratOpI (B κ)) 𝔗.k) t w) =
        ((a i : ℚ) : ℝ) • tableAgg P 𝔗 (ratVec (m.comp i).u) (toTM (m.comp i).ops 𝔗.k) t w := by
      intro i
      rw [I5.tableAgg_intertwine (E := EuclideanSpace ℝ (Fin (m.comp i).r))
        (E' := EuclideanSpace ℝ ι) P 𝔗 (I5.blockRes rr i)
        (M := toTM (m.comp i).ops 𝔗.k) (M' := toTM (fun κ => LOT.ratOpI (B κ)) 𝔗.k)
        (fun j p c' ℓ o => I5.blockRes_comm rr _ i) (hbu i) t w]
      exact I5.tableAgg_smul P 𝔗 (toTM (m.comp i).ops 𝔗.k) _ (ratVec (m.comp i).u) t w
    have hread : readFn P 𝔗 (LOT.ratVecI xu) (LOT.ratVecI xv) (fun κ => LOT.ratOpI (B κ)) t w =
        ∑ i, ((sgnQ (m.coef i) : ℚ) : ℝ) * ((a i : ℚ) : ℝ) ^ 2 * (m.comp i).eval P 𝔗 t w := by
      show ⟪LOT.ratVecI xv, tableAgg P 𝔗 (LOT.ratVecI xu)
        (toTM (fun κ => LOT.ratOpI (B κ)) 𝔗.k) t w⟫ = _
      rw [I5.inner_sigma rr]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hblk i, hbv i, real_inner_smul_left, real_inner_smul_right]
      push_cast
      show _ = _ * _ * ⟪ratVec (m.comp i).v, tableAgg P 𝔗 (ratVec (m.comp i).u)
        (toTM (m.comp i).ops 𝔗.k) t w⟫
      ring
    rw [h1, hread]
    show |∑ i, ((m.coef i : ℚ) : ℝ) * (m.comp i).eval P 𝔗 t w - _| ≤ _
    rw [← Finset.sum_sub_distrib]
    have hgi : ∀ i, |(m.comp i).eval P 𝔗 t w| ≤ 1 := by
      intro i
      have hU' := CPRepT.unitData (hm i)
      show |⟪ratVec (m.comp i).v, tableAgg P 𝔗 (ratVec (m.comp i).u)
        (toTM (m.comp i).ops 𝔗.k) t w⟫| ≤ 1
      have ha := (tableAgg_norm_le P 𝔗 (u := ratVec (m.comp i).u)
        (M := toTM (m.comp i).ops 𝔗.k)
        (fun j p c ℓ o => hU'.2.2 (j, p, c, ℓ, List.ofFn o)) t w).trans hU'.1
      refine (abs_real_inner_le_norm _ _).trans ?_
      nlinarith [norm_nonneg (ratVec (m.comp i).v), norm_nonneg (tableAgg P 𝔗
        (ratVec (m.comp i).u) (toTM (m.comp i).ops 𝔗.k) t w), hU'.2.1]
    calc |∑ i, (((m.coef i : ℚ) : ℝ) * (m.comp i).eval P 𝔗 t w -
          ((sgnQ (m.coef i) : ℚ) : ℝ) * ((a i : ℚ) : ℝ) ^ 2 * (m.comp i).eval P 𝔗 t w)|
        ≤ ∑ i, |((m.coef i : ℚ) : ℝ) * (m.comp i).eval P 𝔗 t w -
          ((sgnQ (m.coef i) : ℚ) : ℝ) * ((a i : ℚ) : ℝ) ^ 2 * (m.comp i).eval P 𝔗 t w| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin m.len, 2 * (τ : ℝ) := Finset.sum_le_sum fun i _ => by
          have e : ((m.coef i : ℚ) : ℝ) * (m.comp i).eval P 𝔗 t w -
              ((sgnQ (m.coef i) : ℚ) : ℝ) * ((a i : ℚ) : ℝ) ^ 2 * (m.comp i).eval P 𝔗 t w =
              (((m.coef i : ℚ) : ℝ) - ((sgnQ (m.coef i) : ℚ) : ℝ) * ((a i : ℚ) : ℝ) ^ 2) *
                (m.comp i).eval P 𝔗 t w := by ring
          rw [e, abs_mul]
          have h1 := (hw i).1
          have h2 := hgi i
          have h3 : (0 : ℝ) ≤ |((m.coef i : ℚ) : ℝ) - ((sgnQ (m.coef i) : ℚ) : ℝ) *
              ((a i : ℚ) : ℝ) ^ 2| := abs_nonneg _
          nlinarith [abs_nonneg ((m.comp i).eval P 𝔗 t w)]
      _ = 2 * (τ : ℝ) * m.len := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

end CritFPTAS.CompC.N
