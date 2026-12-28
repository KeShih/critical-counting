import CritFPTAS.citnDefsNodes

/-!
# citn node `layer_ccp` (Node CN-P13: contact.md Proposition 13, the CCP of the output)

Frozen statement: `lean/CritFPTAS/CITNNodes.lean`, theorem `CritFPTAS.CITN.layer_ccp` (v1, frozen
sha256 `f741dcd0…`); its type is `P_layer_ccp` (`citnDefsNodes.lean`, sha256 `450d730b…`).  Proved
here as `N.layer_ccp_proof`, verbatim the frozen statement, assuming no other node (`may_assume`
empty).

Source (contact.md §5.10, Proposition 13): "**[RIGOROUS, operator form].** For every `E` and unit
`M`, `‖Σ_κ Ĉ_{j,κ} ⊗ M_κ‖ ≤ ‖U_j‖‖U_{j−1}‖ + ζ ≤ (1+κ)² + ζ`. Reason:
`Σ_κ U_j^*L_{j,κ}U_{j−1} ⊗ M_κ = (U_j^*⊗1)∘stepF∘(U_{j−1}⊗1)`."  (At the last layer `U_h^*` is
integration against one, of norm `≤ 1`.)

## Proof (bilinear form)

Fix a layer `j < h`, a unit key datum `M` and `z : Fin r → E`.  Write `S = (ks j).toFinset`.
1. `layer_ccp_layerApply_eq`: the entries of `mkObj` of time `j` are exactly the pairs
   `(κ, core j κ)`, `κ ∈ ks j` (`KeysOK`: right time, duplicate-free), so
   `(Λ_j z)_p = Σ_{κ∈S} Σ_q core_j(κ)[p,q] • M_κ z_q`.
2. Split each core into the exact core `X_κ = U_{j+1}^* L_κ U_j` (`exactCore`) and the error
   `core − X_κ`; for any test vector `y`, `B(y,z) = ⟨y, Λ_j z⟩ = B_ex + B_err`.
3. `layer_ccp_err_bound`: `|B_err| ≤ (Σ_κ Σ_{p,q} |core − X|)·‖y‖‖z‖ ≤ ζ‖y‖‖z‖` (`CoreErr`).
4. `layer_ccp_exact_eq`: `B_ex = Σ_w μ_{j+1}(w) Σ_κ L_κ(w) ⟨Y(w), M_κ Z(tail w)⟩` with
   `Y = Σ_p U'_p y_p` (`U' = U_{j+1}`, or `1{p = 0}` at the last layer) and `Z = Σ_q u_{j,q} z_q`.
5. `layer_ccp_exact_bound` (via `layer_ccp_step_bilin`, `layer_ccp_nc_out`): the step weights
   are nonnegative (`layer_ccp_stepK_nonneg`) with `Σ_κ L_κ ≤ 1` (the laws are probabilities and
   each trial tuple produces one key, `layer_ccp_sum_stepK_le_one`), `‖M_κ‖ ≤ 1`,
   Cauchy–Schwarz, the live measure does not grow under `tail` (`layer_ccp_sum_tail_le`, the mass
   identity of `I4.stepF_contr`), and the vector-valued near-contraction `‖U x‖_μ ≤ (1+κ)‖x‖`
   (`layer_ccp_nc_lift`, from `NCAt` by an orthonormal basis of the span, the pattern of
   `I4.sum_norm_sq_matVec_le`) for `U_{j+1}` (or, at the last layer, the column `1{p=0}`, with
   `Σ μ_h ≤ 1` by `layer_ccp_sum_lm_le_one`) and for `U_j`.  Hence `|B_ex| ≤ (1+κ)²‖y‖‖z‖`.
6. Take `y = Λ_j z`: `‖Λ_j z‖² ≤ ((1+κ)²+ζ)‖Λ_j z‖‖z‖`, so `‖Λ_j z‖ ≤ ((1+κ)²+ζ)‖z‖`, and
   `hθ` closes `‖Λ_j z‖² ≤ (1 + 1/(h+1))²‖z‖²`.

## Reuse

Pattern of `CritFPTAS.I4.sum_norm_sq_matVec_le` (IntegT4Tensor: orthonormal basis of the span) and
of `CritFPTAS.I4.stepF_contr` (IntegT4Chain: the `tail` mass identity); root lemmas
`CritFPTAS.I14.sum_word_succ`, `CritFPTAS.I14.mass_add`, `CritFPTAS.I4.card_letter_eq`,
`DirectedProblem.live_of_ext`, `PublicTable.sum_prod_law`, `PublicTable.prod_law_nonneg`
(PublicTableLemmas).  Mathlib: `stdOrthonormalBasis`, `OrthonormalBasis.sum_sq_inner_right`,
`FiniteDimensional.span_of_finite`, `Finset.sum_ite_eq`, `List.sum_toFinset`, `List.toFinset_range`,
`List.sum_flatten`, `Fin.sum_univ_fun_getElem`, `Real.sum_mul_le_sqrt_mul_sqrt`,
`abs_real_inner_le_norm`, `ContinuousLinearMap.le_of_opNorm_le`.
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS.CITN.N

open CritFPTAS CritFPTAS.CITN
open Finset
open scoped RealInnerProductSpace

section LayerCCPProof

/-- **Vector-valued near-contraction**: a scalar bound `‖U x‖²_μ ≤ C‖x‖²` for the columns `u_k`
lifts to vectors `y_k` of any real inner-product space (orthonormal basis of the span of the `y_k`;
the pattern of `I4.sum_norm_sq_matVec_le`). -/
theorem layer_ccp_nc_lift {ι : Type*} [Fintype ι] (μ : ι → ℝ) {r : ℕ} (u : Fin r → ι → ℝ)
    (C : ℝ) (hNC : ∀ x : Fin r → ℝ, ∑ w, μ w * (∑ k, x k * u k w) ^ 2 ≤ C * ∑ k, x k ^ 2)
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] (y : Fin r → F) :
    ∑ w, μ w * ‖∑ k, u k w • y k‖ ^ 2 ≤ C * ∑ k, ‖y k‖ ^ 2 := by
  set W : Submodule ℝ F := Submodule.span ℝ (Set.range y) with hW
  have : FiniteDimensional ℝ W := FiniteDimensional.span_of_finite ℝ (Set.finite_range y)
  let b := stdOrthonormalBasis ℝ W
  have hmem : ∀ k, y k ∈ W := fun k => Submodule.subset_span ⟨k, rfl⟩
  have key : ∀ x ∈ W, ‖x‖ ^ 2 = ∑ i, ⟪(b i : F), x⟫ ^ 2 := by
    intro x hx
    have := b.sum_sq_inner_right ⟨x, hx⟩
    rw [Submodule.coe_norm] at this
    rw [← this]
    rfl
  have hz : ∀ w, ∑ k, u k w • y k ∈ W := fun w =>
    Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (hmem k)
  have e1 : ∀ w, μ w * ‖∑ k, u k w • y k‖ ^ 2 =
      ∑ i, μ w * (∑ k, ⟪(b i : F), y k⟫ * u k w) ^ 2 := by
    intro w
    rw [key _ (hz w), Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_sum]
    congr 2
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [real_inner_smul_right, mul_comm]
  calc ∑ w, μ w * ‖∑ k, u k w • y k‖ ^ 2
      = ∑ i, ∑ w, μ w * (∑ k, ⟪(b i : F), y k⟫ * u k w) ^ 2 := by
        rw [Finset.sum_congr rfl fun w _ => e1 w]
        exact Finset.sum_comm
    _ ≤ ∑ i, C * ∑ k, ⟪(b i : F), y k⟫ ^ 2 := Finset.sum_le_sum fun i _ => hNC _
    _ = C * ∑ k, ‖y k‖ ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        congr 1
        exact Finset.sum_congr rfl fun k _ => (key _ (hmem k)).symm

variable {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}

open Classical in
theorem layer_ccp_lm_nonneg (P : DirectedProblem V d) {s : ℕ} (w : Word d s) : 0 ≤ lm P w := by
  unfold lm
  split_ifs
  · unfold mass; positivity
  · exact le_rfl

open Classical in
/-- **The live measure does not grow under `tail`** (the mass identity of `I4.stepF_contr`):
`Σ_{|w|=t+1} μ_{t+1}(w) g(tail w) ≤ Σ_{|p|=t} μ_t(p) g(p)` for `g ≥ 0`. -/
theorem layer_ccp_sum_tail_le (hd : 1 ≤ d) (P : DirectedProblem V d) {t : ℕ} (g : Word d t → ℝ)
    (hg : ∀ p, 0 ≤ g p) :
    ∑ w : Word d (t + 1), lm P w * g (Fin.tail w) ≤ ∑ p : Word d t, lm P p * g p := by
  rw [I14.sum_word_succ]
  have hm : 0 ≤ mass d (t + 1) := by unfold mass; positivity
  have hmass : (Fintype.card (Letter d) : ℝ) * mass d (t + 1) = mass d t := by
    have h0 : ((d.factorial * d : ℕ) : ℝ) ≠ 0 := by
      have : 0 < d.factorial * d := Nat.mul_pos (Nat.factorial_pos d) hd
      exact_mod_cast this.ne'
    have h1 : mass d 1 = ((d.factorial * d : ℕ) : ℝ)⁻¹ := by simp [mass]
    rw [I4.card_letter_eq, I14.mass_add, h1]
    field_simp
  calc ∑ ℓ : Letter d, ∑ p : Word d t, lm P (Fin.cons ℓ p : Word d (t + 1)) *
          g (Fin.tail (Fin.cons ℓ p : Word d (t + 1)))
      ≤ ∑ _ℓ : Letter d, ∑ p : Word d t, (if P.live p then mass d (t + 1) else 0) * g p := by
        refine Finset.sum_le_sum fun ℓ _ => Finset.sum_le_sum fun p _ => ?_
        rw [Fin.tail_cons]
        unfold lm
        by_cases hl : P.live (Fin.cons ℓ p : Word d (t + 1))
        · rw [if_pos hl, if_pos (P.live_of_ext p ℓ hl)]
        · rw [if_neg hl, zero_mul]
          split_ifs
          · exact mul_nonneg hm (hg p)
          · simp
    _ = ∑ p : Word d t, lm P p * g p := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        unfold lm
        split_ifs
        · rw [← mul_assoc, hmass]
        · simp

open Classical in
/-- The live measure has total mass `≤ 1`. -/
theorem layer_ccp_sum_lm_le_one (hd : 1 ≤ d) (P : DirectedProblem V d) :
    ∀ s : ℕ, ∑ w : Word d s, lm P w ≤ 1
  | 0 => by
    rw [Fintype.sum_unique]
    unfold lm
    split_ifs
    · simp [mass]
    · exact zero_le_one
  | s + 1 => by
    have := layer_ccp_sum_tail_le hd P (t := s) (fun _ => 1) (fun _ => zero_le_one)
    simp only [mul_one] at this
    exact this.trans (layer_ccp_sum_lm_le_one hd P s)

/-- The scalar step weights are nonnegative. -/
theorem layer_ccp_stepK_nonneg (P : DirectedProblem V d) (𝔗 : PublicTable V d) (a : TKey V d)
    {t : ℕ} (p : Word d t) (ℓ : Letter d) : 0 ≤ stepK P 𝔗 a p ℓ := by
  unfold stepK
  split
  · refine Finset.sum_nonneg fun T _ => ?_
    split_ifs
    · exact PublicTable.prod_law_nonneg 𝔗 _ _ _ _ _
    · exact le_rfl
  · exact le_rfl

/-- **The step weights of distinct keys sum to at most one** (each trial tuple produces one key;
the laws are probabilities). -/
theorem layer_ccp_sum_stepK_le_one (P : DirectedProblem V d) (𝔗 : PublicTable V d)
    (S : Finset (TKey V d)) {t : ℕ} (p : Word d t) (ℓ : Letter d) :
    ∑ a ∈ S, stepK P 𝔗 a p ℓ ≤ 1 := by
  rcases hr : P.run p with _ | st
  · simp [stepK, hr]
  · simp only [stepK, hr]
    rw [Finset.sum_comm]
    have hprod : ∀ T : Fin 𝔗.k → List V,
        0 ≤ ∏ i, (𝔗.law i t st.pred st.cur ℓ (T i) : ℝ) :=
      PublicTable.prod_law_nonneg 𝔗 t st.pred st.cur ℓ
    calc ∑ T ∈ Fintype.piFinset (fun i => 𝔗.supp i t st.pred st.cur ℓ), ∑ a ∈ S,
          (if ((t, st.pred, st.cur, ℓ, List.ofFn (P.report p T)) : TKey V d) = a then
            ∏ i, (𝔗.law i t st.pred st.cur ℓ (T i) : ℝ) else 0)
        = ∑ T ∈ Fintype.piFinset (fun i => 𝔗.supp i t st.pred st.cur ℓ),
          (if ((t, st.pred, st.cur, ℓ, List.ofFn (P.report p T)) : TKey V d) ∈ S then
            ∏ i, (𝔗.law i t st.pred st.cur ℓ (T i) : ℝ) else 0) :=
          Finset.sum_congr rfl fun T _ => Finset.sum_ite_eq S _ _
      _ ≤ ∑ T ∈ Fintype.piFinset (fun i => 𝔗.supp i t st.pred st.cur ℓ),
          ∏ i, (𝔗.law i t st.pred st.cur ℓ (T i) : ℝ) := by
          refine Finset.sum_le_sum fun T _ => ?_
          split_ifs
          · exact le_rfl
          · exact hprod T
      _ = 1 := PublicTable.sum_prod_law 𝔗 t st.pred st.cur ℓ

/-- **The layer map of `mkObj` at a layer `j < h`**: the sum over the keys of time `j`. -/
theorem layer_ccp_layerApply_eq (P : DirectedProblem V d) (𝔗 : PublicTable V d) (h r : ℕ)
    (ks : ℕ → List (TKey V d)) (core : ℕ → TKey V d → Matrix (Fin r) (Fin r) ℚ)
    (hK : KeysOK P 𝔗 ks h) {j : ℕ} (hj : j < h) {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (M : TKey V d → E →L[ℝ] E) (z : Fin r → E) (p : Fin r) :
    (mkObj r h ks core).layerApply j M z p =
      ∑ a ∈ (ks j).toFinset, ∑ q, ((core j a p q : ℚ) : ℝ) • M a (z q) := by
  let G : TKey V d × Matrix (Fin r) (Fin r) ℚ → E := fun e =>
    ∑ q, (if e.1.1 = j then e.2.map (fun x : ℚ => (x : ℝ)) else 0 : Matrix (Fin r) (Fin r) ℝ) p q •
      M e.1 (z q)
  have e1 : (mkObj r h ks core).layerApply j M z p =
      (((List.range h).flatMap fun t => (ks t).map fun a => (a, core t a)).map G).sum := by
    rw [← Fin.sum_univ_fun_getElem]
    rfl
  have e2 : ∀ t < h, ((ks t).map fun a => G (a, core t a)).sum =
      if t = j then ∑ a ∈ (ks j).toFinset, ∑ q, ((core j a p q : ℚ) : ℝ) • M a (z q) else 0 := by
    intro t ht
    split_ifs with htj
    · subst htj
      rw [← List.sum_toFinset _ (hK t ht).1]
      refine Finset.sum_congr rfl fun a ha => ?_
      have ha1 : a.1 = t := (hK t ht).2.1 a (List.mem_toFinset.1 ha)
      simp [G, ha1, Matrix.map_apply]
    · apply List.sum_eq_zero
      intro x hx
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
      have ha1 : a.1 = t := (hK t ht).2.1 a ha
      simp [G, ha1, htj]
  have e3 : (((List.range h).flatMap fun t => (ks t).map fun a => (a, core t a)).map G).sum =
      ((List.range h).map fun t => ((ks t).map fun a => G (a, core t a)).sum).sum := by
    simp only [List.flatMap_def, List.map_flatten, List.sum_flatten, List.map_map,
      Function.comp_def]
  rw [e1, e3, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range,
    Finset.sum_congr rfl (fun t ht => e2 t (Finset.mem_range.1 ht)), Finset.sum_ite_eq',
    if_pos (Finset.mem_range.2 hj)]

/-- Reordering a fourfold finite sum. -/
theorem layer_ccp_reorder {α β γ δ : Type*} [Fintype α] [Fintype γ] [Fintype δ] (s : Finset β)
    (f : α → β → γ → δ → ℝ) :
    ∑ p, ∑ a ∈ s, ∑ q, ∑ w, f p a q w = ∑ w, ∑ a ∈ s, ∑ p, ∑ q, f p a q w := by
  calc ∑ p, ∑ a ∈ s, ∑ q, ∑ w, f p a q w = ∑ p, ∑ a ∈ s, ∑ w, ∑ q, f p a q w :=
        Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ p, ∑ w, ∑ a ∈ s, ∑ q, f p a q w := Finset.sum_congr rfl fun p _ => Finset.sum_comm
    _ = ∑ w, ∑ p, ∑ a ∈ s, ∑ q, f p a q w := Finset.sum_comm
    _ = ∑ w, ∑ a ∈ s, ∑ p, ∑ q, f p a q w := Finset.sum_congr rfl fun w _ => Finset.sum_comm

/-- **The exact part as `(U'^* ⊗ 1) ∘ stepF ∘ (U ⊗ 1)`**, tested against `y`:
`Σ_{p,κ,q} X_κ[p,q] ⟨y_p, M_κ z_q⟫ = Σ_w μ(w) Σ_κ L_κ(w) ⟨Σ_p U'_p(w) y_p, M_κ Σ_q u_q(tail w) z_q⟫`. -/
theorem layer_ccp_exact_eq (P : DirectedProblem V d) (𝔗 : PublicTable V d) (h r : ℕ)
    (u : (j : ℕ) → Fin r → Word d j → ℝ) (j : ℕ) (S : Finset (TKey V d))
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (M : TKey V d → E →L[ℝ] E)
    (y z : Fin r → E) :
    ∑ p, ∑ a ∈ S, ∑ q, exactCore P 𝔗 h r u j a p q * ⟪y p, M a (z q)⟫ =
      ∑ w : Word d (j + 1), lm P w * ∑ a ∈ S, stepK P 𝔗 a (Fin.tail w) (w 0) *
        ⟪∑ p, (if j + 1 < h then u (j + 1) p w else if p.val = 0 then 1 else 0) • y p,
          M a (∑ q, u j q (Fin.tail w) • z q)⟫ := by
  have hexp : ∀ (a : TKey V d) (w : Word d (j + 1)),
      ⟪∑ p, (if j + 1 < h then u (j + 1) p w else if p.val = 0 then 1 else 0) • y p,
        M a (∑ q, u j q (Fin.tail w) • z q)⟫ =
      ∑ p, ∑ q, (if j + 1 < h then u (j + 1) p w else if p.val = 0 then 1 else 0) *
        (u j q (Fin.tail w) * ⟪y p, M a (z q)⟫) := by
    intro a w
    simp only [map_sum, map_smul, sum_inner, inner_sum, real_inner_smul_left,
      real_inner_smul_right]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    ring
  calc ∑ p, ∑ a ∈ S, ∑ q, exactCore P 𝔗 h r u j a p q * ⟪y p, M a (z q)⟫
      = ∑ p, ∑ a ∈ S, ∑ q, ∑ w : Word d (j + 1), lm P w *
          (if j + 1 < h then u (j + 1) p w else if p.val = 0 then 1 else 0) *
          stepK P 𝔗 a (Fin.tail w) (w 0) * u j q (Fin.tail w) * ⟪y p, M a (z q)⟫ := by
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun a _ =>
          Finset.sum_congr rfl fun q _ => ?_
        unfold exactCore
        rw [Finset.sum_mul]
    _ = ∑ w : Word d (j + 1), ∑ a ∈ S, ∑ p, ∑ q, lm P w *
          (if j + 1 < h then u (j + 1) p w else if p.val = 0 then 1 else 0) *
          stepK P 𝔗 a (Fin.tail w) (w 0) * u j q (Fin.tail w) * ⟪y p, M a (z q)⟫ :=
        layer_ccp_reorder S (fun p a q w => lm P w *
          (if j + 1 < h then u (j + 1) p w else if p.val = 0 then 1 else 0) *
          stepK P 𝔗 a (Fin.tail w) (w 0) * u j q (Fin.tail w) * ⟪y p, M a (z q)⟫)
    _ = _ := by
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [hexp a w, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ => ?_
        ring

/-- **The step operator is a contraction in the bilinear form** (laws are probabilities,
`‖M_κ‖ ≤ 1`, Cauchy–Schwarz, `tail` does not increase the live measure). -/
theorem layer_ccp_step_bilin (hd : 1 ≤ d) (P : DirectedProblem V d) (𝔗 : PublicTable V d)
    {j : ℕ} (S : Finset (TKey V d)) {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (M : TKey V d → E →L[ℝ] E) (hM : ∀ a, ‖M a‖ ≤ 1) (Y : Word d (j + 1) → E)
    (Z : Word d j → E) :
    |∑ w : Word d (j + 1), lm P w * ∑ a ∈ S, stepK P 𝔗 a (Fin.tail w) (w 0) *
        ⟪Y w, M a (Z (Fin.tail w))⟫| ≤
      Real.sqrt (∑ w, lm P w * ‖Y w‖ ^ 2) * Real.sqrt (∑ p, lm P p * ‖Z p‖ ^ 2) := by
  have hw : ∀ w : Word d (j + 1), |lm P w * ∑ a ∈ S, stepK P 𝔗 a (Fin.tail w) (w 0) *
      ⟪Y w, M a (Z (Fin.tail w))⟫| ≤ lm P w * (‖Y w‖ * ‖Z (Fin.tail w)‖) := by
    intro w
    rw [abs_mul, abs_of_nonneg (layer_ccp_lm_nonneg P w)]
    refine mul_le_mul_of_nonneg_left ?_ (layer_ccp_lm_nonneg P w)
    calc |∑ a ∈ S, stepK P 𝔗 a (Fin.tail w) (w 0) * ⟪Y w, M a (Z (Fin.tail w))⟫|
        ≤ ∑ a ∈ S, |stepK P 𝔗 a (Fin.tail w) (w 0) * ⟪Y w, M a (Z (Fin.tail w))⟫| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ a ∈ S, stepK P 𝔗 a (Fin.tail w) (w 0) * (‖Y w‖ * ‖Z (Fin.tail w)‖) := by
          refine Finset.sum_le_sum fun a _ => ?_
          rw [abs_mul, abs_of_nonneg (layer_ccp_stepK_nonneg P 𝔗 a _ _)]
          refine mul_le_mul_of_nonneg_left ?_ (layer_ccp_stepK_nonneg P 𝔗 a _ _)
          refine (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
          calc ‖M a (Z (Fin.tail w))‖ ≤ 1 * ‖Z (Fin.tail w)‖ := (M a).le_of_opNorm_le (hM a) _
            _ = ‖Z (Fin.tail w)‖ := one_mul _
      _ = (∑ a ∈ S, stepK P 𝔗 a (Fin.tail w) (w 0)) * (‖Y w‖ * ‖Z (Fin.tail w)‖) :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ 1 * (‖Y w‖ * ‖Z (Fin.tail w)‖) :=
          mul_le_mul_of_nonneg_right (layer_ccp_sum_stepK_le_one P 𝔗 S _ _)
            (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ = ‖Y w‖ * ‖Z (Fin.tail w)‖ := one_mul _
  have hsq : ∀ w : Word d (j + 1), lm P w * (‖Y w‖ * ‖Z (Fin.tail w)‖) =
      (Real.sqrt (lm P w) * ‖Y w‖) * (Real.sqrt (lm P w) * ‖Z (Fin.tail w)‖) := by
    intro w
    have := Real.mul_self_sqrt (layer_ccp_lm_nonneg P w)
    calc lm P w * (‖Y w‖ * ‖Z (Fin.tail w)‖)
        = (Real.sqrt (lm P w) * Real.sqrt (lm P w)) * (‖Y w‖ * ‖Z (Fin.tail w)‖) := by
          rw [this]
      _ = _ := by ring
  have hsq2 : ∀ (t : ℕ) (w : Word d t) (X : E),
      (Real.sqrt (lm P w) * ‖X‖) ^ 2 = lm P w * ‖X‖ ^ 2 := by
    intro t w X
    rw [mul_pow, Real.sq_sqrt (layer_ccp_lm_nonneg P w)]
  calc |∑ w : Word d (j + 1), lm P w * ∑ a ∈ S, stepK P 𝔗 a (Fin.tail w) (w 0) *
          ⟪Y w, M a (Z (Fin.tail w))⟫|
      ≤ ∑ w : Word d (j + 1), |lm P w * ∑ a ∈ S, stepK P 𝔗 a (Fin.tail w) (w 0) *
          ⟪Y w, M a (Z (Fin.tail w))⟫| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ w : Word d (j + 1), lm P w * (‖Y w‖ * ‖Z (Fin.tail w)‖) :=
        Finset.sum_le_sum fun w _ => hw w
    _ = ∑ w : Word d (j + 1), (Real.sqrt (lm P w) * ‖Y w‖) *
          (Real.sqrt (lm P w) * ‖Z (Fin.tail w)‖) := Finset.sum_congr rfl fun w _ => hsq w
    _ ≤ Real.sqrt (∑ w : Word d (j + 1), (Real.sqrt (lm P w) * ‖Y w‖) ^ 2) *
          Real.sqrt (∑ w : Word d (j + 1), (Real.sqrt (lm P w) * ‖Z (Fin.tail w)‖) ^ 2) :=
        Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    _ = Real.sqrt (∑ w, lm P w * ‖Y w‖ ^ 2) *
          Real.sqrt (∑ w : Word d (j + 1), lm P w * ‖Z (Fin.tail w)‖ ^ 2) := by
        simp only [hsq2]
    _ ≤ Real.sqrt (∑ w, lm P w * ‖Y w‖ ^ 2) * Real.sqrt (∑ p, lm P p * ‖Z p‖ ^ 2) := by
        refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _)
        exact layer_ccp_sum_tail_le hd P (fun p => ‖Z p‖ ^ 2) (fun _ => sq_nonneg _)

/-- **Near-contraction of the output columns** `U'` (`U_{j+1}` at an interior cut, the column
`1{p = 0}` — integration against one — at the last layer). -/
theorem layer_ccp_nc_out (hd : 1 ≤ d) (P : DirectedProblem V d) (h r : ℕ) (hr : 1 ≤ r)
    (u : (j : ℕ) → Fin r → Word d j → ℝ) (κ : ℝ) (hκ : 0 ≤ κ)
    (hNC : ∀ j < h, NCAt P (u j) κ) (j : ℕ) (x : Fin r → ℝ) :
    ∑ w : Word d (j + 1), lm P w *
        (∑ k, x k * (if j + 1 < h then u (j + 1) k w else if k.val = 0 then 1 else 0)) ^ 2 ≤
      (1 + κ) ^ 2 * ∑ k, x k ^ 2 := by
  by_cases hlt : j + 1 < h
  · simp only [hlt, if_true]
    exact hNC (j + 1) hlt x
  · simp only [hlt, if_false]
    have h0 : ∑ k : Fin r, x k * (if k.val = 0 then (1 : ℝ) else 0) = x ⟨0, hr⟩ := by
      rw [Finset.sum_eq_single (⟨0, hr⟩ : Fin r)]
      · simp
      · intro b _ hb
        have : b.val ≠ 0 := fun h => hb (Fin.ext h)
        simp [this]
      · simp
    simp only [h0]
    rw [← Finset.sum_mul]
    have hx0 : x ⟨0, hr⟩ ^ 2 ≤ ∑ k, x k ^ 2 :=
      Finset.single_le_sum (f := fun k => x k ^ 2) (fun k _ => sq_nonneg _) (Finset.mem_univ _)
    have h1 : (1 : ℝ) ≤ (1 + κ) ^ 2 := by nlinarith
    have hS : 0 ≤ ∑ k, x k ^ 2 := Finset.sum_nonneg fun k _ => sq_nonneg _
    calc (∑ w : Word d (j + 1), lm P w) * x ⟨0, hr⟩ ^ 2 ≤ 1 * x ⟨0, hr⟩ ^ 2 :=
          mul_le_mul_of_nonneg_right (layer_ccp_sum_lm_le_one hd P _) (sq_nonneg _)
      _ ≤ 1 * ∑ k, x k ^ 2 := by rw [one_mul, one_mul]; exact hx0
      _ ≤ (1 + κ) ^ 2 * ∑ k, x k ^ 2 := mul_le_mul_of_nonneg_right h1 hS

/-- **The exact part**: `|Σ_{p,κ,q} X_κ[p,q] ⟨y_p, M_κ z_q⟫| ≤ (1+κ)²‖y‖‖z‖`
(`‖U'‖ ≤ 1+κ`, `‖stepF‖ ≤ 1`, `‖U_j‖ ≤ 1+κ`). -/
theorem layer_ccp_exact_bound (hd : 1 ≤ d) (P : DirectedProblem V d) (𝔗 : PublicTable V d)
    (h r : ℕ) (hr : 1 ≤ r) (u : (j : ℕ) → Fin r → Word d j → ℝ) (κ : ℝ) (hκ : 0 ≤ κ)
    (hNC : ∀ j < h, NCAt P (u j) κ) {j : ℕ} (hj : j < h) (S : Finset (TKey V d))
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (M : TKey V d → E →L[ℝ] E) (hM : ∀ a, ‖M a‖ ≤ 1) (y z : Fin r → E) :
    |∑ p, ∑ a ∈ S, ∑ q, exactCore P 𝔗 h r u j a p q * ⟪y p, M a (z q)⟫| ≤
      (1 + κ) ^ 2 * (Real.sqrt (∑ p, ‖y p‖ ^ 2) * Real.sqrt (∑ q, ‖z q‖ ^ 2)) := by
  rw [layer_ccp_exact_eq P 𝔗 h r u j S M y z]
  have hY := layer_ccp_nc_lift (lm P)
    (fun p (w : Word d (j + 1)) => if j + 1 < h then u (j + 1) p w else if p.val = 0 then 1 else 0)
    ((1 + κ) ^ 2) (layer_ccp_nc_out hd P h r hr u κ hκ hNC j) y
  have hZ := layer_ccp_nc_lift (lm P) (u j) ((1 + κ) ^ 2) (hNC j hj) z
  have h1κ : 0 ≤ 1 + κ := by linarith
  refine (layer_ccp_step_bilin hd P 𝔗 S M hM
    (fun w => ∑ p, (if j + 1 < h then u (j + 1) p w else if p.val = 0 then 1 else 0) • y p)
    (fun p' => ∑ q, u j q p' • z q)).trans ?_
  calc Real.sqrt (∑ w : Word d (j + 1), lm P w *
          ‖∑ p, (if j + 1 < h then u (j + 1) p w else if p.val = 0 then 1 else 0) • y p‖ ^ 2) *
        Real.sqrt (∑ p' : Word d j, lm P p' * ‖∑ q, u j q p' • z q‖ ^ 2)
      ≤ Real.sqrt ((1 + κ) ^ 2 * ∑ p, ‖y p‖ ^ 2) * Real.sqrt ((1 + κ) ^ 2 * ∑ q, ‖z q‖ ^ 2) :=
        mul_le_mul (Real.sqrt_le_sqrt hY) (Real.sqrt_le_sqrt hZ) (Real.sqrt_nonneg _)
          (Real.sqrt_nonneg _)
    _ = (1 + κ) ^ 2 * (Real.sqrt (∑ p, ‖y p‖ ^ 2) * Real.sqrt (∑ q, ‖z q‖ ^ 2)) := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq h1κ]
        ring

/-- **The core error**: `|Σ_{p,κ,q} (core − X_κ)[p,q] ⟨y_p, M_κ z_q⟫| ≤ ζ‖y‖‖z‖` (`CoreErr`,
entrywise `ℓ¹` over the duplicate-free keys). -/
theorem layer_ccp_err_bound (P : DirectedProblem V d) (𝔗 : PublicTable V d) (h r : ℕ)
    (u : (j : ℕ) → Fin r → Word d j → ℝ) (ks : ℕ → List (TKey V d))
    (core : ℕ → TKey V d → Matrix (Fin r) (Fin r) ℚ) (ζ : ℝ) (hK : KeysOK P 𝔗 ks h)
    (hC : CoreErr P 𝔗 h r u ks core ζ) {j : ℕ} (hj : j < h)
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (M : TKey V d → E →L[ℝ] E) (hM : ∀ a, ‖M a‖ ≤ 1) (y z : Fin r → E) :
    |∑ p, ∑ a ∈ (ks j).toFinset, ∑ q,
        (((core j a p q : ℚ) : ℝ) - exactCore P 𝔗 h r u j a p q) * ⟪y p, M a (z q)⟫| ≤
      ζ * (Real.sqrt (∑ p, ‖y p‖ ^ 2) * Real.sqrt (∑ q, ‖z q‖ ^ 2)) := by
  have hy : ∀ p, ‖y p‖ ≤ Real.sqrt (∑ p, ‖y p‖ ^ 2) := fun p => by
    calc ‖y p‖ = Real.sqrt (‖y p‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ _ := Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun p => ‖y p‖ ^ 2)
          (fun i _ => sq_nonneg _) (Finset.mem_univ p))
  have hz : ∀ q, ‖z q‖ ≤ Real.sqrt (∑ q, ‖z q‖ ^ 2) := fun q => by
    calc ‖z q‖ = Real.sqrt (‖z q‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ _ := Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun q => ‖z q‖ ^ 2)
          (fun i _ => sq_nonneg _) (Finset.mem_univ q))
  have hI : ∀ p (a : TKey V d) q, |⟪y p, M a (z q)⟫| ≤
      Real.sqrt (∑ p, ‖y p‖ ^ 2) * Real.sqrt (∑ q, ‖z q‖ ^ 2) := by
    intro p a q
    refine (abs_real_inner_le_norm _ _).trans
      (mul_le_mul (hy p) ?_ (norm_nonneg _) (Real.sqrt_nonneg _))
    calc ‖M a (z q)‖ ≤ 1 * ‖z q‖ := (M a).le_of_opNorm_le (hM a) _
      _ = ‖z q‖ := one_mul _
      _ ≤ _ := hz q
  have hCS : ∑ a ∈ (ks j).toFinset, ∑ p, ∑ q,
      |((core j a p q : ℚ) : ℝ) - exactCore P 𝔗 h r u j a p q| ≤ ζ := by
    have := hC j hj
    rwa [← List.sum_toFinset _ (hK j hj).1] at this
  have hK0 : 0 ≤ Real.sqrt (∑ p, ‖y p‖ ^ 2) * Real.sqrt (∑ q, ‖z q‖ ^ 2) :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  calc |∑ p, ∑ a ∈ (ks j).toFinset, ∑ q,
          (((core j a p q : ℚ) : ℝ) - exactCore P 𝔗 h r u j a p q) * ⟪y p, M a (z q)⟫|
      ≤ ∑ p, ∑ a ∈ (ks j).toFinset, ∑ q,
          |((core j a p q : ℚ) : ℝ) - exactCore P 𝔗 h r u j a p q| *
            (Real.sqrt (∑ p, ‖y p‖ ^ 2) * Real.sqrt (∑ q, ‖z q‖ ^ 2)) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ => ?_)
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q _ => ?_)
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hI p a q) (abs_nonneg _)
    _ = (∑ a ∈ (ks j).toFinset, ∑ p, ∑ q,
          |((core j a p q : ℚ) : ℝ) - exactCore P 𝔗 h r u j a p q|) *
            (Real.sqrt (∑ p, ‖y p‖ ^ 2) * Real.sqrt (∑ q, ‖z q‖ ^ 2)) := by
        simp only [Finset.sum_mul]
        exact Finset.sum_comm
    _ ≤ ζ * (Real.sqrt (∑ p, ‖y p‖ ^ 2) * Real.sqrt (∑ q, ‖z q‖ ^ 2)) :=
        mul_le_mul_of_nonneg_right hCS hK0

/-- **The bilinear form of one layer** (Proposition 13, operator form):
`|⟨y, Σ_κ Ĉ_κ ⊗ M_κ z⟩| ≤ ((1+κ)² + ζ)‖y‖‖z‖`. -/
theorem layer_ccp_bilin (hd : 1 ≤ d) (P : DirectedProblem V d) (𝔗 : PublicTable V d) (h r : ℕ)
    (hr : 1 ≤ r) (u : (j : ℕ) → Fin r → Word d j → ℝ) (ks : ℕ → List (TKey V d))
    (core : ℕ → TKey V d → Matrix (Fin r) (Fin r) ℚ) (κ ζ : ℝ) (hκ : 0 ≤ κ)
    (hNC : ∀ j < h, NCAt P (u j) κ) (hK : KeysOK P 𝔗 ks h) (hC : CoreErr P 𝔗 h r u ks core ζ)
    {j : ℕ} (hj : j < h) {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (M : TKey V d → E →L[ℝ] E) (hM : ∀ a, ‖M a‖ ≤ 1) (y z : Fin r → E) :
    |∑ p, ⟪y p, ∑ a ∈ (ks j).toFinset, ∑ q, ((core j a p q : ℚ) : ℝ) • M a (z q)⟫| ≤
      ((1 + κ) ^ 2 + ζ) * (Real.sqrt (∑ p, ‖y p‖ ^ 2) * Real.sqrt (∑ q, ‖z q‖ ^ 2)) := by
  have hsplit : ∑ p, ⟪y p, ∑ a ∈ (ks j).toFinset, ∑ q, ((core j a p q : ℚ) : ℝ) • M a (z q)⟫ =
      ∑ p, ∑ a ∈ (ks j).toFinset, ∑ q, exactCore P 𝔗 h r u j a p q * ⟪y p, M a (z q)⟫ +
      ∑ p, ∑ a ∈ (ks j).toFinset, ∑ q,
        (((core j a p q : ℚ) : ℝ) - exactCore P 𝔗 h r u j a p q) * ⟪y p, M a (z q)⟫ := by
    simp only [inner_sum, real_inner_smul_right]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    ring
  rw [hsplit]
  refine (abs_add_le _ _).trans ?_
  have hEx := layer_ccp_exact_bound hd P 𝔗 h r hr u κ hκ hNC hj (ks j).toFinset M hM y z
  have hEr := layer_ccp_err_bound P 𝔗 h r u ks core ζ hK hC hj M hM y z
  linarith

set_option linter.unusedVariables false in
/-- **Node CN-P13 (contact.md Proposition 13, CCP of the output; operator form).**  Source:
"**[RIGOROUS, operator form].** For every `E` and unit `M`,
`‖Σ_κ Ĉ_{j,κ} ⊗ M_κ‖ ≤ ‖U_j‖‖U_{j−1}‖ + ζ ≤ (1+κ)² + ζ`. Reason:
`Σ_κ U_j^*L_{j,κ}U_{j−1} ⊗ M_κ = (U_j^*⊗1)∘stepF∘(U_{j−1}⊗1)`. With `κ, ζ ≤ 1/(8h)` this is the CCP
bound `θ_t = 1 + 1/(t+1)`."  (At the last layer `U_h^*` is integration against one, of norm
`≤ 1`.)  The frozen statement (`CITNNodes.lean`, `CritFPTAS.CITN.layer_ccp`), verbatim. -/
theorem layer_ccp_proof (hd : 1 ≤ d) (P : DirectedProblem V d) (𝔗 : PublicTable V d) (h r : ℕ)
    (hr : 1 ≤ r) (u : (j : ℕ) → Fin r → Word d j → ℝ) (ks : ℕ → List (TKey V d))
    (core : ℕ → TKey V d → Matrix (Fin r) (Fin r) ℚ) (κ ζ : ℝ) (hκ : 0 ≤ κ) (hζ : 0 ≤ ζ)
    (hNC : ∀ j < h, NCAt P (u j) κ) (hK : KeysOK P 𝔗 ks h) (hC : CoreErr P 𝔗 h r u ks core ζ)
    (hθ : (1 + κ) ^ 2 + ζ ≤ 1 + 1 / ((h : ℝ) + 1)) :
    (mkObj r h ks core).LayerCCP h := by
  intro j hj E _ _ M hM z
  have hΛ := layer_ccp_layerApply_eq P 𝔗 h r ks core hK hj M z
  have hB := layer_ccp_bilin hd P 𝔗 h r hr u ks core κ ζ hκ hNC hK hC hj M hM
    ((mkObj r h ks core).layerApply j M z) z
  show ∑ p : Fin r, ‖(mkObj r h ks core).layerApply j M z p‖ ^ 2 ≤
    (1 + 1 / ((h : ℝ) + 1)) ^ 2 * ∑ p : Fin r, ‖z p‖ ^ 2
  have hself : ∑ p : Fin r, ⟪(mkObj r h ks core).layerApply j M z p,
      ∑ a ∈ (ks j).toFinset, ∑ q, ((core j a p q : ℚ) : ℝ) • M a (z q)⟫ =
      ∑ p : Fin r, ‖(mkObj r h ks core).layerApply j M z p‖ ^ 2 := by
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← hΛ p, real_inner_self_eq_norm_sq]
  rw [hself] at hB
  set Sy := ∑ p : Fin r, ‖(mkObj r h ks core).layerApply j M z p‖ ^ 2 with hSy
  set Sz := ∑ p : Fin r, ‖z p‖ ^ 2 with hSz
  set c := (1 + κ) ^ 2 + ζ with hc
  have hc0 : 0 ≤ c := by positivity
  have hSy0 : 0 ≤ Sy := Finset.sum_nonneg fun p _ => sq_nonneg _
  have hSz0 : 0 ≤ Sz := Finset.sum_nonneg fun p _ => sq_nonneg _
  have h1 : Sy ≤ c * (Real.sqrt Sy * Real.sqrt Sz) := (le_abs_self _).trans hB
  have h2 : Real.sqrt Sy ≤ c * Real.sqrt Sz := by
    rcases (Real.sqrt_nonneg Sy).eq_or_lt with h0 | hpos
    · rw [← h0]
      exact mul_nonneg hc0 (Real.sqrt_nonneg _)
    · have h3 : Real.sqrt Sy * Real.sqrt Sy ≤ (c * Real.sqrt Sz) * Real.sqrt Sy := by
        rw [Real.mul_self_sqrt hSy0]
        calc Sy ≤ c * (Real.sqrt Sy * Real.sqrt Sz) := h1
          _ = (c * Real.sqrt Sz) * Real.sqrt Sy := by ring
      exact le_of_mul_le_mul_right h3 hpos
  have h3 : Sy ≤ c ^ 2 * Sz := by
    have := pow_le_pow_left₀ (Real.sqrt_nonneg _) h2 2
    rwa [Real.sq_sqrt hSy0, mul_pow, Real.sq_sqrt hSz0] at this
  have h4 : c ^ 2 ≤ (1 + 1 / ((h : ℝ) + 1)) ^ 2 := pow_le_pow_left₀ hc0 hθ 2
  exact h3.trans (mul_le_mul_of_nonneg_right h4 hSz0)

end LayerCCPProof

/-- **Node CN-P13 `layer_ccp`**, as the frozen proposition. -/
theorem layer_ccp : P_layer_ccp := @layer_ccp_proof

example : P_layer_ccp := @layer_ccp_proof

end CritFPTAS.CITN.N
