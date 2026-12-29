import CritFPTAS.citnDefsNodes
import CriticalCounting.Integration.Greedy

/-!
# citn node `herd_approx` (Node CN-H1: greedy herding with an approximate Gram)

Frozen statement: `lean/CritFPTAS/CITNNodes.lean`, theorem `CritFPTAS.CITN.herd_approx` (v1); its
type is `P_herd_approx` (`citnDefsNodes.lean`).  Proved here as `N.herd_approx : P_herd_approx`,
assuming no other node (`may_assume` empty).  `N.herd_approx_proof` carries the frozen statement
verbatim (same binders, same conclusion).

Source (contact.md §5.2, Lemma 1): "`Ĝ` is symmetric with `|Ĝ(a,b) − ⟨f_a,f_b⟩| ≤ ζ`. For
`k = 1..M`, choose `c_k` minimizing `σ̂_k(c)` … *Conclusion.* `‖M^{-1}Σ_{k≤M} f_{c_k} − g‖ ≤ β/√M +
√(8ζ)`."  The frozen statement has the weaker constant `16`; the proof below gives `8` (the
intermediate bound `‖Σ_k u_{c_k}‖² ≤ Mβ² + 8ζM²`).  Symmetry of `K` is not used.

## Proof

Put `m = Σ_l w_l f_l`, `u_j = f_j − m`.  `herd M w K = herdAux (cgram w K) 0 M (j ↦ cgram w K j j)`.
1. `herd_approx_cgram_err`: `|cgram w K a b − ⟪u_a, u_b⟫| ≤ 4ζ` (`cgram − ⟪u,u⟫` is the centred
   combination `E_ab − Σ w E_a· − Σ w E_·b + ΣΣ w w E` of the errors `E = K − ⟪f,f⟫`, each of the
   four terms is a `w`-average of entries bounded by `ζ`).
2. `herd_approx_aux` (the greedy invariant, adapted from `Walks.herdAux_norm_sq_le`): if every
   score `sc_j` is within `a` of the true increment `2⟪x,u_j⟫ + ‖u_j‖²`, then after `k` greedy steps
   `‖x + Σ chosen u‖² ≤ ‖x‖² + k(β² + 2a) + 8ζ·k(k−1)`.  Step: the chosen `i` has true increment
   within `2a` of every other candidate's, so `‖x+u_i‖² ≤ Σ_j w_j ‖x+u_j‖² + 2a ≤ ‖x‖² + β² + 2a`
   (`Integration.sum_weight_norm_sq_step_le`: an `w`-draw raises the square by at most `β²`); the
   score update `sc_j += 2 cgram i j` keeps the invariant with `a + 8ζ` (step 1).
3. Start `x = 0`, `a = 4ζ`: `‖Σ_{k<M} u_{c_k}‖² ≤ Mβ² + 8ζM²`; divide by `M` and use
   `(β√M + M√(16ζ))² ≥ Mβ² + 16ζM²` (as in `Integration.IsGreedy.norm_mean_sub_le`).

## Reuse

`CriticalCounting.Walks.herd`, `herdAux`, `cgram`, `argminFrom_le`, `herd_length`
(Walks/Average.lean); the proof pattern of `Walks.cast_cgram`, `Walks.herdAux_norm_sq_le`,
`Walks.norm_herd_sub_le` (adapted: exact Gram → `4ζ`-approximate Gram, `‖v‖ ≤ 1` → `‖f‖ ≤ β`);
`CriticalCounting.Integration.sum_weight_norm_sq_step_le`, `Integration.wmean` (Integration/
Greedy.lean, direct); the final square-root arithmetic of `Integration.IsGreedy.norm_mean_sub_le`
(adapted).  `Integration.IsGreedy.norm_mean_sub_le` itself does not apply: `herd` minimizes the
*centred* score, which is `approxPhi` of a real Gram within `3ζ` of `⟪f,f⟫` only (giving `√(18ζ)`,
weaker than the frozen `√(16ζ)`), and `IsGreedy` needs an infinite sequence.
-/

set_option linter.unusedSectionVars false

universe u

namespace CritFPTAS.CITN.N

open Finset
open scoped RealInnerProductSpace
open CritFPTAS CritFPTAS.CITN

section HerdApprox

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {s : ℕ}

/-- A `w`-average of numbers bounded by `ζ` in absolute value is bounded by `ζ`. -/
theorem herd_approx_wavg_le (w : Fin s → ℚ) (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    (g : Fin s → ℝ) (ζ : ℝ) (hg : ∀ l, |g l| ≤ ζ) : |∑ l, (w l : ℝ) * g l| ≤ ζ := by
  have hw1' : ∑ i, (w i : ℝ) = 1 := by exact_mod_cast hw1
  have hw0' : ∀ i, (0 : ℝ) ≤ w i := fun i => by exact_mod_cast hw0 i
  calc |∑ l, (w l : ℝ) * g l| ≤ ∑ l, |(w l : ℝ) * g l| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ l, (w l : ℝ) * ζ := by
        refine Finset.sum_le_sum fun l _ => ?_
        rw [abs_mul, abs_of_nonneg (hw0' l)]
        exact mul_le_mul_of_nonneg_left (hg l) (hw0' l)
    _ = ζ := by rw [← Finset.sum_mul, hw1', one_mul]

/-- **The centred Gram is `4ζ`-accurate.**  If `|K i j − ⟪f i, f j⟫| ≤ ζ` entrywise, then
`|cgram w K a b − ⟪f a − m, f b − m⟫| ≤ 4ζ` with `m = Σ_l w_l f_l` (approximate form of
`Walks.cast_cgram`). -/
theorem herd_approx_cgram_err (w : Fin s → ℚ) (K : Fin s → Fin s → ℚ) (f : Fin s → E) (ζ : ℝ)
    (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    (hK : ∀ i j, |(K i j : ℝ) - ⟪f i, f j⟫| ≤ ζ) (a b : Fin s) :
    |(CriticalCounting.Walks.cgram w K a b : ℝ) -
        ⟪f a - ∑ l, (w l : ℝ) • f l, f b - ∑ l, (w l : ℝ) • f l⟫| ≤ 4 * ζ := by
  set m := ∑ l, (w l : ℝ) • f l with hm
  have h1 : ∀ i, ⟪f i, m⟫ = ∑ l, (w l : ℝ) * ⟪f i, f l⟫ := by
    intro i; simp only [m, inner_sum, real_inner_smul_right]
  have h2 : ∀ j, ⟪m, f j⟫ = ∑ l, (w l : ℝ) * ⟪f l, f j⟫ := by
    intro j; simp only [m, sum_inner, real_inner_smul_left]
  have h3 : ⟪m, m⟫ = ∑ l, ∑ l', (w l : ℝ) * (w l' : ℝ) * ⟪f l, f l'⟫ := by
    conv_lhs => rw [hm, sum_inner]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [real_inner_smul_left, ← hm, h1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l' _ => ?_
    ring
  have key : (CriticalCounting.Walks.cgram w K a b : ℝ) - ⟪f a - m, f b - m⟫ =
      ((K a b : ℝ) - ⟪f a, f b⟫) - ∑ l, (w l : ℝ) * ((K a l : ℝ) - ⟪f a, f l⟫) -
        ∑ l, (w l : ℝ) * ((K l b : ℝ) - ⟪f l, f b⟫) +
        ∑ l, (w l : ℝ) * ∑ l', (w l' : ℝ) * ((K l l' : ℝ) - ⟪f l, f l'⟫) := by
    rw [inner_sub_left, inner_sub_right, inner_sub_right, h1, h2, h3]
    simp only [CriticalCounting.Walks.cgram, Finset.mul_sum, mul_sub, Finset.sum_sub_distrib]
    push_cast
    have e1 : ∀ l l' : Fin s, (w l : ℝ) * ((w l' : ℝ) * (K l l' : ℝ)) =
        (w l : ℝ) * (w l' : ℝ) * (K l l' : ℝ) := fun l l' => by ring
    have e2 : ∀ l l' : Fin s, (w l : ℝ) * ((w l' : ℝ) * ⟪f l, f l'⟫) =
        (w l : ℝ) * (w l' : ℝ) * ⟪f l, f l'⟫ := fun l l' => by ring
    simp only [e1, e2]
    ring
  have hA : |(K a b : ℝ) - ⟪f a, f b⟫| ≤ ζ := hK a b
  have hB := herd_approx_wavg_le w hw0 hw1 (fun l => (K a l : ℝ) - ⟪f a, f l⟫) ζ (hK a)
  have hC := herd_approx_wavg_le w hw0 hw1 (fun l => (K l b : ℝ) - ⟪f l, f b⟫) ζ
    (fun l => hK l b)
  have hD := herd_approx_wavg_le w hw0 hw1
    (fun l => ∑ l', (w l' : ℝ) * ((K l l' : ℝ) - ⟪f l, f l'⟫)) ζ
    (fun l => herd_approx_wavg_le w hw0 hw1 _ ζ (hK l))
  rw [key]
  rw [abs_le] at hA hB hC hD ⊢
  constructor <;> linarith [hA.1, hA.2, hB.1, hB.2, hC.1, hC.2, hD.1, hD.2]

/-- **The greedy invariant with an approximate Gram** (adapted from `Walks.herdAux_norm_sq_le`).
If every score `sc j` is within `a` of the true increment `2⟪x, u_j⟫ + ‖u_j‖²`
(`u_j = f_j − Σ w f`), then `k` more greedy steps of `herdAux (cgram w K)` keep
`‖x + Σ chosen u‖² ≤ ‖x‖² + k(β² + 2a) + 8ζ·k(k−1)`. -/
theorem herd_approx_aux (w : Fin s → ℚ) (K : Fin s → Fin s → ℚ) (f : Fin s → E) (β ζ : ℝ)
    (hf : ∀ i, ‖f i‖ ≤ β) (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    (hK : ∀ i j, |(K i j : ℝ) - ⟪f i, f j⟫| ≤ ζ) (i₀ : Fin s) (k : ℕ) :
    ∀ (sc : Fin s → ℚ) (x : E) (a : ℝ),
      (∀ j, |(sc j : ℝ) - (2 * ⟪x, f j - ∑ l, (w l : ℝ) • f l⟫ +
          ‖f j - ∑ l, (w l : ℝ) • f l‖ ^ 2)| ≤ a) →
      ‖x + ((CriticalCounting.Walks.herdAux (CriticalCounting.Walks.cgram w K) i₀ k sc).map
          fun j => f j - ∑ l, (w l : ℝ) • f l).sum‖ ^ 2 ≤
        ‖x‖ ^ 2 + (k : ℝ) * (β ^ 2 + 2 * a) + 8 * ζ * ((k : ℝ) * ((k : ℝ) - 1)) := by
  set m := ∑ l, (w l : ℝ) • f l with hm
  set u : Fin s → E := fun j => f j - m with hu
  have hw1' : ∑ i, (w i : ℝ) = 1 := by exact_mod_cast hw1
  have hw0' : ∀ i, (0 : ℝ) ≤ w i := fun i => by exact_mod_cast hw0 i
  have hG : ∀ i j, |(CriticalCounting.Walks.cgram w K i j : ℝ) - ⟪u i, u j⟫| ≤ 4 * ζ :=
    herd_approx_cgram_err w K f ζ hw0 hw1 hK
  -- an `w`-draw raises the square by at most `β²` (Integration, direct)
  have hdraw : ∀ x : E, ∑ j, (w j : ℝ) * ‖x + u j‖ ^ 2 ≤ ‖x‖ ^ 2 + β ^ 2 := by
    intro x
    have h := CriticalCounting.Integration.sum_weight_norm_sq_step_le
      (α := fun i => (w i : ℝ)) (g := f) hw0' hw1' hf x
    simpa only [CriticalCounting.Integration.wmean] using h
  induction k with
  | zero => intro sc x a _; simp [CriticalCounting.Walks.herdAux]
  | succ k ih =>
    intro sc x a hsc
    simp only [CriticalCounting.Walks.herdAux, List.map_cons, List.sum_cons]
    set i := CriticalCounting.Walks.argminFrom sc i₀
    -- the new scores are within `a + 8ζ`
    have hsc' : ∀ j, |((sc j + 2 * CriticalCounting.Walks.cgram w K i j : ℚ) : ℝ) -
        (2 * ⟪x + u i, u j⟫ + ‖u j‖ ^ 2)| ≤ a + 8 * ζ := by
      intro j
      have e : ((sc j + 2 * CriticalCounting.Walks.cgram w K i j : ℚ) : ℝ) -
          (2 * ⟪x + u i, u j⟫ + ‖u j‖ ^ 2) =
          ((sc j : ℝ) - (2 * ⟪x, u j⟫ + ‖u j‖ ^ 2)) +
            2 * ((CriticalCounting.Walks.cgram w K i j : ℝ) - ⟪u i, u j⟫) := by
        rw [Rat.cast_add, Rat.cast_mul, Rat.cast_ofNat, inner_add_left]
        ring
      rw [e]
      have h1 := hsc j
      have h2 := hG i j
      rw [abs_le] at h1 h2 ⊢
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    have h1 := ih (fun j => sc j + 2 * CriticalCounting.Walks.cgram w K i j) (x + u i)
      (a + 8 * ζ) hsc'
    rw [← add_assoc]
    refine h1.trans ?_
    -- one step: `‖x + u_i‖² ≤ ‖x‖² + β² + 2a`
    have hstep : ‖x + u i‖ ^ 2 ≤ ‖x‖ ^ 2 + β ^ 2 + 2 * a := by
      have hnear : ∀ j, ‖x + u i‖ ^ 2 ≤ ‖x + u j‖ ^ 2 + 2 * a := by
        intro j
        have hle : (sc i : ℝ) ≤ sc j := by
          exact_mod_cast CriticalCounting.Walks.argminFrom_le sc i₀ j
        have hi := abs_le.1 (hsc i)
        have hj := abs_le.1 (hsc j)
        rw [norm_add_sq_real, norm_add_sq_real]
        linarith [hi.1, hi.2, hj.1, hj.2]
      calc ‖x + u i‖ ^ 2 = ∑ j, (w j : ℝ) * ‖x + u i‖ ^ 2 := by
            rw [← Finset.sum_mul, hw1', one_mul]
        _ ≤ ∑ j, (w j : ℝ) * (‖x + u j‖ ^ 2 + 2 * a) :=
            Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hnear j) (hw0' j)
        _ = ∑ j, (w j : ℝ) * ‖x + u j‖ ^ 2 + 2 * a := by
            simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hw1', one_mul]
        _ ≤ ‖x‖ ^ 2 + β ^ 2 + 2 * a := by linarith [hdraw x]
    push_cast
    nlinarith [hstep]

/-- **Node CN-H1 (contact.md Lemma 1, greedy herding with an approximate Gram), for the main
line's `Walks.herd`.**  Source: "`Ĝ` is symmetric with `|Ĝ(a,b) − ⟨f_a,f_b⟩| ≤ ζ`. For `k = 1..M`,
choose `c_k` minimizing `σ̂_k(c)` … *Conclusion.* `‖M^{-1}Σ_{k≤M} f_{c_k} − g‖ ≤ β/√M + √(8ζ)`."
`herd` minimizes the centred Gram score `cgram` (built from `K` and `w`), whose entries carry error
`≤ 4ζ`; the same proof gives the constant `16` in place of `8` (design report §4, CN-H1).  With
`ζ = 0` this is the main line's `norm_herd_sub_le`.  (Verbatim the frozen statement.) -/
theorem herd_approx_proof {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {s : ℕ}
    (M : ℕ) (hM : 1 ≤ M) (w : Fin s → ℚ) (K : Fin s → Fin s → ℚ) (f : Fin s → E) (β ζ : ℝ)
    (hf : ∀ i, ‖f i‖ ≤ β) (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    (hK : ∀ i j, |(K i j : ℝ) - ⟪f i, f j⟫| ≤ ζ) :
    ‖(M : ℝ)⁻¹ • ((CriticalCounting.Walks.herd M w K).map f).sum - ∑ i, (w i : ℝ) • f i‖ ≤
      β / Real.sqrt M + Real.sqrt (16 * ζ) := by
  have hs : 0 < s := by
    rcases Nat.eq_zero_or_pos s with rfl | h
    · simp at hw1
    · exact h
  have hβ : 0 ≤ β := (norm_nonneg _).trans (hf ⟨0, hs⟩)
  have hζ : 0 ≤ ζ := (abs_nonneg _).trans (hK ⟨0, hs⟩ ⟨0, hs⟩)
  set m := ∑ l, (w l : ℝ) • f l with hm
  set L := CriticalCounting.Walks.herd M w K with hL
  have hlen : L.length = M := CriticalCounting.Walks.herd_length M w K hs
  have hsc : ∀ j, |((CriticalCounting.Walks.cgram w K j j : ℚ) : ℝ) -
      (2 * ⟪(0 : E), f j - m⟫ + ‖f j - m‖ ^ 2)| ≤ 4 * ζ := by
    intro j
    rw [inner_zero_left, ← real_inner_self_eq_norm_sq, mul_zero, zero_add]
    exact herd_approx_cgram_err w K f ζ hw0 hw1 hK j j
  have hbound := herd_approx_aux w K f β ζ hf hw0 hw1 hK ⟨0, hs⟩ M _ 0 (4 * ζ) hsc
  have hLdef : CriticalCounting.Walks.herdAux (CriticalCounting.Walks.cgram w K) ⟨0, hs⟩ M
      (fun j => CriticalCounting.Walks.cgram w K j j) = L := by
    simp [hL, CriticalCounting.Walks.herd, hs]
  rw [hLdef, zero_add, norm_zero] at hbound
  set S := (L.map fun j => f j - m).sum with hS
  have hS2 : ‖S‖ ^ 2 ≤ (M : ℝ) * β ^ 2 + 8 * ζ * (M : ℝ) ^ 2 := by
    have e : (0 : ℝ) ^ 2 + (M : ℝ) * (β ^ 2 + 2 * (4 * ζ)) + 8 * ζ * ((M : ℝ) * ((M : ℝ) - 1)) =
        (M : ℝ) * β ^ 2 + 8 * ζ * (M : ℝ) ^ 2 := by ring
    rw [← e]; exact hbound
  -- `Σ_{j∈L} (f j − m) = Σ_{j∈L} f j − M • m`
  have hsum : S = (L.map f).sum - (M : ℝ) • m := by
    have : ∀ L' : List (Fin s), (L'.map fun j => f j - m).sum =
        (L'.map f).sum - (L'.length : ℝ) • m := by
      intro L'
      induction L' with
      | nil => simp
      | cons a L' ih =>
        simp only [List.map_cons, List.sum_cons, ih, List.length_cons, Nat.cast_add,
          Nat.cast_one, add_smul, one_smul]
        abel
    rw [hS, this, hlen]
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  have hkey : (M : ℝ)⁻¹ • (L.map f).sum - m = (M : ℝ)⁻¹ • S := by
    rw [hsum, smul_sub, smul_smul, inv_mul_cancel₀ hM0.ne', one_smul]
  rw [hkey, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hM0]
  -- square-root arithmetic (as in `Integration.IsGreedy.norm_mean_sub_le`)
  set r := Real.sqrt (M : ℝ) with hr_def
  set q := Real.sqrt (16 * ζ) with hq_def
  have hr : 0 < r := Real.sqrt_pos.2 hM0
  have hrM : r ^ 2 = M := Real.sq_sqrt hM0.le
  have hq : 0 ≤ q := Real.sqrt_nonneg _
  have hq2 : q ^ 2 = 16 * ζ := Real.sq_sqrt (by linarith)
  have hSle : ‖S‖ ≤ β * r + r ^ 2 * q := by
    have hrhs : 0 ≤ β * r + r ^ 2 * q := by positivity
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) hrhs two_ne_zero).1 ?_
    rw [← hrM] at hS2
    have h1 : 8 * ζ * (r ^ 2) ^ 2 ≤ (r ^ 2) ^ 2 * q ^ 2 := by
      rw [hq2]
      nlinarith [mul_nonneg (pow_nonneg (sq_nonneg r) 2) hζ]
    have h2 : 0 ≤ 2 * (β * r) * (r ^ 2 * q) := by positivity
    nlinarith
  calc (M : ℝ)⁻¹ * ‖S‖ ≤ (M : ℝ)⁻¹ * (β * r + r ^ 2 * q) :=
        mul_le_mul_of_nonneg_left hSle (by positivity)
    _ = β / r + q := by
        rw [← hrM]
        field_simp

/-- **Node CN-H1 `herd_approx`**, as the frozen proposition `P_herd_approx` (no assumed node).
Source: contact.md Lemma 1, "*Conclusion.* `‖M^{-1}Σ_{k≤M} f_{c_k} − g‖ ≤ β/√M + √(8ζ)`" (frozen
with the constant `16`). -/
theorem herd_approx : P_herd_approx.{u} := by
  intro E _ _ s M hM w K f β ζ hf hw0 hw1 hK
  exact herd_approx_proof M hM w K f β ζ hf hw0 hw1 hK

end HerdApprox

end CritFPTAS.CITN.N
