import CriticalCounting.Walks.Prop31.Away.RetTerm
import CriticalCounting.Walks.Prop31.Away.Vary
import CriticalCounting.Walks.Prop31.Predict.RawWords

/-!
# Away/Bridge: from L13's `E_γ Σ_{s<σ}` to node sums, and the third term of (eq:remaining)

Lane L14 (paper §9.2 end and §9.3, blueprint B4.3.4 + B4.3.6, (eq:remaining); review R-B4b,
Rep-5). Paper (§9.2): "reduce (eq:one) to bounding `𝒮M_t² + 𝒮(M_t^{2-r}H_{pt}) + 𝒮(E_γ Σ_{s<σ} I_s)`
[...] where the last two terms use ordinary indices only."

## The interface with L13 (`Word/Extend.lean`, `reduction_remaining`)
L13 consumes `𝒮(1_{oC} · EIc)` with `EIc = (wordFilt d H).E (γ ↦ Σ_{s < σ(γ)} I γ s)`: the
continuation is a uniform raw word `γ` of length `H` and `σ` is the stopping time of the stops
(a)–(d). **`E_le_nodes`** converts this into the node sums used here: if `I γ s` is bounded by a
function `J s (γ|_s)` of the prefix, and every prefix before `σ` is live from a fixed
(`p`-independent, Rep-5) root state, then
`E_γ Σ_{s<σ} I_s ≤ Σ_{s<H} Σ_{γ' : Word d s} µ_root(γ') J s γ'`
(`sum_pre`: each prefix of length `s` has `d^{H-s}` extensions).

## The third term
**`third_term_le`**: with the row functional of B4.3.3
`J = I⁰ + c ((K(y,D) + K(y,A_χ)) ‖Z_s‖² + Ret + 2 Σ_{z∈T} K(y,z) ‖W̃_s J̃_z u‖²)`
(`I⁰` the `s = 0` term `‖Z_0‖²`, paid by L13's (eq:M); `Ret` the return integrand
`(r_s(γ) + q_p(y_s)) ‖Z_s‖²` with its `p`-dependent indicator), the outer sum is at most the
initial sum plus `c` times the explicit bounds of `perm_term_le`, `fresh_term_le`,
`return_terms_le_S` and `2 ×` `vary_term_le`.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset
open scoped Classical

namespace CriticalCounting.Walks.Prop31.Away

open CriticalCounting CriticalCounting.Walks.HardCore CriticalCounting.Walks.Prop31.Scale
  CriticalCounting.HardCore.Walk CriticalCounting.HardCore.Geometry CriticalCounting.Walks.Prop31.Geom
  CriticalCounting.Walks.Prop31.Predict

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ} (P : PortNumbering G d)

/-- Each prefix of length `s` has `d^k` extensions of length `s + k`. -/
lemma sum_pre {s : ℕ} (f : Word d s → ℝ) : ∀ k : ℕ,
    ∑ γ : Word d (s + k), f (fun i => γ (Fin.castLE (Nat.le_add_right s k) i)) =
      (d : ℝ) ^ k * ∑ γ' : Word d s, f γ'
  | 0 => by
    rw [pow_zero, one_mul]
    exact sum_congr rfl fun γ _ => congrArg f (funext fun i => by congr 1)
  | k + 1 => by
    have e : ∀ (γ : Word d (s + k)) (i : Fin d),
        (fun j : Fin s => (Fin.snoc γ i : Word d (s + k + 1))
          (Fin.castLE (Nat.le_add_right s (k + 1)) j)) =
        (fun j => γ (Fin.castLE (Nat.le_add_right s k) j)) := by
      intro γ i; funext j
      have : (Fin.castLE (Nat.le_add_right s (k + 1)) j : Fin (s + k + 1)) =
          Fin.castSucc (Fin.castLE (Nat.le_add_right s k) j) := Fin.ext rfl
      rw [this, Fin.snoc_castSucc]
    calc ∑ γ : Word d (s + (k + 1)), f (fun i => γ (Fin.castLE (Nat.le_add_right s (k + 1)) i))
        = ∑ γ : Word d (s + k), ∑ i : Fin d, f (fun j => (Fin.snoc γ i : Word d (s + k + 1))
            (Fin.castLE (Nat.le_add_right s (k + 1)) j)) :=
          (Walks.HardCore.sum_snoc (f := fun γ : Word d (s + k + 1) =>
            f (fun j => γ (Fin.castLE (Nat.le_add_right s (k + 1)) j)))).symm
      _ = ∑ γ : Word d (s + k), (d : ℝ) * f (fun j => γ (Fin.castLE (Nat.le_add_right s k) j)) := by
          refine sum_congr rfl fun γ _ => ?_
          simp only [e, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = (d : ℝ) ^ (k + 1) * ∑ γ' : Word d s, f γ' := by
          rw [← mul_sum, sum_pre f k, pow_succ]; ring

/-- **From L13's continuation expectation to node sums** (Rep-5). -/
theorem E_le_nodes (hd : 0 < d) {H : ℕ} (root : HState V d) (σ : Word d H → ℕ)
    (I : Word d H → ℕ → ℝ) (J : ∀ s, Word d s → ℝ) (hσ : ∀ γ, σ γ ≤ H)
    (hJ : ∀ s (γ' : Word d s), 0 ≤ J s γ')
    (hpre : ∀ γ s (hs : s < σ γ), I γ s ≤ J s (pre γ s (by have := hσ γ; omega)))
    (hlive : ∀ γ s (hs : s < σ γ),
      (P.runF root s (pre γ s (by have := hσ γ; omega))).isSome) :
    (wordFilt d H hd).E (fun γ => ∑ s ∈ range (σ γ), I γ s) ≤
      ∑ s ∈ range H, ∑ γ' : Word d s, Hist.mu P root s γ' * J s γ' := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  set g : ∀ s, Word d s → ℝ := fun s γ' => Hist.mu P root s γ' * J s γ'
  have hg : ∀ s γ', 0 ≤ g s γ' := fun s γ' => mul_nonneg (Hist.mu_nonneg _ _ _ _) (hJ s γ')
  -- pointwise
  have hpt : ∀ γ : Word d H, ∑ s ∈ range (σ γ), I γ s ≤
      ∑ s ∈ range H, (if h : s ≤ H then ((d : ℝ) ^ s) * g s (pre γ s h) else 0) := by
    intro γ
    calc ∑ s ∈ range (σ γ), I γ s
        ≤ ∑ s ∈ range (σ γ), (if h : s ≤ H then ((d : ℝ) ^ s) * g s (pre γ s h) else 0) := by
          refine sum_le_sum fun s hs => ?_
          have hs' := mem_range.1 hs
          have hsH : s ≤ H := by have := hσ γ; omega
          rw [dif_pos hsH]
          have h1 := hpre γ s hs'
          have h2 := hlive γ s hs'
          have hmu : Hist.mu P root s (pre γ s hsH) = ((d : ℝ)⁻¹) ^ s := by
            simp [Hist.mu, h2]
          simp only [g, hmu]
          rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hdR.ne', one_pow, one_mul]
          exact h1
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (hσ γ)) fun s _ _ => by
          split_ifs
          · exact mul_nonneg (pow_nonneg hdR.le _) (hg _ _)
          · exact le_rfl
  unfold FinFilt.E
  calc ∑ γ, (wordFilt d H hd).p γ * ∑ s ∈ range (σ γ), I γ s
      ≤ ∑ γ : Word d H, ((d : ℝ)⁻¹) ^ H * ∑ s ∈ range H,
          (if h : s ≤ H then ((d : ℝ) ^ s) * g s (pre γ s h) else 0) :=
        sum_le_sum fun γ _ => mul_le_mul_of_nonneg_left (hpt γ) ((wordFilt d H hd).p_pos γ).le
    _ = ∑ s ∈ range H, ((d : ℝ)⁻¹) ^ H * ((d : ℝ) ^ s) *
          ∑ γ : Word d H, (if h : s ≤ H then g s (pre γ s h) else 0) := by
        simp only [mul_sum]
        rw [sum_comm]
        refine sum_congr rfl fun s _ => sum_congr rfl fun γ _ => ?_
        split_ifs <;> ring
    _ = ∑ s ∈ range H, ∑ γ' : Word d s, g s γ' := by
        refine sum_congr rfl fun s hs => ?_
        have hsH : s ≤ H := (mem_range.1 hs).le
        obtain ⟨k, rfl⟩ : ∃ k, H = s + k := ⟨H - s, by omega⟩
        have e : ∑ γ : Word d (s + k), (if h : s ≤ s + k then g s (pre γ s h) else 0) =
            ∑ γ : Word d (s + k), g s (pre γ s (by omega)) :=
          sum_congr rfl fun γ _ => by rw [dif_pos (by omega)]
        rw [e]
        have h2 := sum_pre (g s) k
        rw [show ∑ γ : Word d (s + k), g s (pre γ s (by omega)) =
            ∑ γ : Word d (s + k), g s (fun i => γ (Fin.castLE (Nat.le_add_right s k) i)) from rfl,
          h2, ← mul_assoc]
        have h3 : ((d : ℝ)⁻¹) ^ (s + k) * (d : ℝ) ^ s * (d : ℝ) ^ k = 1 := by
          rw [inv_pow, pow_add]; field_simp
        rw [h3, one_mul]

end CriticalCounting.Walks.Prop31.Away
