import CritFPTAS.SCTransportStmts

/-!
# SC-TRANSPORT-A node [Q4O] `q4_overlap`: proof from [V] and [Q4F]

`q4_overlap_proof hd h_v_bundle_node h_q4_floor : Q4OStmt d`, where `Q4OStmt d` is the Prop form
of the frozen node `SCTransport.q4_overlap` (`SCTransportNodes.lean:268`, sha `bc8fbc2d…`,
statement-review round-1 order `∃ c₀s, ∀ c₀ ≤ c₀s, ∀ B C₀, ∃ N`). The two `may_assume` statements
of report §14 are the explicit hypotheses `VStmt d` ([V] `v_bundle_node`) and `Q4FStmt d`
([Q4F] `q4_floor`). Source: transport.md §2, after (Q4): "The support overlap in (Q2) holds even
in neighborhoods of radius `5R+C` of these sites, for `H` large relative to the fixed neighbor
comparison exponent."

**Proof.** Write `a = log d`, `ℓ = log C_V` (`C_V ≥ 1` the neighbour constant of [V] at `C_h`),
`u = −log V(z)` and `X = 2^k`. Put `c₀* = a/(10(2a + ρℓ))`, so `c₀ ≤ c₀*` gives
`H a = a/(10c₀) ≥ 2a + ρℓ` (`H = 1/(10c₀)`, i.e. `H − ρ log_d C_V ≥ 2`). For `k ∈ T` pick `z'`
within `m = ρX + C₀` of `z` with a positive (Q4) majorant. Neighbour comparison along the walk,
both ways, gives `|log V(z) − log V(z')| ≤ mℓ`. The indicator of `q4Maj` gives
`log V(z') ≤ −H a X`, and [Q4F] gives `log V(z') ≥ −C_F a X`. Hence
* `2aX ≤ u + C₀ℓ` (upper end of the window), and
* `u − C₀ℓ ≤ (C_F a + ρℓ) X` (lower end).
Counting (`card_le_of_window`): if `u ≤ 3C₀ℓ` every `X ≤ 2C₀ℓ/a`; otherwise
`u + C₀ℓ < 2(u − C₀ℓ)` and any two active `k, k'` have `2^{k'−k} < (C_F a + ρℓ)/a`. So
`T ⊆ [min T, min T + K]` with `K = max ⌈2C₀ℓ/a⌉₊ ⌈(C_F a + ρℓ)/a⌉₊`, and `N = K + 1`
depends only on `d, C_h, ρ, c₀, B, C₀`.

Imports only the sorry-free `SCTransportStmts`. AI work, not human-reviewed.
-/

namespace CritFPTAS
namespace SCTransport

open Finset Walks

namespace Q4OAux

/-- Iterated neighbour comparison: if `f x ≤ C f y` on every edge, then `f u ≤ C^{|p|} f v`
along every walk `p : u → v`. (Same proof as the private helper of the parallel [Q4F] file,
which is not importable here.) -/
lemma le_pow_length_mul {V : Type*} {G : SimpleGraph V} {f : V → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hadj : ∀ x y, G.Adj x y → f x ≤ C * f y) {u v : V} (p : G.Walk u v) :
    f u ≤ C ^ p.length * f v := by
  induction p with
  | nil => simp
  | @cons a b c hab p ih =>
      rw [SimpleGraph.Walk.length_cons, pow_succ]
      calc f a ≤ C * f b := hadj _ _ hab
        _ ≤ C * (C ^ p.length * f c) := mul_le_mul_of_nonneg_left ih hC
        _ = C ^ p.length * C * f c := by ring

/-- Two-sided comparison within graph distance `m`: `f z ≤ C^m f z'` and `f z' ≤ C^m f z`. -/
lemma nearBy_compare {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {f : V → ℝ} {C : ℝ} (hC : 1 ≤ C) (hf : ∀ x, 0 < f x)
    (hadj : ∀ x y, G.Adj x y → f x ≤ C * f y) {m : ℕ} {z z' : V} (hn : nearBy G m z z') :
    f z ≤ C ^ m * f z' ∧ f z' ≤ C ^ m * f z := by
  obtain ⟨p, hp⟩ := hn
  have hC0 : 0 ≤ C := by linarith
  have hpow : C ^ p.length ≤ C ^ m := pow_le_pow_right₀ hC hp
  have h1 := le_pow_length_mul hC0 hadj p
  have h2 := le_pow_length_mul hC0 hadj p.reverse
  rw [SimpleGraph.Walk.length_reverse] at h2
  exact ⟨h1.trans (mul_le_mul_of_nonneg_right hpow (hf z').le),
    h2.trans (mul_le_mul_of_nonneg_right hpow (hf z).le)⟩

/-- A positive (Q4) majorant forces its indicator: `V(z) ≤ d^{-2^k/(10c₀)}`. -/
lemma ind_of_q4Maj_pos {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {d : ℕ} {c₀ : ℝ} {B : ℕ} {h W : V → ℝ} {S : Finset V} {k : ℕ} {z : V}
    (hpos : 0 < q4Maj G d c₀ B h W S k z) :
    Vfun G d h W z ≤ (d : ℝ) ^ (-((2 : ℝ) ^ k) / (10 * c₀)) := by
  by_contra hc
  unfold q4Maj at hpos
  rw [if_neg hc, mul_zero, zero_mul] at hpos
  exact lt_irrefl _ hpos

/-- **Dyadic window count.** If every `k ∈ T` satisfies `2a·2^k ≤ u + c` and
`u − c ≤ M·2^k` (with `a > 0`), then `|T| ≤ max ⌈2c/a⌉₊ ⌈M/a⌉₊ + 1`. -/
lemma card_le_of_window {a u c M : ℝ} (ha : 0 < a) (T : Finset ℕ)
    (hup : ∀ k ∈ T, 2 * a * (2 : ℝ) ^ k ≤ u + c) (hlo : ∀ k ∈ T, u - c ≤ M * (2 : ℝ) ^ k) :
    T.card ≤ max ⌈2 * c / a⌉₊ ⌈M / a⌉₊ + 1 := by
  set K₁ := ⌈2 * c / a⌉₊ with hK₁
  set K₂ := ⌈M / a⌉₊ with hK₂
  set K := max K₁ K₂ with hK
  -- any two active indices are within `K`
  have hgap : ∀ k ∈ T, ∀ k' ∈ T, k' ≤ k + K := by
    intro k hk k' hk'
    have hu' := hup k' hk'
    have hl := hlo k hk
    have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    by_cases hu3 : u ≤ 3 * c
    · -- bounded scale: `2^{k'} ≤ 2c/a < 2^{K₁}`
      have hX : (2 : ℝ) ^ k' ≤ 2 * c / a := by
        rw [le_div_iff₀ ha]; nlinarith
      have hK1 : 2 * c / a < (2 : ℝ) ^ K₁ := by
        calc 2 * c / a ≤ (K₁ : ℝ) := Nat.le_ceil _
          _ < ((2 ^ K₁ : ℕ) : ℝ) := by exact_mod_cast (Nat.lt_two_pow_self : K₁ < 2 ^ K₁)
          _ = (2 : ℝ) ^ K₁ := by push_cast; rfl
      have hlt : k' < K₁ :=
        (pow_lt_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 (hX.trans_lt hK1)
      have : K₁ ≤ K := le_max_left _ _
      omega
    · -- bounded ratio: `a 2^{k'} < M 2^k ≤ a 2^{K₂ + k}`
      rw [not_le] at hu3
      have hM : M / a < (2 : ℝ) ^ K₂ := by
        calc M / a ≤ (K₂ : ℝ) := Nat.le_ceil _
          _ < ((2 ^ K₂ : ℕ) : ℝ) := by exact_mod_cast (Nat.lt_two_pow_self : K₂ < 2 ^ K₂)
          _ = (2 : ℝ) ^ K₂ := by push_cast; rfl
      have hM' : M < a * (2 : ℝ) ^ K₂ := by
        rw [div_lt_iff₀ ha] at hM; linarith
      have h1 : a * (2 : ℝ) ^ k' < M * (2 : ℝ) ^ k := by nlinarith
      have h2 : M * (2 : ℝ) ^ k < a * (2 : ℝ) ^ (K₂ + k) := by
        rw [pow_add]
        have := mul_lt_mul_of_pos_right hM' h2k
        linarith
      have h3 : (2 : ℝ) ^ k' < (2 : ℝ) ^ (K₂ + k) := by
        have := h1.trans h2
        exact lt_of_mul_lt_mul_left this ha.le
      have hlt : k' < K₂ + k := (pow_lt_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 h3
      have : K₂ ≤ K := le_max_right _ _
      omega
  rcases T.eq_empty_or_nonempty with hT | hT
  · simp [hT]
  · set k₀ := T.min' hT
    have hsub : T ⊆ Finset.Icc k₀ (k₀ + K) := by
      intro k' hk'
      rw [Finset.mem_Icc]
      exact ⟨T.min'_le k' hk', hgap k₀ (T.min'_mem hT) k' hk'⟩
    calc T.card ≤ (Finset.Icc k₀ (k₀ + K)).card := Finset.card_le_card hsub
      _ = K + 1 := by rw [Nat.card_Icc]; omega

end Q4OAux

/-- **[Q4O]** from [V] and [Q4F] (proof of the frozen node `q4_overlap`). transport.md §2, after
(Q4): "The support overlap in (Q2) holds even in neighborhoods of radius `5R+C` of these sites, for
`H` large relative to the fixed neighbor comparison exponent." Constants:
`c₀* = log d / (10 (2 log d + ρ log C_V))` (depends on `d, C_h, ρ`), and
`N = max ⌈2C₀ log C_V / log d⌉₊ ⌈(C_F log d + ρ log C_V)/log d⌉₊ + 1` with `C_F` the constant of
[Q4F] at `(C_h, B, c₀)`. -/
theorem q4_overlap_proof {d : ℕ} (hd : 2 ≤ d) (h_v_bundle_node : VStmt d)
    (h_q4_floor : Q4FStmt d) : Q4OStmt d := by
  intro Ch ρ
  obtain ⟨CV, hCV, HV⟩ := h_v_bundle_node Ch
  have hd1 : (1 : ℝ) < d := by exact_mod_cast (show 1 < d by omega)
  have hd0 : (0 : ℝ) < d := by linarith
  set a := Real.log d with ha_def
  have ha : 0 < a := Real.log_pos hd1
  set ℓ := Real.log CV with hℓ_def
  have hℓ : 0 ≤ ℓ := Real.log_nonneg hCV
  refine ⟨a / (10 * (2 * a + ρ * ℓ)), by positivity, ?_⟩
  intro c₀ hc₀ hc₀s B C₀
  obtain ⟨CF, hCF, HF⟩ := h_q4_floor Ch B hc₀
  refine ⟨max ⌈2 * ((C₀ : ℝ) * ℓ) / a⌉₊ ⌈(CF * a + ρ * ℓ) / a⌉₊ + 1, ?_⟩
  intro V _ _ G _ hdeg h hh hGh W hW A z T hT
  obtain ⟨hVbd, -, hadj, -⟩ := HV V G hdeg h hh hGh W hW
  have hVpos : ∀ x, 0 < Vfun G d h W x := fun x => (hVbd x).1
  -- `H a ≥ 2a + ρℓ`, from `c₀ ≤ c₀*`
  have hden : 0 < 2 * a + ρ * ℓ := by positivity
  have hH : 2 * a + ρ * ℓ ≤ a / (10 * c₀) := by
    rw [le_div_iff₀ (by positivity)]
    rw [le_div_iff₀ (by positivity)] at hc₀s
    linarith
  have hCV0 : (0 : ℝ) < CV := by linarith
  -- the two ends of the window, for every active scale
  have hwin : ∀ k ∈ T,
      2 * a * (2 : ℝ) ^ k ≤ -Real.log (Vfun G d h W z) + C₀ * ℓ ∧
      -Real.log (Vfun G d h W z) - C₀ * ℓ ≤ (CF * a + ρ * ℓ) * (2 : ℝ) ^ k := by
    intro k hk
    obtain ⟨z', hnear, hpos⟩ := hT k hk
    set X : ℝ := (2 : ℝ) ^ k with hX_def
    have hX0 : 0 ≤ X := by positivity
    set m : ℕ := ρ * 2 ^ k + C₀ with hm_def
    have hm : (m : ℝ) = ρ * X + C₀ := by rw [hm_def, hX_def]; push_cast; ring
    obtain ⟨hzz', hz'z⟩ := Q4OAux.nearBy_compare hCV hVpos hadj hnear
    have hind := Q4OAux.ind_of_q4Maj_pos hpos
    have hfl := HF V G hdeg h hh hGh W hW A k z' hpos
    have hz0 := hVpos z
    have hz'0 := hVpos z'
    have hCm : (0 : ℝ) < CV ^ m := pow_pos hCV0 m
    -- logarithms
    have hlogpow : Real.log (CV ^ m) = (ρ * X + C₀) * ℓ := by
      rw [Real.log_pow, hm]
    have l1 : Real.log (Vfun G d h W z) ≤ (ρ * X + C₀) * ℓ + Real.log (Vfun G d h W z') := by
      have := Real.log_le_log hz0 hzz'
      rwa [Real.log_mul hCm.ne' hz'0.ne', hlogpow] at this
    have l2 : Real.log (Vfun G d h W z') ≤ (ρ * X + C₀) * ℓ + Real.log (Vfun G d h W z) := by
      have := Real.log_le_log hz'0 hz'z
      rwa [Real.log_mul hCm.ne' hz0.ne', hlogpow] at this
    have l3 : Real.log (Vfun G d h W z') ≤ -(X * (a / (10 * c₀))) := by
      have := Real.log_le_log hz'0 hind
      rw [Real.log_rpow hd0] at this
      have e : -(2 : ℝ) ^ k / (10 * c₀) * a = -(X * (a / (10 * c₀))) := by
        rw [hX_def]; ring
      linarith
    have l4 : -(CF * X) * a ≤ Real.log (Vfun G d h W z') := by
      have := Real.log_le_log (Real.rpow_pos_of_pos hd0 _) hfl
      rwa [Real.log_rpow hd0] at this
    have hHX : X * (2 * a + ρ * ℓ) ≤ X * (a / (10 * c₀)) := mul_le_mul_of_nonneg_left hH hX0
    constructor
    · nlinarith
    · nlinarith
  exact Q4OAux.card_le_of_window ha T (fun k hk => (hwin k hk).1) (fun k hk => (hwin k hk).2)

/-- The frozen text of `q4_overlap` (`SCTransportNodes.lean:268`), copied verbatim after its
`{d : ℕ} (hd : 2 ≤ d)`, with the `may_assume` hypotheses `VStmt d` ([V]) and `Q4FStmt d` ([Q4F])
inserted. -/
theorem q4_overlap_frozen {d : ℕ} (hd : 2 ≤ d) (h_v_bundle_node : VStmt d)
    (h_q4_floor : Q4FStmt d) (Ch : ℝ) (ρ : ℕ) : ∃ c₀s : ℝ, 0 < c₀s ∧
    ∀ c₀ : ℝ, 0 < c₀ → c₀ ≤ c₀s → ∀ B C₀ : ℕ, ∃ N : ℕ,
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ (h : V → ℝ), (∀ x, 0 ≤ h x ∧ h x ≤ Ch) →
        (∀ x, ∑ y, greenFn G d x y * h y ≤ Ch) → ∀ (W : V → ℝ), (∀ x, 0 ≤ W x) →
        ∀ (A : Finset V) (z : V) (T : Finset ℕ),
          (∀ k ∈ T, ∃ z' : V, nearBy G (ρ * 2 ^ k + C₀) z z' ∧
            0 < q4Maj G d c₀ B h W (srcSet G d c₀ h W A k) k z') →
          T.card ≤ N :=
  q4_overlap_proof hd h_v_bundle_node h_q4_floor Ch ρ

end SCTransport
end CritFPTAS
