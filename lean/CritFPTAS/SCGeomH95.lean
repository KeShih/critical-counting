import CritFPTAS.SCGeomShape

/-!
# Probe 3, track GEOM (Lean leg), part 4: H95 per shape on the ADL

**SC-GEOMETRY port (obligation `scgeom`, 2026-12-23).** Verbatim port of the probe-3 module
`Probe3GEOMH95.lean` (sha256 `f33012ab5f87b2aa61a03593ae996d33a9d7f2da6dda9e6bb3caceef5dd93f18`, GEOM-lean.md §1), proofs unchanged; namespace
`CritFPTAS.Probe3GEOM` → `CritFPTAS.SCGeom` (GEOM-VERDICT §6.1 G-4: the engine goes to the root ADL
namespace `SCGen`, the per-shape and class theorems to `SCGeom`), imports renamed. Design log:
`formalization/reports/SCGEOM-design.md`. The original probe report references below are kept.

Report: `reports/simplify/probe3/GEOM-lean.md`.  Outside the root.  **FORMAL-COND**.

`geometry.md:95–99`: "The full positive mass of a component is bounded by `C^k d^{−cM} Z` if its
cycle has at least three vertices … If the cycle has `l ≥ 3` vertices, retain a pair with the sum
of lengths at most `2/l` times the total cycle length.  For the other cycle vertices use the
incoming estimate in the scalar case and the two oriented estimates in the determinant case as in
(G6).  Their lengths total at least a third of the cycle length, proving the assertion."

* `rotate_listing` — any arrow of a listed cycle can be made the retained arrow `last → 0` of the
  root `cycMass_fwd`/`cycMass_bwd`/`adl_component` (a vertex-level form of the root
  `cycMass_rotate`).
* `sum_filter_lt_rotate`, `sum_split_ends` — index bookkeeping on `Fin (m+2)`.
* `h95_shape` — the per-shape bound: `mass ≤ C_f^{|T|}·C_pair·C_s·Z·d^{−(γ/6)M}`.  The cheap pair
  is chosen **inside** the proof (`cheap_pair`), so the hypotheses are uniform over the cycle
  vertices.  Ordinariness and (G9) are not used.

Named hypotheses (all vertex-indexed, so independent of the listing):
`hP` (the pair bound (G3)₁ for every cycle arrow, `geometry.md:38`, `:58` "each match has the pair
bound (G3)"), `hb` (fixed previous label, the cost of summing the next is `C d^{−γ r_next}`,
`geometry.md:58`; scalar cycles: `r ≡ 0` with the backward (G4), `:53`), `ha` (in reverse order
the input bound is `C d^{−γ s_prev}`, `geometry.md:58`; scalar: (G4)₁ `:51` with `s = m`), `hsup`
(every test `≤ C`, `geometry.md:49`), `hrs` (`m ≤ r + s`, `geometry.md:58`, `:73`), `haoff`,
`haoffr` ((G4)₁ off the cycle, `geometry.md:51`).
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.SCGeom

open Finset CritFPTAS.SCGen

variable {ι Λ : Type*} [Fintype ι] [DecidableEq ι] [Fintype Λ] [DecidableEq Λ]

theorem finRotate_eq_add_one {n : ℕ} (k : Fin (n + 3)) : finRotate (n + 3) k = k + 1 :=
  finRotate_succ_apply k

/-- **Rotating a cycle listing**: for any `k₀`, the listing `c' k = c (k + k₀ + 1)` lists the same
cycle with the arrow `c k₀ → c (k₀+1)` as its last arrow `c' last → c' 0`. -/
theorem rotate_listing (D : Diagram ι Λ) {n : ℕ} (c : Fin (n + 3) ↪ ι)
    (hc : ∀ k, D.π (c k) = c (finRotate (n + 3) k)) (k₀ : Fin (n + 3)) :
    ∃ c' : Fin (n + 3) ↪ ι, (∀ k, D.π (c' k) = c' (finRotate (n + 3) k)) ∧
      c' (Fin.last (n + 2)) = c k₀ ∧ c' 0 = c (finRotate (n + 3) k₀) ∧
      univ.map c' = univ.map c := by
  let f : Fin (n + 3) → ι := fun k => c (k + (k₀ + 1))
  have hf : Function.Injective f := by
    intro a b h
    have := c.injective h
    exact add_right_cancel this
  refine ⟨⟨f, hf⟩, ?_, ?_, ?_, ?_⟩
  · intro k
    show D.π (c (k + (k₀ + 1))) = c (finRotate (n + 3) k + (k₀ + 1))
    rw [hc, finRotate_eq_add_one, finRotate_eq_add_one]
    congr 1; exact add_right_comm k (k₀ + 1) 1
  · show c (Fin.last (n + 2) + (k₀ + 1)) = c k₀
    have h1 : Fin.last (n + 2) + 1 = 0 := Fin.last_add_one _
    congr 1
    calc Fin.last (n + 2) + (k₀ + 1) = (Fin.last (n + 2) + 1) + k₀ := by
          rw [add_comm k₀ 1, ← add_assoc]
      _ = k₀ := by rw [h1, zero_add]
  · show c (0 + (k₀ + 1)) = c (finRotate (n + 3) k₀)
    rw [zero_add, finRotate_eq_add_one]
  · ext v
    simp only [mem_map, mem_univ, true_and]
    constructor
    · rintro ⟨k, rfl⟩; exact ⟨k + (k₀ + 1), rfl⟩
    · rintro ⟨k, rfl⟩
      refine ⟨k - (k₀ + 1), ?_⟩
      show c (k - (k₀ + 1) + (k₀ + 1)) = c k
      rw [sub_add_cancel]

/-- `Σ_{k < m} g(k+1) = Σ_{1 ≤ k ≤ m} g(k)` on `Fin (m+2)`. -/
theorem sum_filter_lt_rotate {m : ℕ} (g : Fin (m + 2) → ℝ) :
    ∑ k ∈ univ.filter (fun k : Fin (m + 2) => (k : ℕ) < m), g (finRotate (m + 2) k) =
      ∑ k ∈ univ.filter (fun k : Fin (m + 2) => 1 ≤ (k : ℕ) ∧ (k : ℕ) ≤ m), g k := by
  refine Finset.sum_nbij' (fun k => finRotate (m + 2) k) (fun k => (finRotate (m + 2)).symm k)
    ?_ ?_ ?_ ?_ ?_
  · intro k hk
    simp only [coe_filter, mem_filter, mem_univ, true_and, Set.mem_setOf_eq] at hk ⊢
    have hne : k ≠ Fin.last (m + 1) := by
      intro e; rw [e, Fin.val_last] at hk; omega
    rw [coe_finRotate_of_ne_last hne]
    omega
  · intro k hk
    simp only [coe_filter, mem_filter, mem_univ, true_and, Set.mem_setOf_eq] at hk ⊢
    set k' := (finRotate (m + 2)).symm k with hk'
    have hk'k : finRotate (m + 2) k' = k := by rw [hk']; exact Equiv.apply_symm_apply _ _
    have hne : k' ≠ Fin.last (m + 1) := by
      intro e
      rw [e, finRotate_last] at hk'k
      rw [← hk'k] at hk
      simp at hk
    have := coe_finRotate_of_ne_last hne
    rw [hk'k] at this
    omega
  · intro k _; exact Equiv.symm_apply_apply _ _
  · intro k _; exact Equiv.apply_symm_apply _ _
  · intro k _; rfl

/-- `Σ_k g k = g 0 + g last + Σ_{1 ≤ k ≤ m} g k` on `Fin (m+2)`. -/
theorem sum_split_ends {m : ℕ} (g : Fin (m + 2) → ℝ) :
    ∑ k, g k = g 0 + g (Fin.last (m + 1)) +
      ∑ k ∈ univ.filter (fun k : Fin (m + 2) => 1 ≤ (k : ℕ) ∧ (k : ℕ) ≤ m), g k := by
  rw [← sum_filter_add_sum_filter_not univ (fun k : Fin (m + 2) => 1 ≤ (k : ℕ) ∧ (k : ℕ) ≤ m)]
  have h0l : (0 : Fin (m + 2)) ≠ Fin.last (m + 1) := by
    intro e; have := congrArg Fin.val e; simp at this
  have e : univ.filter (fun k : Fin (m + 2) => ¬ (1 ≤ (k : ℕ) ∧ (k : ℕ) ≤ m)) =
      {0, Fin.last (m + 1)} := by
    ext k
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, Fin.ext_iff,
      Fin.val_zero, Fin.val_last]
    have := k.isLt
    omega
  rw [e, sum_pair h0l]
  ring

/-- **H95 per shape** (`geometry.md:95–99`): a component whose cycle has `l = n + 3 ≥ 3` vertices.
The conclusion decays at rate `γ/6` in the total length `M = Σ_{v ∈ T} m_v`, with `Z` to the
first power. -/
theorem h95_shape {γ L Cf Cs Cpair : ℝ} (hγ : 0 ≤ γ) (hL : 0 ≤ L) (hCf : 1 ≤ Cf)
    (hCs : 0 ≤ Cs) (hCpair : 0 ≤ Cpair)
    (D : Diagram ι Λ) (hD : D.Pos) (ℓ₀ : Λ) {T : Finset ι} {n : ℕ} (c : Fin (n + 3) ↪ ι)
    (hc : ∀ k, D.π (c k) = c (finRotate (n + 3) k)) (hT : D.Closed T) (hcT : univ.map c ⊆ T)
    (hper : ∀ v ∈ T, D.Periodic v → v ∈ univ.map c)
    (m r s : ι → ℝ) (hm : ∀ v, 0 ≤ m v) (hrs : ∀ v ∈ univ.map c, m v ≤ r v + s v)
    (Z : ℝ) (hZ : 0 ≤ Z)
    (aoff : ι → ℝ) (haoff : ∀ v ∈ T \ univ.map c, D.FwdBd v (aoff v))
    (haoffr : ∀ v ∈ T \ univ.map c, aoff v ≤ Cf * dneg L (γ * m v))
    (hP : ∀ v ∈ univ.map c, ∑ ℓ, ∑ ℓ', D.μ v ℓ * D.A v ℓ ℓ' * D.μ (D.π v) ℓ' ≤ Cpair * Z)
    (hb : ∀ v ∈ univ.map c, ∀ ℓ, ∑ ℓ', D.A v ℓ ℓ' * D.μ (D.π v) ℓ' ≤
      Cf * dneg L (γ * r (D.π v)))
    (ha : ∀ v ∈ univ.map c, ∀ ℓ', ∑ ℓ, D.μ v ℓ * D.A v ℓ ℓ' ≤ Cf * dneg L (γ * s v))
    (hsup : ∀ v ∈ univ.map c, ∀ ℓ ℓ', D.A v ℓ ℓ' ≤ Cs) :
    D.massOn ℓ₀ T ≤ Cf ^ T.card * Cpair * Cs * Z * dneg L (γ / 6 * ∑ v ∈ T, m v) := by
  have : Nonempty Λ := ⟨ℓ₀⟩
  -- the cheap pair, rotated to the retained arrow
  obtain ⟨k₀, hk₀, hk₀'⟩ := cheap_pair (fun k => m (c k))
  obtain ⟨c', hc', hlast, hzero, hmap⟩ := rotate_listing D c hc k₀
  set cyc := univ.map c with hcyc
  have hmem : ∀ k, c' k ∈ cyc := fun k => by rw [← hmap]; exact mem_map_of_mem _ (mem_univ k)
  have hcT' : univ.map c' ⊆ T := hmap ▸ hcT
  have hper' : ∀ v ∈ T, D.Periodic v → v ∈ univ.map c' := fun v hv hp => hmap ▸ hper v hv hp
  have haoff' : ∀ v ∈ T \ univ.map c', D.FwdBd v (aoff v) := fun v hv => haoff v (hmap ▸ hv)
  -- apply the root `adl_component`, cycle of length (n+1)+2
  have hcomp := adl_component D hD ℓ₀ hT (m := n + 1) c' hc' hcT' hper' aoff haoff'
    (P := Cpair * Z) (s := Cs) (s' := Cs)
    (fun k => Cf * dneg L (γ * s (c' k)))
    (fun k => Cf * dneg L (γ * r (c' (finRotate (n + 3) k))))
    (fun k _ => by rw [← hc' k]; exact hP _ (hmem k))
    (fun k _ ℓ => by rw [← hc' k]; exact hb _ (hmem k) ℓ)
    (fun k _ ℓ ℓ' => hsup _ (hmem k) ℓ ℓ')
    (fun k _ _ ℓ' => ha _ (hmem k) ℓ')
    (fun k _ ℓ ℓ' => hsup _ (hmem k) ℓ ℓ')
  -- the free vertices
  set F := univ.filter (fun k : Fin (n + 1 + 2) => 1 ≤ (k : ℕ) ∧ (k : ℕ) ≤ n + 1) with hF
  set Fr := univ.filter (fun k : Fin (n + 1 + 2) => (k : ℕ) < n + 1) with hFr
  have hprodb : ∏ k ∈ Fr, Cf * dneg L (γ * r (c' (finRotate (n + 3) k))) ≤
      Cf ^ (n + 3) * dneg L (γ * ∑ k ∈ F, r (c' k)) := by
    rw [prod_mul_distrib, prod_const, prod_dneg, ← mul_sum]
    have e := sum_filter_lt_rotate (m := n + 1) (fun k => r (c' k))
    rw [e]
    refine mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hCf ?_) (dneg_pos _ _).le
    exact (card_le_univ _).trans (by simp)
  have hproda : ∏ k ∈ F, Cf * dneg L (γ * s (c' k)) ≤
      Cf ^ (n + 3) * dneg L (γ * ∑ k ∈ F, s (c' k)) := by
    rw [prod_mul_distrib, prod_const, prod_dneg, ← mul_sum]
    refine mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hCf ?_) (dneg_pos _ _).le
    exact (card_le_univ _).trans (by simp)
  have hb0 : 0 ≤ ∏ k ∈ Fr, Cf * dneg L (γ * r (c' (finRotate (n + 3) k))) :=
    prod_nonneg fun k _ => mul_nonneg (by linarith) (dneg_pos _ _).le
  have ha0 : 0 ≤ ∏ k ∈ F, Cf * dneg L (γ * s (c' k)) :=
    prod_nonneg fun k _ => mul_nonneg (by linarith) (dneg_pos _ _).le
  set Mf := ∑ k ∈ F, m (c' k) with hMf
  have hrsF : Mf ≤ ∑ k ∈ F, r (c' k) + ∑ k ∈ F, s (c' k) := by
    rw [← sum_add_distrib]; exact sum_le_sum fun k _ => hrs _ (hmem k)
  have hCfn : 1 ≤ Cf ^ (n + 3) := one_le_pow₀ hCf
  have hsqrt : Real.sqrt ((Cpair * Z * (∏ k ∈ Fr, Cf * dneg L (γ * r (c' (finRotate (n + 3) k))))
      * Cs) * (Cpair * Z * Cs * ∏ k ∈ F, Cf * dneg L (γ * s (c' k)))) ≤
      Cpair * Z * Cs * Cf ^ (n + 3) * dneg L (γ / 2 * Mf) := by
    have hX : (Cpair * Z * (∏ k ∈ Fr, Cf * dneg L (γ * r (c' (finRotate (n + 3) k)))) * Cs) *
        (Cpair * Z * Cs * ∏ k ∈ F, Cf * dneg L (γ * s (c' k))) ≤
        (Cpair * Z * Cs * Cf ^ (n + 3) * dneg L (γ / 2 * Mf)) ^ 2 := by
      have e1 : (Cpair * Z * (∏ k ∈ Fr, Cf * dneg L (γ * r (c' (finRotate (n + 3) k)))) * Cs) *
          (Cpair * Z * Cs * ∏ k ∈ F, Cf * dneg L (γ * s (c' k))) =
          (Cpair * Z * Cs) ^ 2 * ((∏ k ∈ Fr, Cf * dneg L (γ * r (c' (finRotate (n + 3) k)))) *
            ∏ k ∈ F, Cf * dneg L (γ * s (c' k))) := by ring
      have e2 : (Cpair * Z * Cs * Cf ^ (n + 3) * dneg L (γ / 2 * Mf)) ^ 2 =
          (Cpair * Z * Cs) ^ 2 * ((Cf ^ (n + 3)) ^ 2 * dneg L (γ * Mf)) := by
        have : dneg L (γ / 2 * Mf) ^ 2 = dneg L (γ * Mf) := by
          rw [sq, ← dneg_add]; congr 1; ring
        rw [mul_pow, this]; ring
      rw [e1, e2]
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      calc (∏ k ∈ Fr, Cf * dneg L (γ * r (c' (finRotate (n + 3) k)))) *
            ∏ k ∈ F, Cf * dneg L (γ * s (c' k))
          ≤ (Cf ^ (n + 3) * dneg L (γ * ∑ k ∈ F, r (c' k))) *
            (Cf ^ (n + 3) * dneg L (γ * ∑ k ∈ F, s (c' k))) :=
            mul_le_mul hprodb hproda ha0 (mul_nonneg (by linarith) (dneg_pos _ _).le)
        _ = (Cf ^ (n + 3)) ^ 2 *
            dneg L (γ * (∑ k ∈ F, r (c' k) + ∑ k ∈ F, s (c' k))) := by
            rw [mul_add, dneg_add]; ring
        _ ≤ (Cf ^ (n + 3)) ^ 2 * dneg L (γ * Mf) :=
            mul_le_mul_of_nonneg_left (dneg_anti hL (mul_le_mul_of_nonneg_left hrsF hγ))
              (sq_nonneg _)
    calc Real.sqrt _ ≤ Real.sqrt ((Cpair * Z * Cs * Cf ^ (n + 3) * dneg L (γ / 2 * Mf)) ^ 2) :=
          Real.sqrt_le_sqrt hX
      _ = _ := Real.sqrt_sq (mul_nonneg (by positivity) (dneg_pos _ _).le)
  -- the trees
  have h0 : ∀ v ∈ T \ univ.map c', 0 ≤ aoff v := fun v hv => fwdBd_nonneg D hD ℓ₀ (haoff' v hv)
  have hprodT : ∏ v ∈ T \ univ.map c', aoff v ≤
      Cf ^ (T \ cyc).card * dneg L (γ * ∑ v ∈ T \ cyc, m v) := by
    rw [hmap]; exact prod_aoff_le aoff m (fun v hv => h0 v (hmap ▸ hv)) haoffr
  -- lengths
  have hMcyc : ∑ v ∈ cyc, m v = ∑ k, m (c' k) := by
    rw [← hmap]; exact sum_map _ _ _
  have hMcyc' : ∑ v ∈ cyc, m v = ∑ k, m (c k) := by rw [hcyc]; exact sum_map _ _ _
  have hsplit := sum_split_ends (m := n + 1) (fun k => m (c' k))
  have hpair : m (c' 0) + m (c' (Fin.last (n + 2))) = m (c k₀) + m (c (finRotate (n + 3) k₀)) := by
    rw [hzero, hlast]; ring
  have hMcyc0 : 0 ≤ ∑ v ∈ cyc, m v := sum_nonneg fun v _ => hm v
  have hfree : (∑ v ∈ cyc, m v) / 3 ≤ Mf := by
    have h1 := hk₀' (by rw [← hMcyc']; exact hMcyc0)
    rw [← hMcyc'] at h1
    have h2 : ∑ k, m (c' k) = m (c' 0) + m (c' (Fin.last (n + 1 + 1))) + Mf := hsplit
    have h3 : (Fin.last (n + 1 + 1) : Fin (n + 3)) = Fin.last (n + 2) := rfl
    rw [h3] at h2
    linarith
  have hMoff0 : 0 ≤ ∑ v ∈ T \ cyc, m v := sum_nonneg fun v _ => hm v
  have hcard : (T \ cyc).card + (n + 3) = T.card := by
    have := card_sdiff_add_card_eq_card hcT
    rw [hcyc, card_map, card_univ, Fintype.card_fin] at this
    exact this
  have hMT : ∑ v ∈ T, m v = ∑ v ∈ T \ cyc, m v + ∑ v ∈ cyc, m v := (sum_sdiff hcT).symm
  -- assemble
  have hprodT0 : 0 ≤ ∏ v ∈ T \ univ.map c', aoff v := prod_nonneg h0
  calc D.massOn ℓ₀ T
      ≤ (∏ v ∈ T \ univ.map c', aoff v) * Real.sqrt ((Cpair * Z *
          (∏ k ∈ Fr, Cf * dneg L (γ * r (c' (finRotate (n + 3) k)))) * Cs) *
          (Cpair * Z * Cs * ∏ k ∈ F, Cf * dneg L (γ * s (c' k)))) := hcomp
    _ ≤ (Cf ^ (T \ cyc).card * dneg L (γ * ∑ v ∈ T \ cyc, m v)) *
          (Cpair * Z * Cs * Cf ^ (n + 3) * dneg L (γ / 2 * Mf)) :=
        mul_le_mul hprodT hsqrt (Real.sqrt_nonneg _)
          (mul_nonneg (pow_nonneg (by linarith) _) (dneg_pos _ _).le)
    _ = Cf ^ ((T \ cyc).card + (n + 3)) * Cpair * Cs * Z *
          dneg L (γ * ∑ v ∈ T \ cyc, m v + γ / 2 * Mf) := by
        rw [dneg_add, pow_add]; ring
    _ ≤ Cf ^ T.card * Cpair * Cs * Z * dneg L (γ / 6 * ∑ v ∈ T, m v) := by
        rw [hcard]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply dneg_anti hL
        rw [hMT]
        nlinarith

end CritFPTAS.SCGeom
