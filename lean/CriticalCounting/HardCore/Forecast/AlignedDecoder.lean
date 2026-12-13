import CriticalCounting.HardCore.Forecast.DyadicReindex
import CriticalCounting.HardCore.Gram.SeedFactor

/-!
# Aligned restrictions of the actual midpoint decoder

The tag is an assignment of original seeds, not an event of positive path
probability. A deterministic identity identifies every cell of a decoded
path with a local fill using its actual endpoints. Replacing one block by a
fresh block of seed coordinates then gives the exact one-cell bridge law
before any screen. Neither a survival normalization nor a division by a
transition probability enters the transport.

Integration notes (review). Status: exact bookkeeping, no physical estimate, no cost model. This module ties the seed-coordinate reindexing of DyadicReindex.lean to the decoder of Seeds/Dyadic.lean. Fix a level r. (i) decode_grid: on actual seed vectors, the decoded path at every multiple of 2^(r+1) in [0, 2^b] depends only on the tag (the raw coarse seeds, including the terminal seed). (ii) decoded_window: each cell of length 2^(r+1) of a decoded path is the fill of its own endpoints. (iii) decoded_replacement: replacing block j of any σ by the block of any τ decodes, on cell j, to the fill with σ's actual endpoints and τ's interior. (iv) block_bridge_law / nominal_block_law: under the original, unscreened block marginal blockLaw, and for every base σ and every prescribed p (including weight zero), K(s_a, s_{a+w}) · P_z(window = p) = [endpoints agree] · pathW. (v) block_kernel_pos: K > 0 at the actual endpoints, so (iv) is the conditional bridge law with no normalisation or division. (vi) cemetery_step: the cemetery is absorbing along actual decoded nominal paths, including the padding suffix. This closes, for a single block, DyadicReindex's open item on the decoded form of 'the groups give independent endpoint bridges'. It is the bridge clause of dependency-table step 12. Not proved here: that the decoded path outside the replaced cell is unchanged (other blocks kept); the joint product of bridges over all cells of a tag fibre; replacement of several blocks; that replaced and base draws have the same product law; the link of replaceBlock to SignedSwap.flipAt on the block product. Also not proved: any lower bound on K (the e^{-a'L} endpoint screen of step 13); unary/joint screens, chronology encoding, the passing-law density (hdom), discard charges and profile bounds (step 13); the step-14 instantiation of SignedSwap/ReadoutBudget/selector_recovery; the order induction (I)/(II); the LevelBudget glue (step 15); the missing-port domination. 'Exact' refers to identities of finite real sums; nothing here bounds the cost of any computation. Contributed through the Dot helper handoff resumed-forecast-20261213/hc-aligned-decoder/v2 (sha256 7d51ecd2...); source-only receipt, rechecked by the coordinator.
-/

noncomputable section

namespace CriticalCounting.ForecastLayers.Dyadic

open Finset Seeds

section Product

variable {N p w : ℕ} (e : (Fin p ⊕ (Fin p × Fin w)) ≃ Fin N)
  {Ω : Fin N → Type*}

/-- Keep the coarse tag and every block except j. -/
def replaceBlock (σ : ∀ i, Ω i) (j : Fin p) (z : Block e Ω j) : ∀ i, Ω i :=
  (regroup e Ω).symm (tag e σ, Function.update (groups e σ) j z)

theorem replaceBlock_tag (σ : ∀ i, Ω i) (j : Fin p) (z : Block e Ω j) :
    tag e (replaceBlock e σ j z) = tag e σ := by
  have he := (regroup e Ω).apply_symm_apply (tag e σ, Function.update (groups e σ) j z)
  rw [regroup_apply] at he
  exact congrArg Prod.fst he

theorem replaceBlock_group (σ : ∀ i, Ω i) (j : Fin p) (z : Block e Ω j) :
    groups e (replaceBlock e σ j z) j = z := by
  have he := (regroup e Ω).apply_symm_apply (tag e σ, Function.update (groups e σ) j z)
  rw [regroup_apply] at he
  exact (congrFun (congrArg Prod.snd he) j).trans (Function.update_self ..)

/-- Marginal on the original unscreened seed law, including null tag fibres. -/
theorem block_pexp [∀ i, Fintype (Ω i)] [∀ i, DecidableEq (Ω i)]
    {μ : ∀ i, Ω i → ℝ} (hμ1 : ∀ i, ∑ z, μ i z = 1) (j : Fin p)
    (F : Block e Ω j → ℝ) :
    ∑ z, blockLaw e μ j z * F z = pexp μ (fun σ => F (groups e σ j)) := by
  rw [← pexp_coord (sum_blockLaw e hμ1) j F]
  unfold pexp
  symm
  rw [← sum_fiberwise (univ : Finset (∀ i, Ω i)) (tag e)]
  have hp := fun c => pushforward e μ c (fun y => F (y j))
  simp_rw [hp]
  rw [← sum_mul, sum_tagWeight e hμ1, one_mul]

end Product

section Fits

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The restriction to a dyadic window is the fill of its own endpoints. -/
def Fits (D : ℕ → α → α → ℝ → α) (u : ℕ → ℝ) (p : ℕ → α) (a n : ℕ) : Prop :=
  ∀ i ≤ 2 ^ n, fill D u a n (p a) (p (a + 2 ^ n)) (a + i) = p (a + i)

theorem fits_fill (D : ℕ → α → α → ℝ → α) (u : ℕ → ℝ) (a n : ℕ) (y z : α) :
    Fits D u (fill D u a n y z) a n := by
  intro i _
  rw [fill_left, fill_right]

variable {D : ℕ → α → α → ℝ → α} {u u' : ℕ → ℝ} {p p' : ℕ → α}
  {a n k c : ℕ}

/-- The shared midpoint is in both half-windows, including the left endpoint
of the right half. This is the forward direction of fill_succ_iff. -/
theorem Fits.split (h : Fits D u p a (n + 1)) :
    D (a + 2 ^ n) (p a) (p (a + 2 ^ (n + 1))) (u (a + 2 ^ n)) = p (a + 2 ^ n) ∧
    Fits D u p a n ∧ Fits D u p (a + 2 ^ n) n := by
  have hs := (fill_succ_iff D u a n (p a) (p (a + 2 ^ (n + 1))) p).mp h
  refine ⟨hs.1, hs.2.1, ?_⟩
  unfold Fits
  rw [show a + 2 ^ n + 2 ^ n = a + 2 ^ (n + 1) by rw [pow_succ]; omega]
  exact hs.2.2

/-- Restrict the already proved midpoint tests to a smaller aligned window.
No change of seed law and no probability hypothesis on p. -/
theorem Fits.window (h : Fits D u p a n) (ha : 2 ^ n ∣ a) (hc : 2 ^ k ∣ c)
    (hac : a ≤ c) (hend : c + 2 ^ k ≤ a + 2 ^ n) : Fits D u p c k := by
  have hm := ((fill_eq_iff D u n a (p a) (p (a + 2 ^ n)) p ha).mp h).2.2
  exact (fill_eq_iff D u k c (p c) (p (c + 2 ^ k)) p hc).mpr
    ⟨rfl, rfl, fun i hi hi' => hm i (by omega) (by omega)⟩

/-- Agreement of the input streams on the coarse grid determines the path on
that grid. No assumptions about the probability of any endpoint are required. -/
theorem Fits.grid (h : Fits D u p a n) (h' : Fits D u' p' a n)
    (hkn : k ≤ n) (ha : 2 ^ k ∣ a) (hc : 2 ^ k ∣ c)
    (hac : a ≤ c) (hend : c ≤ a + 2 ^ n)
    (hL : p a = p' a) (hR : p (a + 2 ^ n) = p' (a + 2 ^ n))
    (hu : ∀ x, 2 ^ k ∣ x → u x = u' x) : p c = p' c := by
  induction n generalizing a with
  | zero =>
    by_cases he : c = a
    · rw [he]
      exact hL
    · have he' : c = a + 2 ^ 0 := by norm_num at hend ⊢; omega
      rw [he']
      exact hR
  | succ n ih =>
    rcases hkn.eq_or_lt with hk | hk
    · subst k
      by_cases he : c = a
      · rw [he]
        exact hL
      · have hd := Nat.le_of_dvd (show 0 < c - a by omega) (Nat.dvd_sub hc ha)
        rw [show c = a + 2 ^ (n + 1) by omega]
        exact hR
    have hk' : k ≤ n := by omega
    have hm : 2 ^ k ∣ a + 2 ^ n := dvd_add ha (pow_dvd_pow _ hk')
    have hs := h.split
    have hs' := h'.split
    have he : p (a + 2 ^ n) = p' (a + 2 ^ n) := by
      rw [← hs.1, ← hs'.1, hL, hR, hu _ hm]
    by_cases hcm : c ≤ a + 2 ^ n
    · exact ih hs.2.1 hs'.2.1 hk' ha hac hcm hL he
    · have hf : a + 2 ^ n + 2 ^ n = a + 2 ^ (n + 1) := by rw [pow_succ]; omega
      exact ih hs.2.2 hs'.2.2 hk' hm (by omega) (by omega) he (by rw [hf]; exact hR)

end Fits

section Positions

variable {b : ℕ} (r : Fin b)

/-- Time of the left endpoint of cell j. -/
def origin (j : Fin (cells r)) := 2 ^ (r.val + 1) * j.val

theorem origin_dvd (j : Fin (cells r)) : 2 ^ (r.val + 1) ∣ origin r j :=
  dvd_mul_right _ _

theorem origin_le (j : Fin (cells r)) : origin r j + 2 ^ (r.val + 1) ≤ 2 ^ b := by
  have h : (positions r (.inl j)).val + 1 ≤ 2 ^ b := (positions r (.inl j)).isLt
  rw [coarse_pos, Nat.mul_succ] at h
  exact h

theorem grid_index (i : Fin (2 ^ b)) (h : 2 ^ (r.val + 1) ∣ i.val + 1) :
    ∃ j : Fin (cells r), i = positions r (.inl j) := by
  obtain ⟨l, hl⟩ := h
  cases l with
  | zero => rw [mul_zero] at hl; omega
  | succ l =>
    have hm : 2 ^ (r.val + 1) * cells r = 2 ^ b := by
      rw [Nat.mul_comm, ← width r, pack_eq]
    have hj : l < cells r := by
      apply Nat.le_of_mul_le_mul_left _ (show 0 < 2 ^ (r.val + 1) by positivity)
      rw [hm, ← hl]
      exact i.isLt
    refine ⟨⟨l, hj⟩, Fin.ext ?_⟩
    exact Nat.add_right_cancel (hl.trans (coarse_pos r ⟨l, hj⟩).symm)

theorem cell_index (j : Fin (cells r)) (i : Fin (2 ^ b))
    (hl : origin r j < i.val + 1) (hr : i.val + 1 < origin r j + 2 ^ (r.val + 1)) :
    ∃ v : Fin (interior r), i = positions r (.inr (j, v)) := by
  let v : Fin (interior r) := ⟨i.val - origin r j, by have := width r; omega⟩
  refine ⟨v, Fin.ext ?_⟩
  have he := block_pos r j v
  change _ = origin r j + (v.val + 1) at he
  have hv : v.val = i.val - origin r j := rfl
  omega

end Positions

section Decoder

variable {α : Type*} [Fintype α] [DecidableEq α] {Q : ℕ → α → α → ℝ} {x₀ : α} {b : ℕ}
  (r : Fin b) {σ τ : SeedVec Q x₀ b}

theorem decoded_fits (σ : SeedVec Q x₀ b) :
    Fits (dec Q x₀ b) (seedVal Q x₀ b σ) (decodePath Q x₀ b σ) 0 b :=
  fits_fill _ _ 0 b x₀ _

theorem decoded_window (σ : SeedVec Q x₀ b) (j : Fin (cells r)) :
    Fits (dec Q x₀ b) (seedVal Q x₀ b σ) (decodePath Q x₀ b σ)
      (origin r j) (r.val + 1) :=
  (decoded_fits σ).window (dvd_zero _) (origin_dvd r j) (Nat.zero_le _)
    (by simpa using origin_le r j)

theorem seedVal_grid (ht : tag (positions r) σ = tag (positions r) τ)
    (a : ℕ) (ha : 2 ^ (r.val + 1) ∣ a) :
    seedVal Q x₀ b σ a = seedVal Q x₀ b τ a := by
  refine seedVal_congr x₀ b fun i hi => ?_
  obtain ⟨j, rfl⟩ := grid_index r i (hi.symm ▸ ha)
  exact congrFun ht j

theorem decode_grid (ht : tag (positions r) σ = tag (positions r) τ)
    {a : ℕ} (ha : 2 ^ (r.val + 1) ∣ a) (hab : a ≤ 2 ^ b) :
    decodePath Q x₀ b σ a = decodePath Q x₀ b τ a := by
  refine Fits.grid (decoded_fits σ) (decoded_fits τ) (k := r.val + 1)
    r.isLt (dvd_zero _) ha (Nat.zero_le _) (by simpa using hab) ?_ ?_ (seedVal_grid r ht)
  · unfold decodePath
    rw [fill_left, fill_left]
  · unfold decodePath
    rw [fill_right, fill_right, seedVal_grid r ht _ (pow_dvd_pow _ r.isLt)]

theorem seedVal_cell (j : Fin (cells r))
    (hg : groups (positions r) σ j = groups (positions r) τ j)
    (a : ℕ) (ha : origin r j < a) (ha' : a < origin r j + 2 ^ (r.val + 1)) :
    seedVal Q x₀ b σ a = seedVal Q x₀ b τ a := by
  refine seedVal_congr x₀ b fun i hi => ?_
  obtain ⟨v, rfl⟩ := cell_index r j i (by omega) (by omega)
  exact congrFun hg v

/-- Local fill of the actual coarse endpoints, using the fresh interior of τ.
The other blocks of σ and τ can be completely unrelated. -/
theorem decoded_replacement (σ τ : SeedVec Q x₀ b) (j : Fin (cells r)) :
    ∀ i ≤ 2 ^ (r.val + 1),
      decodePath Q x₀ b
        (replaceBlock (positions r) σ j (groups (positions r) τ j)) (origin r j + i) =
      fill (dec Q x₀ b) (seedVal Q x₀ b τ) (origin r j) (r.val + 1)
        (decodePath Q x₀ b σ (origin r j))
        (decodePath Q x₀ b σ (origin r j + 2 ^ (r.val + 1))) (origin r j + i) := by
  let ρ := replaceBlock (positions r) σ j (groups (positions r) τ j)
  have ht : tag (positions r) ρ = tag (positions r) σ := replaceBlock_tag _ _ _ _
  have hg : groups (positions r) ρ j = groups (positions r) τ j :=
    replaceBlock_group _ _ _ _
  have he := origin_le r j
  have hl := decode_grid r ht (origin_dvd r j) (Nat.le_trans (Nat.le_add_right _ _) he)
  have hr := decode_grid r ht (dvd_add (origin_dvd r j) (dvd_refl _)) he
  have hc := fill_congr (dec Q x₀ b) (r.val + 1) (origin r j)
    (decodePath Q x₀ b σ (origin r j)) (decodePath Q x₀ b σ (origin r j + 2 ^ (r.val + 1)))
    (seedVal_cell r j hg)
  intro i hi
  exact (decoded_window r ρ j i hi).symm.trans (by rw [hl, hr, hc])

/-- The replacement draw uses the original (not screened) block marginal.
This is an identity with the kernel multiplied in, including zero-weight paths. -/
theorem block_bridge_law (hQ : ∀ i x y, 0 ≤ Q i x y) (hQ1 : ∀ i x, ∑ y, Q i x y = 1)
    (σ : SeedVec Q x₀ b) (j : Fin (cells r)) (p : ℕ → α) :
    let a := origin r j
    let w := 2 ^ (r.val + 1)
    let s := decodePath Q x₀ b σ
    kprod Q a w (s a) (s (a + w)) *
      (∑ z, blockLaw (positions r) (seedLaw Q x₀ b) j z *
        (if ∀ i ≤ w, decodePath Q x₀ b (replaceBlock (positions r) σ j z) (a + i) = p (a + i)
          then 1 else 0)) =
      (if p a = s a ∧ p (a + w) = s (a + w) then 1 else 0) * pathW Q a w p := by
  intro a w s
  rw [block_pexp (positions r) (sum_seedLaw (Q := Q) x₀ b) j]
  refine Eq.trans ?_ (bridge_law hQ hQ1 x₀ b (r.val + 1) a (s a) (s (a + w)) p
    (origin_dvd r j) (origin_le r j))
  apply congrArg (fun v : ℝ => kprod Q a w (s a) (s (a + w)) * v)
  apply congrArg (pexp (seedLaw Q x₀ b))
  funext τ
  have he := decoded_replacement r σ τ j
  have hiff :
      (∀ i ≤ w, decodePath Q x₀ b
        (replaceBlock (positions r) σ j (groups (positions r) τ j)) (a + i) = p (a + i)) ↔
      (∀ i ≤ w, fill (dec Q x₀ b) (seedVal Q x₀ b τ)
        a (r.val + 1) (s a) (s (a + w)) (a + i) = p (a + i)) :=
    ⟨fun h i hi => (he i hi).symm.trans (h i hi), fun h i hi => (he i hi).trans (h i hi)⟩
  exact if_congr hiff rfl rfl

/-- Actual tag endpoints have positive kernel even if the state is cemetery. -/
theorem block_kernel_pos (hQ : ∀ i x y, 0 ≤ Q i x y) (hQ1 : ∀ i x, ∑ y, Q i x y = 1)
    (σ : SeedVec Q x₀ b) (j : Fin (cells r)) :
    let a := origin r j
    let w := 2 ^ (r.val + 1)
    let s := decodePath Q x₀ b σ
    0 < kprod Q a w (s a) (s (a + w)) := by
  intro a w s
  have hfull : 0 < pathW Q 0 (2 ^ b) s := pathW_decodePath_pos hQ hQ1 x₀ b σ
  have he := pathW_add (Q := Q) 0 (a + w) (2 ^ b - (a + w)) s
  rw [Nat.add_sub_of_le (show a + w ≤ 2 ^ b from origin_le r j)] at he
  rw [he, pathW_add (Q := Q) 0 a w s] at hfull
  simp only [zero_add] at hfull
  apply lt_of_lt_of_le _ (pathW_le_kprod hQ a s w)
  by_contra hn
  have hz := le_antisymm (not_lt.mp hn) (pathW_nonneg hQ a w s)
  rw [hz, mul_zero, zero_mul] at hfull
  exact (lt_irrefl _ hfull)

end Decoder

section Nominal

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {d : ℕ} (P : PortNumbering G d)

/-- In particular the actual unscreened seed draw for a good-state readout
has this one-block identity. No goodness assumption itself is needed. -/
theorem nominal_block_law (hd : 1 ≤ d) (s : HState V d) (t : ℕ)
    (r : Fin (PortNumbering.padExp t)) (j : Fin (cells r))
    (σ : P.NomSeeds (rootDart s) t) (p : ℕ → NState V d) :
    let a := origin r j
    let w := 2 ^ (r.val + 1)
    let u := P.nomDecode (rootDart s) t σ
    let K := kprod (P.padQ t) a w (u a) (u (a+w))
    0 < K ∧ K * (∑ z, blockLaw (positions r) (P.nomSeedLaw (rootDart s) t) j z *
      (if ∀ i ≤ w, P.nomDecode (rootDart s) t
        (replaceBlock (positions r) σ j z) (a + i) = p (a + i) then 1 else 0)) =
        (if p a = u a ∧ p (a + w) = u (a + w) then 1 else 0) * pathW (P.padQ t) a w p :=
  ⟨block_kernel_pos r (P.padQ_nonneg t) (P.sum_padQ hd t) σ j,
    block_bridge_law r (P.padQ_nonneg t) (P.sum_padQ hd t) σ j p⟩

/-- The cemetery is absorbing on the actual nominal path, also in the
padding suffix. This does not recondition on survival. -/
theorem cemetery_step (hd : 1 ≤ d) (q₀ : NState V d) (t : ℕ) (σ : P.NomSeeds q₀ t)
    {i : ℕ} (hi : i < 2 ^ PortNumbering.padExp t) (hn : P.nomDecode q₀ t σ i = none) :
    P.nomDecode q₀ t σ (i+1) = none := by
  have hp := pathW_decodePath_pos (P.padQ_nonneg t) (P.sum_padQ hd t) q₀
    (PortNumbering.padExp t) σ
  have hs : P.padQ t i (P.nomDecode q₀ t σ i) (P.nomDecode q₀ t σ (i+1)) ≠ 0 := by
    have := Finset.prod_ne_zero_iff.mp hp.ne' i (mem_range.mpr hi)
    simpa [PortNumbering.nomDecode] using this
  rw [hn] at hs
  by_contra he
  by_cases hit : i < t
  · exact hs (by simp [PortNumbering.padQ, hit, PortNumbering.nomStep, PortNumbering.nomMove,
      Ne.symm he])
  · exact hs (by simp [PortNumbering.padQ, hit, Ne.symm he])

end Nominal

end CriticalCounting.ForecastLayers.Dyadic
