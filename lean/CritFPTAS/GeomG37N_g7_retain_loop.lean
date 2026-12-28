import CritFPTAS.GeomG37Defs

/-!
# F7a node `g7_retain_loop` (`geometry.md:79`)

Proves `CritFPTAS.GeomG37.N.g7_retain_loop_proof` (sorry-free), matching `GeomG37Nodes.lean:89`
verbatim. Never imports `GeomG37Nodes`.

Embeds any `LoopCycle d Cm θ A` into a Test-2 `ShPair d Cm θ A` with `Λ₂ = Fin (X.N + 1)`,
`k₂ = Fin.val`, `μ₂ ≡ 1`, avoiding the original-tree entry bound (false for strong arms).
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.GeomG37.N

open Finset CritFPTAS.GeomG37

/-- **Node `g7_retain_loop`** (`GeomG37Nodes.lean:89`, verbatim type). -/
theorem g7_retain_loop_proof {d Cm : ℕ} (hd : 2 ≤ d) {c : ℝ} (hc0 : 0 < c)
    (θ : Param) {C₃ : ℝ} (hC₃ : 0 ≤ C₃)
    (hBdd : ∀ r s : ℕ, s ≤ r → BddAbove (g3RatioSet d Cm θ r s))
    (hQ : ∀ r s : ℕ, s ≤ r → g3Q d Cm θ r s ≤ C₃ * (d : ℝ) ^ (-(c * r)))
    (A : ℕ) (u : LoopCycle d Cm θ A) :
    u.ratio ≤ (1 + C₃) * (d : ℝ) ^ (-(c * A / 2)) := by
  classical
  -- Choose one shifted receiver `kStar ℓ ≤ X.N` per nonzero loop label `ℓ`.
  let kStar : u.Λ → ℕ := fun ℓ =>
    if h : u.D.A u.R ℓ ℓ ≠ 0 then Classical.choose (u.hsh ℓ h) else 0
  have hkStar_le : ∀ ℓ, u.D.A u.R ℓ ℓ ≠ 0 → kStar ℓ ≤ u.X.N := fun ℓ h => by
    simp only [kStar, dif_pos h]
    exact (Classical.choose_spec (u.hsh ℓ h)).1
  have hkStar_sh : ∀ ℓ, u.D.A u.R ℓ ℓ ≠ 0 →
      SC.Hrel.G3Sh u.X θ.D0 (u.pivR ℓ).val (kStar ℓ) (u.armR ℓ) := fun ℓ h => by
    simp only [kStar, dif_pos h]
    exact (Classical.choose_spec (u.hsh ℓ h)).2
  let sh : ShPair d Cm θ A :=
    { V := u.V
      X := u.X
      hdeg := u.hdeg
      hbb := u.hbb
      Λ₁ := u.Λ
      Λ₂ := Fin (u.X.N + 1)
      ipos₁ := fun ℓ => (u.pivR ℓ).val
      arm₁ := u.armR
      μ₁ := u.D.μ u.R
      k₂ := Fin.val
      μ₂ := fun _ => (1 : ℝ)
      Aker := fun ℓ y => if u.D.A u.R ℓ ℓ ≠ 0 ∧ y.val = kStar ℓ then u.D.A u.R ℓ ℓ else 0
      hμ₁ := u.hD.1 u.R
      hμ₂ := fun _ => zero_le_one
      hAker0 := fun ℓ y => by split_ifs <;> [exact u.hD.2 u.R ℓ ℓ; exact le_rfl]
      hAkerSup := fun ℓ y => by split_ifs <;> [exact u.hsupR ℓ; exact θ.hCsup]
      harm₁ := u.harmR
      hcap₁ := u.hcapR
      hext₁ := u.hextR
      hpiv₂ := fun k => by
        have hcard : (univ.filter (fun y : Fin (u.X.N + 1) => y.val = k)).card ≤ 1 := by
          rw [Finset.card_le_one]
          intro a ha b hb
          exact Fin.ext ((mem_filter.1 ha).2.trans (mem_filter.1 hb).2.symm)
        calc ∑ _y ∈ univ.filter (fun y : Fin (u.X.N + 1) => y.val = k), (1 : ℝ)
            = ((univ.filter (fun y : Fin (u.X.N + 1) => y.val = k)).card : ℝ) := by simp
          _ ≤ 1 := by exact_mod_cast hcard
          _ ≤ max 1 θ.Cpiv := le_max_left _ _
      hsupp := fun ℓ y hne => by
        by_contra hnot
        apply hne
        split_ifs with h
        · exfalso
          exact hnot (h.2 ▸ hkStar_sh ℓ h.1)
        · rfl }
  -- Compare `g7Sum` with the row-sum squared part of `sh.sqSum`.
  have hrow : ∀ i : Fin (u.X.N + 1),
      ∑ ℓ ∈ univ.filter (fun ℓ => u.pivR ℓ = i),
        u.D.μ u.R ℓ * (u.D.pin u.R ℓ).massOn u.ℓ₀ {u.R} =
      ∑ j ∈ range (u.X.N + 1), sh.P i.val j := by
    intro i
    rw [sh.row_sum_eq]
    have hfilt : univ.filter (fun ℓ => u.pivR ℓ = i) =
        univ.filter (fun ℓ => sh.ipos₁ ℓ = i.val) := by
      ext ℓ; simp only [mem_filter, mem_univ, true_and, sh, Fin.ext_iff]
    rw [hfilt]
    refine sum_congr rfl fun ℓ _ => ?_
    rw [SCGen.pin_massOn_loop u.D u.ℓ₀ u.hR ℓ]
    by_cases hA : u.D.A u.R ℓ ℓ = 0
    · rw [hA, mul_zero]
      symm
      refine sum_eq_zero fun y _ => ?_
      simp [sh, hA]
    · let y₀ : Fin (u.X.N + 1) := ⟨kStar ℓ, Nat.lt_succ_of_le (hkStar_le ℓ hA)⟩
      symm
      rw [Finset.sum_eq_single y₀]
      · simp [sh, y₀, hA]
      · intro y _ hy
        have hval : y.val ≠ kStar ℓ := fun h => hy (Fin.ext h)
        simp [sh, hval]
      · intro h; exact absurd (mem_univ y₀) h
  have hsum_le : g7Sum u.D u.ℓ₀ {u.R} u.R u.pivR ≤ sh.sqSum := by
    unfold g7Sum ShPair.sqSum
    simp_rw [hrow]
    have hfin : ∑ i : Fin (u.X.N + 1), (∑ j ∈ range (u.X.N + 1), sh.P i.val j) ^ 2 =
        ∑ i ∈ range (u.X.N + 1), (∑ j ∈ range (u.X.N + 1), sh.P i j) ^ 2 :=
      Fin.sum_univ_eq_sum_range (fun i => (∑ j ∈ range (u.X.N + 1), sh.P i j) ^ 2) _
    rw [hfin]
    have h2 : 0 ≤ ∑ j ∈ range (u.X.N + 1), (∑ i ∈ range (u.X.N + 1), sh.P i j) ^ 2 :=
      sum_nonneg fun _ _ => sq_nonneg _
    linarith
  have hZ := zG_pos hd u.X u.hdeg
  have hrat : u.ratio ≤ sh.ratio := div_le_div_of_nonneg_right hsum_le hZ.le
  have hshQ : sh.ratio ≤ g3Q d Cm θ A 0 :=
    le_csSup (hBdd A 0 (Nat.zero_le A)) (Or.inr ⟨rfl, sh, rfl⟩)
  have hQA := hQ A 0 (Nat.zero_le A)
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
  have hexp : (d : ℝ) ^ (-(c * A)) ≤ (d : ℝ) ^ (-(c * A / 2)) :=
    Real.rpow_le_rpow_of_exponent_le hd1 (by have := Nat.cast_nonneg (α := ℝ) A; nlinarith)
  calc u.ratio ≤ C₃ * (d : ℝ) ^ (-(c * A)) := (hrat.trans hshQ).trans hQA
    _ ≤ (1 + C₃) * (d : ℝ) ^ (-(c * A / 2)) := by
        have h1 : C₃ * (d : ℝ) ^ (-(c * A)) ≤ C₃ * (d : ℝ) ^ (-(c * A / 2)) :=
          mul_le_mul_of_nonneg_left hexp hC₃
        have h2 : 0 ≤ (d : ℝ) ^ (-(c * A / 2)) := (Real.rpow_pos_of_pos hd0 _).le
        linarith

end CritFPTAS.GeomG37.N
