import CritFPTAS.SCLevelsN1518Defs

/-!
# SC-LEVELS F3a/F3b quick node `n11_d_decomp` (`levels.md:162–168`)

Proves `N11DDecompStmt` verbatim as `CritFPTAS.SCLevelsN1518.N.n11_d_decomp_proof`.
Zero `sorry`, standard axioms only.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Finset Real

namespace CritFPTAS.SCLevelsN1518.N

open CritFPTAS.SCLevelsN1518

section RampHelpers

private theorem ramp_nonneg (lo hi x : ℝ) : 0 ≤ ramp lo hi x := by
  unfold ramp
  exact le_min zero_le_one (le_max_left _ _)

private theorem ramp_le_one (lo hi x : ℝ) : ramp lo hi x ≤ 1 := by
  unfold ramp
  exact min_le_left _ _

private theorem ramp_eq_one {lo hi x : ℝ} (hlh : lo < hi) (hx : hi ≤ x) :
    ramp lo hi x = 1 := by
  unfold ramp
  have h1 : 1 ≤ (x - lo) / (hi - lo) := (one_le_div (by linarith)).2 (by linarith)
  rw [max_eq_right (le_trans zero_le_one h1), min_eq_left h1]

private theorem ramp_mono {lo hi x y : ℝ} (hlh : lo < hi) (hxy : x ≤ y) :
    ramp lo hi x ≤ ramp lo hi y := by
  unfold ramp
  refine min_le_min le_rfl (max_le_max le_rfl ?_)
  exact div_le_div_of_nonneg_right (by linarith) (by linarith)

private theorem abs_min_one_sub_le (u v : ℝ) : |min 1 u - min 1 v| ≤ |u - v| := by
  rw [abs_le]
  rcases le_total 1 u with hu | hu <;> rcases le_total 1 v with hv | hv
  · simp [min_eq_left hu, min_eq_left hv]
  · rw [min_eq_left hu, min_eq_right hv]
    constructor <;> linarith [le_abs_self (u - v), neg_le_abs (u - v)]
  · rw [min_eq_right hu, min_eq_left hv]
    constructor <;> linarith [le_abs_self (u - v), neg_le_abs (u - v)]
  · rw [min_eq_right hu, min_eq_right hv]
    exact ⟨neg_abs_le _, le_abs_self _⟩

private theorem abs_max_zero_sub_le (u v : ℝ) : |max 0 u - max 0 v| ≤ |u - v| := by
  rw [abs_le]
  rcases le_total 0 u with hu | hu <;> rcases le_total 0 v with hv | hv
  · rw [max_eq_right hu, max_eq_right hv]
    exact ⟨neg_abs_le _, le_abs_self _⟩
  · rw [max_eq_right hu, max_eq_left hv]
    constructor <;> linarith [le_abs_self (u - v), neg_le_abs (u - v)]
  · rw [max_eq_left hu, max_eq_right hv]
    constructor <;> linarith [le_abs_self (u - v), neg_le_abs (u - v)]
  · simp [max_eq_left hu, max_eq_left hv]

private theorem abs_ramp_sub_le {lo hi x y : ℝ} (hlh : lo < hi) :
    |ramp lo hi x - ramp lo hi y| ≤ |x - y| / (hi - lo) := by
  unfold ramp
  have hpos : 0 < hi - lo := by linarith
  have h1 := abs_min_one_sub_le (max 0 ((x - lo) / (hi - lo))) (max 0 ((y - lo) / (hi - lo)))
  have h2 := abs_max_zero_sub_le ((x - lo) / (hi - lo)) ((y - lo) / (hi - lo))
  have h3 : (x - lo) / (hi - lo) - (y - lo) / (hi - lo) = (x - y) / (hi - lo) := by
    rw [← sub_div]; congr 1; ring
  calc |min (1 : ℝ) (max 0 ((x - lo) / (hi - lo))) - min 1 (max 0 ((y - lo) / (hi - lo)))|
      ≤ |(x - lo) / (hi - lo) - (y - lo) / (hi - lo)| := h1.trans h2
    _ = |(x - y) / (hi - lo)| := by rw [h3]
    _ = |x - y| / (hi - lo) := by rw [abs_div, abs_of_pos hpos]

/-- Convexity inequality for `t ↦ max (t - 1/4) 0 ^ 2`. -/
private theorem sq_max_sub_le (x y : ℝ) :
    max (x - 1 / 4) 0 ^ 2 - max (y - 1 / 4) 0 ^ 2 ≤ 2 * max (x - 1 / 4) 0 * (x - y) := by
  set a := max (x - 1 / 4) 0
  set b := max (y - 1 / 4) 0
  have ha0 : 0 ≤ a := le_max_right _ _
  have hb0 : 0 ≤ b := le_max_right _ _
  by_cases hx : x - 1 / 4 ≤ 0
  · have ha : a = 0 := max_eq_right hx
    rw [ha]; nlinarith [sq_nonneg b]
  · have ha : a = x - 1 / 4 := max_eq_left (le_of_not_ge hx)
    have hby : y - 1 / 4 ≤ b := le_max_left _ _
    have hab : a - b ≤ x - y := by linarith
    have hsq : a ^ 2 - b ^ 2 ≤ 2 * a * (a - b) := by nlinarith [sq_nonneg (a - b)]
    nlinarith [mul_le_mul_of_nonneg_left hab (by linarith : 0 ≤ 2 * a)]

private theorem mR_eq_of_compOf {Λ : Type} [Fintype Λ] [DecidableEq Λ]
    {H : SimpleGraph Λ} {mR : Λ → ℕ} (hmR : ∀ α β, H.Adj α β → mR α = mR β)
    {S : Finset Λ} {α β : Λ} (hα : α ∈ S) (hβ : β ∈ compOf H S α) : mR β = mR α := by
  obtain ⟨_, hreach⟩ := (mem_compOf_iff hα).1 hβ
  obtain ⟨p⟩ := hreach
  suffices h : ∀ {u v : (S : Set Λ)}, (H.induce (S : Set Λ)).Walk u v → mR v.1 = mR u.1 from h p
  intro u v q
  induction q with
  | nil => rfl
  | @cons x y z hxy _ ih => exact ih.trans (hmR x.1 y.1 hxy).symm

/-- Supporting-slope upper bound for `dFunc H mR u - dFunc H mR v` using a maximizing collection
for `u`. -/
private theorem dFunc_sub_le_of_coll {Λ : Type} [Fintype Λ] [DecidableEq Λ]
    (H : SimpleGraph Λ) (mR : Λ → ℕ) (u v : Λ → ℝ)
    {𝒞 : Finset (Finset Λ)} (hV : ValidColl H mR 𝒞) (hmax : dFunc H mR u = collVal u 𝒞) :
    dFunc H mR u - dFunc H mR v ≤
      2 * ∑ C ∈ 𝒞, ∑ α ∈ C,
        max ((∑ β ∈ C, u β) / (C.card : ℝ) - 1 / 4) 0 * (u α - v α) := by
  classical
  have hle : collVal v 𝒞 ≤ dFunc H mR v :=
    Finset.le_sup' (collVal v) (mem_filter.2 ⟨mem_univ 𝒞, hV⟩)
  rw [hmax]
  calc collVal u 𝒞 - dFunc H mR v
      ≤ collVal u 𝒞 - collVal v 𝒞 := by linarith
    _ = ∑ C ∈ 𝒞, (C.card : ℝ) *
          (max ((∑ β ∈ C, u β) / (C.card : ℝ) - 1 / 4) 0 ^ 2 -
            max ((∑ β ∈ C, v β) / (C.card : ℝ) - 1 / 4) 0 ^ 2) := by
        unfold collVal
        rw [← sum_sub_distrib]
        exact sum_congr rfl fun C _ => by ring
    _ ≤ ∑ C ∈ 𝒞, (C.card : ℝ) *
          (2 * max ((∑ β ∈ C, u β) / (C.card : ℝ) - 1 / 4) 0 *
            ((∑ β ∈ C, u β) / (C.card : ℝ) - (∑ β ∈ C, v β) / (C.card : ℝ))) :=
        sum_le_sum fun C _ => mul_le_mul_of_nonneg_left (sq_max_sub_le _ _) (Nat.cast_nonneg _)
    _ = 2 * ∑ C ∈ 𝒞, ∑ α ∈ C,
          max ((∑ β ∈ C, u β) / (C.card : ℝ) - 1 / 4) 0 * (u α - v α) := by
        rw [mul_sum]
        refine sum_congr rfl fun C hC => ?_
        have hne : (C.card : ℝ) ≠ 0 := by
          exact_mod_cast (Finset.card_pos.2 (hV.1 C hC).1.1).ne'
        rw [← sub_div, ← sum_sub_distrib, ← mul_sum]
        field_simp

end RampHelpers

/-- **Node 2 (`n11_d_decomp`) proved** (`levels.md:162–168`): mark-count, supporting-slope,
Lipschitz, and monotonicity bounds for `𝒟(u)`. -/
theorem n11_d_decomp_proof : N11DDecompStmt := by
  classical
  intro V _ _ Λ _ _ H mR hmR a ha S mS L B hL hB
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (a) Mark-count bound
    intro θ σ hmS
    set M := markedSet a S σ with hMdef
    set R := (univ : Finset Λ).filter (fun α => isRetained H mR a S α σ) with hRdef
    set 𝒞 := R.image (compOf H M) with h𝒞def
    have hV : ValidColl H mR 𝒞 := by
      refine ⟨fun C hC => ?_, fun C₁ hC₁ C₂ hC₂ hne => ?_⟩
      · obtain ⟨α, hαR, rfl⟩ := mem_image.1 hC
        have hret := (mem_filter.1 hαR).2
        have hαM : α ∈ M := mem_filter.2 ⟨mem_univ _, hret.1⟩
        refine ⟨isConn_compOf hαM, fun β hβ => ?_⟩
        rw [mR_eq_of_compOf hmR hαM hβ]
        exact hret.2
      · obtain ⟨α₁, hα₁, rfl⟩ := mem_image.1 hC₁
        obtain ⟨α₂, hα₂, rfl⟩ := mem_image.1 hC₂
        have h1M : α₁ ∈ M := mem_filter.2 ⟨mem_univ _, (mem_filter.1 hα₁).2.1⟩
        have h2M : α₂ ∈ M := mem_filter.2 ⟨mem_univ _, (mem_filter.1 hα₂).2.1⟩
        exact (compOf_disjoint_or_eq h1M h2M).resolve_left hne
    -- Every `C ∈ 𝒞` is a subset of `R`, and `R = 𝒞.biUnion (fun C => C)`
    have hR_eq : R = 𝒞.biUnion (fun C => C) := by
      ext β
      rw [mem_biUnion]
      constructor
      · intro hβR
        have hβM : β ∈ M := mem_filter.2 ⟨mem_univ _, (mem_filter.1 hβR).2.1⟩
        exact ⟨compOf H M β, mem_image_of_mem _ hβR, mem_compOf_self hβM⟩
      · rintro ⟨C, hC, hβC⟩
        obtain ⟨α, hαR, rfl⟩ := mem_image.1 hC
        have hret := (mem_filter.1 hαR).2
        have hαM : α ∈ M := mem_filter.2 ⟨mem_univ _, hret.1⟩
        have hβM : β ∈ M := compOf_subset H M α hβC
        rw [hRdef, mem_filter]
        refine ⟨mem_univ _, (mem_filter.1 hβM).2, ?_⟩
        rw [compOf_eq_of_mem hαM hβC, mR_eq_of_compOf hmR hαM hβC]
        exact hret.2
    have hmc : markCount H mR a S σ = ∑ C ∈ 𝒞, (C.card : ℝ) := by
      unfold markCount
      have e : ∀ α, Probe3LEVELS.ind (isRetained H mR a S α σ) =
          if isRetained H mR a S α σ then (1 : ℝ) else 0 := fun α => by
        by_cases h : isRetained H mR a S α σ <;> simp [Probe3LEVELS.ind, h]
      rw [sum_congr rfl fun α _ => e α, Finset.sum_boole, ← hRdef, hR_eq,
        card_biUnion (fun C₁ hC₁ C₂ hC₂ hne => hV.2 C₁ hC₁ C₂ hC₂ hne), Nat.cast_sum]
    -- Pointwise on `M`: `1 ≤ u'(α) + u''(α)`
    have hpt : ∀ α ∈ M, 1 ≤ uPrime a L θ α + uDPrime a S mS α σ := by
      intro α hαM
      have hmark : a < |S α σ| := (mem_filter.1 hαM).2
      have htri : |S α σ| ≤ |S α σ - mS α| + |mS α| := by
        have := abs_add_le (S α σ - mS α) (mS α)
        simpa using this
      have hsum : (3 / 4 : ℝ) * a <
          |S α σ - mS α| + ∑ z, L α z * Probe3LEVELS.ind (θ z = true) := by
        linarith [hmS α]
      have hdiv : (3 / 4 : ℝ) < |S α σ - mS α| / a +
          (∑ z, L α z * Probe3LEVELS.ind (θ z = true)) / a := by
        rw [← add_div, lt_div_iff₀ ha]; linarith
      by_cases h1 : 1 / 4 ≤ (∑ z, L α z * Probe3LEVELS.ind (θ z = true)) / a
      · have hu1 : uPrime a L θ α = 1 := ramp_eq_one (by norm_num) h1
        have hu2 : 0 ≤ uDPrime a S mS α σ := ramp_nonneg _ _ _
        linarith
      · have h2 : 1 / 2 ≤ |S α σ - mS α| / a := by linarith
        have hu2 : uDPrime a S mS α σ = 1 := ramp_eq_one (by norm_num) h2
        have hu1 : 0 ≤ uPrime a L θ α := ramp_nonneg _ _ _
        linarith
    -- Per-component inequality
    have hcomp : ∀ C ∈ 𝒞, (C.card : ℝ) ≤
        16 * ((C.card : ℝ) * (max ((∑ α ∈ C, uPrime a L θ α) / (C.card : ℝ) - 1 / 4) 0) ^ 2 +
          (C.card : ℝ) * (max ((∑ α ∈ C, uDPrime a S mS α σ) / (C.card : ℝ) - 1 / 4) 0) ^ 2) := by
      intro C hC
      obtain ⟨α₀, hα₀R, rfl⟩ := mem_image.1 hC
      have hα₀M : α₀ ∈ M := mem_filter.2 ⟨mem_univ _, (mem_filter.1 hα₀R).2.1⟩
      have hCsub : compOf H M α₀ ⊆ M := compOf_subset H M α₀
      have hCpos : (0 : ℝ) < ((compOf H M α₀).card : ℝ) := by
        exact_mod_cast Finset.card_pos.2 ⟨α₀, mem_compOf_self hα₀M⟩
      have hsum1 : ((compOf H M α₀).card : ℝ) ≤
          ∑ α ∈ compOf H M α₀, uPrime a L θ α + ∑ α ∈ compOf H M α₀, uDPrime a S mS α σ := by
        rw [← sum_add_distrib]
        calc ((compOf H M α₀).card : ℝ) = ∑ _α ∈ compOf H M α₀, (1 : ℝ) := by simp
          _ ≤ ∑ α ∈ compOf H M α₀, (uPrime a L θ α + uDPrime a S mS α σ) :=
            sum_le_sum fun α hα => hpt α (hCsub hα)
      have havg : 1 ≤ (∑ α ∈ compOf H M α₀, uPrime a L θ α) / ((compOf H M α₀).card : ℝ) +
          (∑ α ∈ compOf H M α₀, uDPrime a S mS α σ) / ((compOf H M α₀).card : ℝ) := by
        rw [← add_div, one_le_div hCpos]; exact hsum1
      set x := max ((∑ α ∈ compOf H M α₀, uPrime a L θ α) / ((compOf H M α₀).card : ℝ) - 1 / 4) 0
      set y := max ((∑ α ∈ compOf H M α₀, uDPrime a S mS α σ) / ((compOf H M α₀).card : ℝ) - 1 / 4) 0
      have hxy : 1 / 2 ≤ x + y := by
        have hx : (∑ α ∈ compOf H M α₀, uPrime a L θ α) / ((compOf H M α₀).card : ℝ) - 1 / 4 ≤ x :=
          le_max_left _ _
        have hy : (∑ α ∈ compOf H M α₀, uDPrime a S mS α σ) / ((compOf H M α₀).card : ℝ) - 1 / 4 ≤ y :=
          le_max_left _ _
        linarith
      have hsq : 1 ≤ 16 * (x ^ 2 + y ^ 2) := by nlinarith [sq_nonneg (x - y)]
      nlinarith
    have hle1 : collVal (uPrime a L θ) 𝒞 ≤ dFunc H mR (uPrime a L θ) :=
      Finset.le_sup' _ (mem_filter.2 ⟨mem_univ 𝒞, hV⟩)
    have hle2 : collVal (uDPrime a S mS · σ) 𝒞 ≤ dFunc H mR (uDPrime a S mS · σ) :=
      Finset.le_sup' _ (mem_filter.2 ⟨mem_univ 𝒞, hV⟩)
    rw [hmc]
    calc ∑ C ∈ 𝒞, (C.card : ℝ)
        ≤ ∑ C ∈ 𝒞, 16 * ((C.card : ℝ) * (max ((∑ α ∈ C, uPrime a L θ α) / (C.card : ℝ) - 1 / 4) 0) ^ 2 +
            (C.card : ℝ) * (max ((∑ α ∈ C, uDPrime a S mS α σ) / (C.card : ℝ) - 1 / 4) 0) ^ 2) :=
          sum_le_sum hcomp
      _ = 16 * (collVal (uPrime a L θ) 𝒞 + collVal (uDPrime a S mS · σ) 𝒞) := by
          unfold collVal; rw [← mul_sum, sum_add_distrib]
      _ ≤ 16 * (dFunc H mR (uPrime a L θ) + dFunc H mR (uDPrime a S mS · σ)) := by linarith
  · -- (b) Supporting-slope one-sided flip bound for `D''`
    intro σ
    set u := fun α => uDPrime a S mS α σ
    obtain ⟨𝒞, h𝒞mem, h𝒞max⟩ :=
      Finset.exists_mem_eq_sup' ⟨∅, mem_filter.2 ⟨mem_univ _, validColl_empty H mR⟩⟩ (collVal u)
    have hV : ValidColl H mR 𝒞 := (mem_filter.1 h𝒞mem).2
    let b : Λ → ℝ := fun α =>
      ∑ C ∈ 𝒞, if α ∈ C then max ((∑ β ∈ C, u β) / (C.card : ℝ) - 1 / 4) 0 else 0
    have hb_eq : ∀ C ∈ 𝒞, ∀ α ∈ C, b α = max ((∑ β ∈ C, u β) / (C.card : ℝ) - 1 / 4) 0 := by
      intro C hC α hα
      dsimp [b]
      rw [Finset.sum_eq_single C]
      · rw [if_pos hα]
      · intro C' hC' hne
        have hnot : α ∉ C' := fun hα' => Finset.disjoint_left.1 (hV.2 C hC C' hC' hne.symm) hα hα'
        rw [if_neg hnot]
      · intro hnot; exact absurd hC hnot
    have hb_zero : ∀ α, (∀ C ∈ 𝒞, α ∉ C) → b α = 0 := by
      intro α hnot
      dsimp [b]
      exact sum_eq_zero fun C hC => if_neg (hnot C hC)
    have hb0 : ∀ α, 0 ≤ b α := fun α =>
      sum_nonneg fun C _ => by split_ifs <;> [exact le_max_right _ _; exact le_rfl]
    have hsum_sq : ∑ α : Λ, b α ^ 2 = dFunc H mR u := by
      unfold dFunc
      rw [h𝒞max]; unfold collVal
      have hbiU : ∑ α ∈ 𝒞.biUnion (fun C => C), b α ^ 2 = ∑ C ∈ 𝒞, ∑ α ∈ C, b α ^ 2 :=
        sum_biUnion (fun C₁ hC₁ C₂ hC₂ hne => hV.2 C₁ hC₁ C₂ hC₂ hne)
      have htot : ∑ α : Λ, b α ^ 2 = ∑ α ∈ 𝒞.biUnion (fun C => C), b α ^ 2 := by
        symm
        refine sum_subset (subset_univ _) fun α _ hnot => ?_
        have hnone : ∀ C ∈ 𝒞, α ∉ C := fun C hC hαC => hnot (mem_biUnion.2 ⟨C, hC, hαC⟩)
        rw [hb_zero α hnone]; norm_num
      rw [htot, hbiU]
      refine sum_congr rfl fun C hC => ?_
      rw [sum_congr rfl fun α hα => by rw [hb_eq C hC α hα]]
      rw [sum_const, nsmul_eq_mul]
    refine ⟨b, hb0, hsum_sq, fun σ' z hB' => ?_⟩
    set v := fun α => uDPrime a S mS α σ'
    have hstep := dFunc_sub_le_of_coll H mR u v hV h𝒞max
    have hu_lip : ∀ α, u α - v α ≤ (4 / a) * B α z := by
      intro α
      have h1 := abs_ramp_sub_le (lo := 1 / 4) (hi := 1 / 2)
        (x := abs (S α σ - mS α) / a) (y := abs (S α σ' - mS α) / a) (by norm_num)
      have h2 : abs (abs (S α σ - mS α) / a - abs (S α σ' - mS α) / a) ≤ B α z / a := by
        rw [← sub_div, abs_div, abs_of_pos ha]
        refine div_le_div_of_nonneg_right ?_ ha.le
        have htri : abs (abs (S α σ - mS α) - abs (S α σ' - mS α)) ≤
            abs ((S α σ - mS α) - (S α σ' - mS α)) :=
          abs_abs_sub_abs_le_abs_sub _ _
        have hsub : (S α σ - mS α) - (S α σ' - mS α) = S α σ - S α σ' := by ring
        rw [hsub] at htri
        exact htri.trans (hB' α)
      have h3 : abs (u α - v α) ≤ (4 / a) * B α z := by
        calc abs (u α - v α)
            ≤ abs (abs (S α σ - mS α) / a - abs (S α σ' - mS α) / a) / (1 / 2 - 1 / 4) := h1
          _ ≤ (B α z / a) / (1 / 2 - 1 / 4) := div_le_div_of_nonneg_right h2 (by norm_num)
          _ = (4 / a) * B α z := by ring
      exact (le_abs_self _).trans h3
    have hbd : dFunc H mR u - dFunc H mR v ≤ (8 / a) * ∑ α : Λ, b α * B α z := by
      have hsum_le : ∑ C ∈ 𝒞, ∑ α ∈ C, max ((∑ β ∈ C, u β) / (C.card : ℝ) - 1 / 4) 0 * (u α - v α) ≤
          (4 / a) * ∑ α : Λ, b α * B α z := by
        calc ∑ C ∈ 𝒞, ∑ α ∈ C, max ((∑ β ∈ C, u β) / (C.card : ℝ) - 1 / 4) 0 * (u α - v α)
            = ∑ C ∈ 𝒞, ∑ α ∈ C, b α * (u α - v α) :=
              sum_congr rfl fun C hC => sum_congr rfl fun α hα => by rw [hb_eq C hC α hα]
          _ ≤ ∑ C ∈ 𝒞, ∑ α ∈ C, b α * ((4 / a) * B α z) :=
              sum_le_sum fun C _ => sum_le_sum fun α _ =>
                mul_le_mul_of_nonneg_left (hu_lip α) (hb0 α)
          _ = ∑ α ∈ 𝒞.biUnion (fun C => C), b α * ((4 / a) * B α z) :=
              (sum_biUnion (fun C₁ hC₁ C₂ hC₂ hne => hV.2 C₁ hC₁ C₂ hC₂ hne)).symm
          _ ≤ ∑ α : Λ, b α * ((4 / a) * B α z) :=
              sum_le_sum_of_subset_of_nonneg (subset_univ _) fun α _ _ =>
                mul_nonneg (hb0 α) (mul_nonneg (by positivity) (hB α z))
          _ = (4 / a) * ∑ α : Λ, b α * B α z := by
              rw [mul_sum]; exact sum_congr rfl fun α _ => by ring
      calc dFunc H mR u - dFunc H mR v
          ≤ 2 * ((4 / a) * ∑ α : Λ, b α * B α z) := by linarith
        _ = (8 / a) * ∑ α : Λ, b α * B α z := by ring
    exact max_le hbd (mul_nonneg (by positivity) (sum_nonneg fun α _ => mul_nonneg (hb0 α) (hB α z)))
  · -- (c) Coordinate Lipschitz bound for `D'`
    have hdir : ∀ (θ₁ θ₂ : V → Bool) (z : V), (∀ w, w ≠ z → θ₁ w = θ₂ w) →
        dFunc H mR (uPrime a L θ₁) - dFunc H mR (uPrime a L θ₂) ≤ (16 / a) * ∑ α, L α z := by
      intro θ₁ θ₂ z hagree
      set u := uPrime a L θ₁
      set v := uPrime a L θ₂
      obtain ⟨𝒞, h𝒞mem, h𝒞max⟩ :=
        Finset.exists_mem_eq_sup' ⟨∅, mem_filter.2 ⟨mem_univ _, validColl_empty H mR⟩⟩ (collVal u)
      have hV : ValidColl H mR 𝒞 := (mem_filter.1 h𝒞mem).2
      have hstep := dFunc_sub_le_of_coll H mR u v hV h𝒞max
      have hslope_le : ∀ C ∈ 𝒞, max ((∑ β ∈ C, u β) / (C.card : ℝ) - 1 / 4) 0 ≤ 1 := by
        intro C hC
        have hCpos : (0 : ℝ) < (C.card : ℝ) := by
          exact_mod_cast Finset.card_pos.2 (hV.1 C hC).1.1
        have havg1 : (∑ β ∈ C, u β) / (C.card : ℝ) ≤ 1 := by
          rw [div_le_one hCpos]
          calc ∑ β ∈ C, u β ≤ ∑ _β ∈ C, (1 : ℝ) := sum_le_sum fun β _ => ramp_le_one _ _ _
            _ = (C.card : ℝ) := by simp
        exact max_le (by linarith) zero_le_one
      have hlip : ∀ α, |u α - v α| ≤ (8 / a) * L α z := by
        intro α
        have h1 := abs_ramp_sub_le (lo := 1 / 8) (hi := 1 / 4)
          (x := (∑ w, L α w * Probe3LEVELS.ind (θ₁ w = true)) / a)
          (y := (∑ w, L α w * Probe3LEVELS.ind (θ₂ w = true)) / a) (by norm_num)
        have hdiff : (∑ w, L α w * Probe3LEVELS.ind (θ₁ w = true)) -
            (∑ w, L α w * Probe3LEVELS.ind (θ₂ w = true)) =
            L α z * (Probe3LEVELS.ind (θ₁ z = true) - Probe3LEVELS.ind (θ₂ z = true)) := by
          rw [← sum_sub_distrib, Finset.sum_eq_single z]
          · ring
          · intro w _ hw; rw [hagree w hw]; ring
          · intro hz; exact absurd (mem_univ z) hz
        have hind_abs : |Probe3LEVELS.ind (θ₁ z = true) - Probe3LEVELS.ind (θ₂ z = true)| ≤ 1 := by
          rw [abs_le]
          have h10 := Probe3LEVELS.ind_nonneg (θ₁ z = true)
          have h11 := Probe3LEVELS.ind_le_one (θ₁ z = true)
          have h20 := Probe3LEVELS.ind_nonneg (θ₂ z = true)
          have h21 := Probe3LEVELS.ind_le_one (θ₂ z = true)
          constructor <;> linarith
        have h2 : |(∑ w, L α w * Probe3LEVELS.ind (θ₁ w = true)) / a -
            (∑ w, L α w * Probe3LEVELS.ind (θ₂ w = true)) / a| ≤ L α z / a := by
          rw [← sub_div, hdiff, abs_div, abs_of_pos ha, abs_mul, abs_of_nonneg (hL α z)]
          refine div_le_div_of_nonneg_right ?_ ha.le
          calc L α z * |Probe3LEVELS.ind (θ₁ z = true) - Probe3LEVELS.ind (θ₂ z = true)|
              ≤ L α z * 1 := mul_le_mul_of_nonneg_left hind_abs (hL α z)
            _ = L α z := mul_one _
        calc |u α - v α| ≤ (L α z / a) / (1 / 4 - 1 / 8) :=
              h1.trans (div_le_div_of_nonneg_right h2 (by norm_num))
          _ = (8 / a) * L α z := by ring
      have hsum_le : ∑ C ∈ 𝒞, ∑ α ∈ C,
          max ((∑ β ∈ C, u β) / (C.card : ℝ) - 1 / 4) 0 * (u α - v α) ≤
          (8 / a) * ∑ α : Λ, L α z := by
        calc ∑ C ∈ 𝒞, ∑ α ∈ C, max ((∑ β ∈ C, u β) / (C.card : ℝ) - 1 / 4) 0 * (u α - v α)
            ≤ ∑ C ∈ 𝒞, ∑ α ∈ C, (8 / a) * L α z := by
              refine sum_le_sum fun C hC => sum_le_sum fun α _ => ?_
              have hm0 : 0 ≤ max ((∑ β ∈ C, u β) / (C.card : ℝ) - 1 / 4) 0 := le_max_right _ _
              have hm1 := hslope_le C hC
              calc max ((∑ β ∈ C, u β) / (C.card : ℝ) - 1 / 4) 0 * (u α - v α)
                  ≤ max ((∑ β ∈ C, u β) / (C.card : ℝ) - 1 / 4) 0 * |u α - v α| :=
                    mul_le_mul_of_nonneg_left (le_abs_self _) hm0
                _ ≤ 1 * ((8 / a) * L α z) :=
                    mul_le_mul hm1 (hlip α) (abs_nonneg _) zero_le_one
                _ = (8 / a) * L α z := one_mul _
          _ = ∑ α ∈ 𝒞.biUnion (fun C => C), (8 / a) * L α z :=
              (sum_biUnion (fun C₁ hC₁ C₂ hC₂ hne => hV.2 C₁ hC₁ C₂ hC₂ hne)).symm
          _ ≤ ∑ α : Λ, (8 / a) * L α z :=
              sum_le_sum_of_subset_of_nonneg (subset_univ _) fun α _ _ =>
                mul_nonneg (by positivity) (hL α z)
          _ = (8 / a) * ∑ α : Λ, L α z := by rw [← mul_sum]
      calc dFunc H mR u - dFunc H mR v
          ≤ 2 * ((8 / a) * ∑ α : Λ, L α z) := by linarith
        _ = (16 / a) * ∑ α : Λ, L α z := by ring
    intro θ z
    rw [abs_le]
    refine ⟨?_, ?_⟩
    · have h := hdir (SCProb.flipAt θ z) θ z fun w hw => by simp [SCProb.flipAt, hw]
      linarith
    · exact hdir θ (SCProb.flipAt θ z) z fun w hw => by simp [SCProb.flipAt, hw]
  · -- (d) Monotonicity of `D'` in `θ`
    intro θ₁ θ₂ hθ
    have hu_le : ∀ α, uPrime a L θ₁ α ≤ uPrime a L θ₂ α := fun α => by
      unfold uPrime
      refine ramp_mono (by norm_num) (div_le_div_of_nonneg_right ?_ ha.le)
      exact sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (Probe3LEVELS.ind_mono (hθ z)) (hL α z)
    unfold dFunc
    refine Finset.sup'_le _ _ fun 𝒞 h𝒞 => ?_
    refine le_trans ?_ (Finset.le_sup' (collVal (uPrime a L θ₂)) h𝒞)
    unfold collVal
    refine sum_le_sum fun C _ => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    refine pow_le_pow_left₀ (le_max_right _ _) ?_ 2
    refine max_le_max ?_ le_rfl
    have hdiv : (∑ α ∈ C, uPrime a L θ₁ α) / (C.card : ℝ) ≤
        (∑ α ∈ C, uPrime a L θ₂ α) / (C.card : ℝ) :=
      div_le_div_of_nonneg_right (sum_le_sum fun α _ => hu_le α) (Nat.cast_nonneg C.card)
    linarith

end CritFPTAS.SCLevelsN1518.N
