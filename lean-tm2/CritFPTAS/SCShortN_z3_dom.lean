import CritFPTAS.SCShortDefs

/-!
# Proof of `z3_dom` (`SCShortN_z3_dom`, sorry-free)

Source: `proof/shortening.md:24–28, 111`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.SCShort

open Finset
open CritFPTAS.Probe2Layout
open CritFPTAS.SC.Proj

private lemma prefix_comparable_of_common {α : Type*} {y₁ y₂ w : List α}
    (h1 : y₁ <+: w) (h2 : y₂ <+: w) : y₁ <+: y₂ ∨ y₂ <+: y₁ := by
  rw [List.prefix_iff_eq_take] at h1 h2
  by_cases hle : y₁.length ≤ y₂.length
  · left
    rw [List.prefix_iff_eq_take]
    conv_rhs => rw [h2]
    rw [List.take_take, min_eq_left hle]
    exact h1
  · right
    push Not at hle
    rw [List.prefix_iff_eq_take]
    conv_rhs => rw [h1]
    rw [List.take_take, min_eq_left (le_of_lt hle)]
    exact h2

private lemma antichain_dom {n : ℕ} (Blast : ℕ) (lam : ℝ) (hn : 2 ≤ n + 1)
    (T0 : PTree n) (Ostar : Finset ℕ) (mult : ℕ → ℕ) (isWit : Pos n → ℕ → Prop)
    (hmult : MultOK Ostar mult)
    (A : Finset (Pos n))
    (hanti : ∀ y₁ ∈ A, ∀ y₂ ∈ A, y₁ ≠ y₂ → ¬ (y₁ <+: y₂))
    (hhalf : ∀ y ∈ A, (1 / 2 : ℝ) ≤ z1W (n + 1) Blast lam T0 Ostar mult isWit y)
    (v : Pos n) :
    ∑ y ∈ A.filter (fun y => v <+: y),
      ((n + 1 : ℕ) : ℝ) ^ (-(1 - lam) * ((y.length - v.length : ℕ) : ℝ)) ≤
      2 * z1W (n + 1) Blast lam T0 Ostar mult isWit v := by
  classical
  set d : ℝ := ((n + 1 : ℕ) : ℝ)
  have hd_pos : 0 < d := by dsimp [d]; positivity
  set f : Pos n → Pos n → ℝ := fun u w =>
    ∑ o ∈ Ostar,
      if isWit w o then
        (mult o : ℝ) * d ^ (-(1 - lam) * ((w.length - u.length : ℕ) : ℝ))
      else 0
  have hf_nn : ∀ u w, 0 ≤ f u w := fun u w =>
    Finset.sum_nonneg fun o _ => by split_ifs <;> positivity
  have hW_eq : ∀ u, z1W (n + 1) Blast lam T0 Ostar mult isWit u =
      d ^ (3 * Blast + 3) * ∑ w ∈ subPos T0 u, f u w := fun u => rfl
  have hshift : ∀ y, v <+: y →
      d ^ (-(1 - lam) * ((y.length - v.length : ℕ) : ℝ)) *
        z1W (n + 1) Blast lam T0 Ostar mult isWit y =
      d ^ (3 * Blast + 3) * ∑ w ∈ subPos T0 y, f v w := by
    intro y hvy
    rw [hW_eq y]
    have hmul : d ^ (-(1 - lam) * ((y.length - v.length : ℕ) : ℝ)) *
        (d ^ (3 * Blast + 3) * ∑ w ∈ subPos T0 y, f y w) =
        d ^ (3 * Blast + 3) *
        ∑ w ∈ subPos T0 y, d ^ (-(1 - lam) * ((y.length - v.length : ℕ) : ℝ)) * f y w := by
      rw [mul_left_comm, Finset.mul_sum]
    rw [hmul]
    congr 1
    refine Finset.sum_congr rfl fun w hw => ?_
    have hyw : y <+: w := (Finset.mem_filter.mp hw).2
    have hvy_len : v.length ≤ y.length := hvy.length_le
    have hyw_len : y.length ≤ w.length := hyw.length_le
    dsimp [f]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun o _ => ?_
    split_ifs
    · have hexp : -(1 - lam) * ((y.length - v.length : ℕ) : ℝ) +
          -(1 - lam) * ((w.length - y.length : ℕ) : ℝ) =
          -(1 - lam) * ((w.length - v.length : ℕ) : ℝ) := by
        have hadd : (y.length - v.length) + (w.length - y.length) = w.length - v.length := by omega
        have haddR : ((y.length - v.length : ℕ) : ℝ) + ((w.length - y.length : ℕ) : ℝ) =
            ((w.length - v.length : ℕ) : ℝ) := by exact_mod_cast hadd
        rw [← haddR]; ring
      calc d ^ (-(1 - lam) * ((y.length - v.length : ℕ) : ℝ)) *
            ((mult o : ℝ) * d ^ (-(1 - lam) * ((w.length - y.length : ℕ) : ℝ)))
          = (mult o : ℝ) * (d ^ (-(1 - lam) * ((y.length - v.length : ℕ) : ℝ)) *
              d ^ (-(1 - lam) * ((w.length - y.length : ℕ) : ℝ))) := by ring
        _ = (mult o : ℝ) * d ^ (-(1 - lam) * ((w.length - v.length : ℕ) : ℝ)) := by
            rw [← Real.rpow_add hd_pos, hexp]
    · simp
  set Av := A.filter (fun y => v <+: y)
  have hdisj : (Av : Set (Pos n)).PairwiseDisjoint (subPos T0) := by
    intro y₁ hy₁ y₂ hy₂ hne
    dsimp [Function.onFun]
    rw [Finset.disjoint_left]
    intro w hw₁ hw₂
    have hy₁A : y₁ ∈ A := (Finset.mem_filter.mp hy₁).1
    have hy₂A : y₂ ∈ A := (Finset.mem_filter.mp hy₂).1
    have hp1 : y₁ <+: w := (Finset.mem_filter.mp hw₁).2
    have hp2 : y₂ <+: w := (Finset.mem_filter.mp hw₂).2
    rcases prefix_comparable_of_common hp1 hp2 with h12 | h21
    · exact hanti y₁ hy₁A y₂ hy₂A hne h12
    · exact hanti y₂ hy₂A y₁ hy₁A hne.symm h21
  have hsub : Av.biUnion (subPos T0) ⊆ subPos T0 v := by
    intro w hw
    obtain ⟨y, hy, hwy⟩ := Finset.mem_biUnion.mp hw
    have hvy : v <+: y := (Finset.mem_filter.mp hy).2
    obtain ⟨hwT, hyw⟩ := Finset.mem_filter.mp hwy
    exact Finset.mem_filter.mpr ⟨hwT, hvy.trans hyw⟩
  calc ∑ y ∈ Av, d ^ (-(1 - lam) * ((y.length - v.length : ℕ) : ℝ))
      ≤ ∑ y ∈ Av, d ^ (-(1 - lam) * ((y.length - v.length : ℕ) : ℝ)) *
          (2 * z1W (n + 1) Blast lam T0 Ostar mult isWit y) := by
        refine Finset.sum_le_sum fun y hy => ?_
        have hyA : y ∈ A := (Finset.mem_filter.mp hy).1
        have h1 : (1 : ℝ) ≤ 2 * z1W (n + 1) Blast lam T0 Ostar mult isWit y := by
          linarith [hhalf y hyA]
        have hpos : 0 ≤ d ^ (-(1 - lam) * ((y.length - v.length : ℕ) : ℝ)) := by positivity
        nlinarith
    _ = 2 * ∑ y ∈ Av, d ^ (-(1 - lam) * ((y.length - v.length : ℕ) : ℝ)) *
          z1W (n + 1) Blast lam T0 Ostar mult isWit y := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => by ring
    _ = 2 * ∑ y ∈ Av, d ^ (3 * Blast + 3) * ∑ w ∈ subPos T0 y, f v w := by
        congr 1
        refine Finset.sum_congr rfl fun y hy => hshift y (Finset.mem_filter.mp hy).2
    _ = 2 * d ^ (3 * Blast + 3) * ∑ y ∈ Av, ∑ w ∈ subPos T0 y, f v w := by
        rw [← Finset.mul_sum]; ring
    _ = 2 * d ^ (3 * Blast + 3) * ∑ w ∈ Av.biUnion (subPos T0), f v w := by
        rw [Finset.sum_biUnion hdisj]
    _ ≤ 2 * d ^ (3 * Blast + 3) * ∑ w ∈ subPos T0 v, f v w :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg hsub fun w _ _ => hf_nn v w) (by positivity)
    _ = 2 * z1W (n + 1) Blast lam T0 Ostar mult isWit v := by rw [hW_eq v]; ring

/-- Proof of node `z3_dom` (`proof/shortening.md:24`). -/
theorem z3_dom_proof (n : ℕ) : Z3Stmt n := by
  classical
  intro Blast L b lam hlam hlam1 hn T0 Ostar mult isWit θ hθ hmult
  dsimp only
  set W := z1W (n + 1) Blast lam T0 Ostar mult isWit
  set S := stopSet L b T0 W θ
  have hanti : ∀ y₁ ∈ S, ∀ y₂ ∈ S, y₁ ≠ y₂ → ¬ (y₁ <+: y₂) := by
    intro y₁ hy₁ y₂ hy₂ hne hpre
    have hy₁reg : y₁ ∈ regRootsT0 L b T0 := (Finset.mem_filter.mp hy₁).1
    have hy₁ge : θ y₁ ≤ W y₁ := (Finset.mem_filter.mp hy₁).2.2
    have hy₂reach : isReached L b T0 W θ y₂ := (Finset.mem_filter.mp hy₂).2.1
    have hlt := hy₂reach.2 y₁ hy₁reg hpre hne
    linarith
  have hhalfS : ∀ y ∈ S, (1 / 2 : ℝ) ≤ W y := fun y hy =>
    le_trans (hθ y).1 (Finset.mem_filter.mp hy).2.2
  have hdom : ∀ v : Pos n,
      ∑ y ∈ S.filter (fun y => v <+: y),
        ((n + 1 : ℕ) : ℝ) ^ (-(1 - lam) * ((y.length - v.length : ℕ) : ℝ)) ≤ 2 * W v :=
    antichain_dom Blast lam hn T0 Ostar mult isWit hmult S hanti hhalfS
  refine ⟨hanti, hdom, ?_, ?_, ?_⟩
  · intro v hv
    have hfilt : S.filter (fun y => v <+: y) = {v} := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hyS, hvy⟩
        by_contra hne
        exact hanti v hv y hyS (Ne.symm hne) hvy
      · rintro rfl
        exact ⟨hv, List.prefix_rfl⟩
    rw [hfilt, Finset.sum_singleton, Nat.sub_self]
    simp
  · intro v _ hWlt
    have h1 := hdom v
    have h2 : θ v ≤ 1 := (hθ v).2
    linarith
  · intro v R
    set H := (halfSet L b T0 W).filter (fun y => v <+: y ∧ y.length - v.length ≤ R)
    set Hk : ℕ → Finset (Pos n) := fun k =>
      (halfSet L b T0 W).filter (fun y => y.length = v.length + k)
    have hpart : H = (range (R + 1)).biUnion (fun k => (Hk k).filter (fun y => v <+: y)) := by
      ext y
      simp only [H, Hk, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range]
      constructor
      · rintro ⟨hyH, hvy, hlen⟩
        refine ⟨y.length - v.length, by omega, ⟨hyH, ?_⟩, hvy⟩
        have := hvy.length_le
        omega
      · rintro ⟨k, hk, ⟨hyH, hlen⟩, hvy⟩
        exact ⟨hyH, hvy, by omega⟩
    have hdisj : ((range (R + 1) : Finset ℕ) : Set ℕ).PairwiseDisjoint
        (fun k => (Hk k).filter (fun y => v <+: y)) := by
      intro k₁ _ k₂ _ hne
      dsimp [Function.onFun]
      rw [Finset.disjoint_left]
      intro y hy₁ hy₂
      have h1 : y.length = v.length + k₁ := (Finset.mem_filter.mp (Finset.mem_filter.mp hy₁).1).2
      have h2 : y.length = v.length + k₂ := (Finset.mem_filter.mp (Finset.mem_filter.mp hy₂).1).2
      exact hne (by omega)
    rw [hpart, Finset.sum_biUnion hdisj]
    have hslice : ∀ k ∈ range (R + 1),
        ∑ y ∈ (Hk k).filter (fun y => v <+: y),
          ((n + 1 : ℕ) : ℝ) ^ (-(1 - lam) * ((y.length - v.length : ℕ) : ℝ)) ≤ 2 * W v := by
      intro k _
      apply antichain_dom Blast lam hn T0 Ostar mult isWit hmult (Hk k)
      · intro y₁ hy₁ y₂ hy₂ hne hpre
        have hl1 : y₁.length = v.length + k := (Finset.mem_filter.mp hy₁).2
        have hl2 : y₂.length = v.length + k := (Finset.mem_filter.mp hy₂).2
        have heq : y₁ = y₂ := by
          obtain ⟨t, ht⟩ := hpre
          have htlen : t.length = 0 := by
            have := congrArg List.length ht
            simp at this; omega
          have ht0 : t = [] := List.eq_nil_of_length_eq_zero htlen
          simpa [ht0] using ht
        exact hne heq
      · intro y hy
        exact (Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).2
    calc ∑ k ∈ range (R + 1),
          ∑ y ∈ (Hk k).filter (fun y => v <+: y),
            ((n + 1 : ℕ) : ℝ) ^ (-(1 - lam) * ((y.length - v.length : ℕ) : ℝ))
        ≤ ∑ _k ∈ range (R + 1), (2 * W v) := Finset.sum_le_sum hslice
      _ = ((R + 1 : ℕ) : ℝ) * (2 * W v) := by simp
      _ = 2 * (1 + (R : ℝ)) * W v := by push_cast; ring

end CritFPTAS.SCShort
