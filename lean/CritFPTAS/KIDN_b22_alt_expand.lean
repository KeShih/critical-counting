import CritFPTAS.KIDDefs

/-!
# Node proof `b22_alt_expand` (`KIDN_b22_alt_expand`)

Proves `KIDNodes.b22_alt_expand` verbatim (`placement.md:52–55`, `SCProbTele.lean:133`).
-/

noncomputable section

namespace CritFPTAS.SC.KID

open Finset
open CritFPTAS.SC.Phi

private lemma one_le_firstGap (pos n : ℕ) (M : Finset ℕ) : 1 ≤ firstGap pos n M := by
  unfold firstGap
  split_ifs with h
  · exact (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.min'_mem _ h)).1).1
  · omega

private lemma disjoint_forb_iff_lt_firstGap (pos n : ℕ) (M : Finset ℕ) {k : ℕ} (hk : k ≤ n) :
    Disjoint M (Icc (pos + 1) (pos + k)) ↔ k < firstGap pos n M := by
  unfold firstGap
  split_ifs with h
  · set S := (Icc 1 n).filter fun g => pos + g ∈ M
    set g0 := S.min' h
    have hg0_mem : g0 ∈ S := Finset.min'_mem S h
    have hg0_Icc : 1 ≤ g0 ∧ g0 ≤ n := Finset.mem_Icc.mp (Finset.mem_filter.mp hg0_mem).1
    have hg0_M : pos + g0 ∈ M := (Finset.mem_filter.mp hg0_mem).2
    constructor
    · intro hdis
      by_contra hle
      have hg0k : g0 ≤ k := Nat.le_of_not_lt hle
      have hmem : pos + g0 ∈ Icc (pos + 1) (pos + k) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      exact Finset.disjoint_left.mp hdis hg0_M hmem
    · intro hlt
      rw [Finset.disjoint_left]
      intro x hxM hxIcc
      have hx := Finset.mem_Icc.mp hxIcc
      set g := x - pos
      have hgx : pos + g = x := by omega
      have hgS : g ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hgx ▸ hxM⟩
      have hle : g0 ≤ g := Finset.min'_le S g hgS
      omega
  · constructor
    · intro _; omega
    · intro _
      rw [Finset.disjoint_left]
      intro x hxM hxIcc
      have hx := Finset.mem_Icc.mp hxIcc
      apply h
      refine ⟨x - pos, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩⟩
      have : pos + (x - pos) = x := by omega
      rwa [this]

/-- `(B22)` alternative telescoping in terms of `forbWinAlt` (`placement.md:52–55`, `SCProbTele.lean:133`). -/
theorem b22_alt_expand_proof : B22ExpandStmt := by
  intro pos n M Kf Kinf
  have hg1 : 1 ≤ firstGap pos n M := one_le_firstGap pos n M
  have htel := SCProb.telescope_first Kf Kinf (n := n) hg1
  have hterm : ∀ h ∈ Icc 1 n,
      (Kf h - Kinf) *
        ((if Disjoint M (forbWinAlt pos (some (h, true))) then (1 : ℂ) else 0) -
          (if Disjoint M (forbWinAlt pos (some (h, false))) then (1 : ℂ) else 0)) =
      (if h - 1 < firstGap pos n M then Kf h - Kinf else 0) -
        (if h < firstGap pos n M then Kf h - Kinf else 0) := by
    intro h hh
    have hh1 : 1 ≤ h := (Finset.mem_Icc.mp hh).1
    have hhn : h ≤ n := (Finset.mem_Icc.mp hh).2
    have he1 : forbWinAlt pos (some (h, true)) = Icc (pos + 1) (pos + (h - 1)) := by
      unfold forbWinAlt
      dsimp only
      have : pos + h - 1 = pos + (h - 1) := by omega
      rw [this]
    have he2 : forbWinAlt pos (some (h, false)) = Icc (pos + 1) (pos + h) := rfl
    simp only [he1, he2,
      disjoint_forb_iff_lt_firstGap pos n M (by omega : h - 1 ≤ n),
      disjoint_forb_iff_lt_firstGap pos n M hhn]
    split_ifs <;> ring
  rw [Finset.sum_congr rfl hterm, htel]
  unfold kAtFirstMark
  split_ifs <;> ring

end CritFPTAS.SC.KID
