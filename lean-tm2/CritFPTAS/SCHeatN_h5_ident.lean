import CritFPTAS.SCHeatDefs
import CritFPTAS.SCClockHC

/-!
# SC-HEAT node `h5_ident` — proof (node file, round 1)

Obligation `scheat`; design log `formalization/reports/SCHEAT-design.md` (§11 plan, §12 log). This
file proves the frozen statement `CritFPTAS.SCHeat.h5_ident` of `SCHeatNodes.lean` (restated
verbatim below under `CritFPTAS.SCHeat.N`, and under the workflow name
`CritFPTAS.SCHeat.h5_ident_proof`) from its single `may_assume` entry `cfg_split`, taken
as the explicit hypothesis `H_cfg_split` (verbatim the frozen statement of `cfg_split`, at the
universe `u` of `α`). It does **not** import `SCHeatNodes`. Sorry-free.

Proof (heat.md (H5): "This follows by conditioning off the leaf in the tree truncated at that
level"). Apply `cfg_split` at `s` with `F O N := f (O ∪ N)` (so `F (I∖T) (I∩T) = f I`,
`T = subtree S s`). Fix the outside configuration `O`.
* If `s ≠ []` and `s.dropLast ∈ O`, the inside runs over `T.erase s`; there `σ_s = 0` and
  `parInd s = 1`, so `Y_s = 0` and both integrands vanish.
* Otherwise the inside runs over `T`. No level-`l` site other than `s` lies in `T`, so
  `(lev l (O ∪ J)).erase s = lev l O =: β`, and `lev l (O ∪ J)` is `insert s β` or `β` as `σ_s`
  is `1` or `0`; also `parInd s (O ∪ J) = 0`. With `Z = Σ_J wt J`, `Z₁ = Σ_J wt J σ_s`,
  `p_s = Z₁/Z` (`occMsg`), both sides equal `wt O · A β · Z₁ (1 − p_s)(g(insert s β) − g β)`.

Reused: `SCAn.Poisson.hcWt_pos`, `SCAn.Poisson.mem_indepSets_iff`,
`SCClock.empty_mem_indepSets` (root module `SCClockHC`); Mathlib
`Finset.sdiff_union_inter`, `Finset.sum_pos`, `Finset.sum_mul`, `Finset.sum_sub_distrib`,
`List.prefix_refl`, `List.IsPrefix.eq_of_length`, `List.IsPrefix.length_le`,
`List.length_dropLast`, `List.length_pos_iff`, `div_mul_cancel₀`.
-/

noncomputable section

open Finset

universe u

namespace CritFPTAS.SCHeat.N

open CritFPTAS CritFPTAS.SCAng CritFPTAS.SCRP CritFPTAS.SCAn.Poisson

/-- `s` lies in its own subtree when it is a free site. -/
private lemma h5_ident_mem_sub {α : Type u} [Fintype α] [DecidableEq α] {S : Finset (List α)}
    {s : List α} (hs : s ∈ S) : s ∈ subtree S s :=
  mem_filter.2 ⟨hs, List.prefix_refl s⟩

/-- A configuration of `subtree S s` meets level `|s|` at most in `s`. -/
private lemma h5_ident_lev_sub {α : Type u} [Fintype α] [DecidableEq α] {S : Finset (List α)}
    {s : List α} {l : ℕ} (hsl : s.length = l) {J : Finset (List α)} (hJ : J ⊆ subtree S s)
    {γ : List α} (hγ : γ ∈ J) (hγl : γ.length = l) : γ = s :=
  ((mem_filter.1 (hJ hγ)).2.eq_of_length (by rw [hsl, hγl])).symm

/-- The predecessor of `s ≠ []` is not in the subtree of `s`. -/
private lemma h5_ident_par_not_sub {α : Type u} [Fintype α] [DecidableEq α]
    {S : Finset (List α)} {s : List α} (hne : s ≠ []) : s.dropLast ∉ subtree S s := by
  intro h
  have h1 := (mem_filter.1 h).2.length_le
  have h2 := List.length_pos_iff.2 hne
  rw [List.length_dropLast] at h1
  omega

/-- **(H5), the transfer identity** (node `h5_ident`; verbatim restatement of the frozen
statement), from the frozen statement `cfg_split` (hypothesis `H_cfg_split`). heat.md (H5):
"Indeed for `g` a test of the observed spins, `E[a_sY_sg]=q_sE[σ_sa_sΔ_sg]` where
`Δ_sg=g(1)−g(0)`. This follows by conditioning off the leaf in the tree truncated at that level.
The formula also holds if the child itself is the observed leaf." -/
theorem h5_ident
    (H_cfg_split : ∀ {α : Type u} [Fintype α] [DecidableEq α] (S : Finset (List α))
      (lam : List α → ℝ) (v : List α) (F : Finset (List α) → Finset (List α) → ℝ),
      ∑ I : Cfg S, wt S lam I * F (I.1 \ subtree S v) (I.1 ∩ subtree S v) =
        ∑ I : Cfg (S \ subtree S v), wt (S \ subtree S v) lam I *
          (if v ≠ [] ∧ v.dropLast ∈ I.1 then
            ∑ J : Cfg ((subtree S v).erase v), wt ((subtree S v).erase v) lam J * F I.1 J.1
          else ∑ J : Cfg (subtree S v), wt (subtree S v) lam J * F I.1 J.1))
    {α : Type u} [Fintype α] [DecidableEq α] (S : Finset (List α))
    (lam : List α → ℝ) (hlam : ∀ v ∈ S, 0 < lam v) (l : ℕ) (s : List α) (hs : s ∈ level S l)
    (A g : Finset (List α) → ℝ) :
    hcE S lam (fun J => A ((lev l J).erase s) * Ysh S lam s J * g (lev l J)) =
      (1 - occMsg S lam s) * hcE S lam (fun J => ind s J * A ((lev l J).erase s) *
        (g (insert s ((lev l J).erase s)) - g ((lev l J).erase s))) := by
  obtain ⟨hsS, hsl⟩ := mem_filter.1 hs
  have hsT : s ∈ subtree S s := h5_ident_mem_sub hsS
  -- the two integrands
  set f : Finset (List α) → ℝ :=
    fun J => A ((lev l J).erase s) * Ysh S lam s J * g (lev l J) with hf
  set f' : Finset (List α) → ℝ := fun J => ind s J * A ((lev l J).erase s) *
    (g (insert s ((lev l J).erase s)) - g ((lev l J).erase s)) with hf'
  -- it suffices to compare the numerators
  suffices key : ∑ I : Cfg S, wt S lam I * f I.1 =
      (1 - occMsg S lam s) * ∑ I : Cfg S, wt S lam I * f' I.1 by
    unfold hcE; rw [key, mul_div_assoc]
  -- `cfg_split` at `s`, with `F O N := φ (O ∪ N)`
  have split : ∀ φ : Finset (List α) → ℝ, ∑ I : Cfg S, wt S lam I * φ I.1 =
      ∑ I : Cfg (S \ subtree S s), wt (S \ subtree S s) lam I *
        (if s ≠ [] ∧ s.dropLast ∈ I.1 then
          ∑ J : Cfg ((subtree S s).erase s), wt ((subtree S s).erase s) lam J * φ (I.1 ∪ J.1)
        else ∑ J : Cfg (subtree S s), wt (subtree S s) lam J * φ (I.1 ∪ J.1)) := fun φ => by
    have h := H_cfg_split S lam s (fun O N => φ (O ∪ N))
    simp only [sdiff_union_inter] at h
    exact h
  rw [split f, split f', mul_sum]
  refine sum_congr rfl fun O _ => ?_
  have hOS : O.1 ⊆ S \ subtree S s := ((mem_indepSets_iff (treeG α)).1 O.2).1
  have hsO : s ∉ O.1 := fun h => (mem_sdiff.1 (hOS h)).2 hsT
  split_ifs with hc
  · -- the predecessor of `s` is occupied: both integrands vanish
    have hz : ∀ J : Cfg ((subtree S s).erase s), f (O.1 ∪ J.1) = 0 ∧ f' (O.1 ∪ J.1) = 0 := by
      intro J
      have hJ : J.1 ⊆ (subtree S s).erase s := ((mem_indepSets_iff (treeG α)).1 J.2).1
      have hsJ : s ∉ J.1 := fun h => notMem_erase s _ (hJ h)
      have hind : ind s (O.1 ∪ J.1) = 0 := by
        unfold ind; rw [if_neg]; rw [mem_union]; tauto
      have hpar : parInd s (O.1 ∪ J.1) = 1 := by
        unfold parInd; rw [if_pos ⟨hc.1, mem_union_left _ hc.2⟩]
      refine ⟨?_, ?_⟩
      · simp only [hf, Ysh, hind, hpar]; ring
      · simp only [hf', hind]; ring
    simp only [fun J => (hz J).1, fun J => (hz J).2, mul_zero, sum_const_zero]
  · -- the predecessor of `s` is vacant (or absent): `σ_s` is Bernoulli(`p_s`)
    set β := lev l O.1 with hβ
    have hlamT : ∀ v ∈ subtree S s, 0 < lam v := fun v hv => hlam v (mem_filter.1 hv).1
    -- the inside facts at a configuration `J` of `subtree S s`
    have hJfacts : ∀ J : Cfg (subtree S s),
        f (O.1 ∪ J.1) = ind s J.1 * (A β * (1 - occMsg S lam s) * g (insert s β)) -
            (1 - ind s J.1) * (A β * occMsg S lam s * g β) ∧
        f' (O.1 ∪ J.1) = ind s J.1 * (A β * (g (insert s β) - g β)) := by
      intro J
      have hJT : J.1 ⊆ subtree S s := ((mem_indepSets_iff (treeG α)).1 J.2).1
      have hind : ind s (O.1 ∪ J.1) = ind s J.1 := by
        unfold ind; simp only [mem_union, hsO, false_or]
      have hpar : parInd s (O.1 ∪ J.1) = 0 := by
        unfold parInd; rw [if_neg]
        rintro ⟨hne, hmem⟩
        rcases mem_union.1 hmem with h | h
        · exact hc ⟨hne, h⟩
        · exact h5_ident_par_not_sub hne (hJT h)
      have hlevJ : ∀ γ ∈ J.1, γ.length = l → γ = s := fun γ hγ hγl =>
        h5_ident_lev_sub hsl hJT hγ hγl
      have herase : (lev l (O.1 ∪ J.1)).erase s = β := by
        ext γ
        simp only [hβ, lev, mem_erase, mem_filter, mem_union]
        constructor
        · rintro ⟨hγs, hγ | hγ, hγl⟩
          · exact ⟨hγ, hγl⟩
          · exact absurd (hlevJ γ hγ hγl) hγs
        · rintro ⟨hγ, hγl⟩
          exact ⟨fun h => hsO (h ▸ hγ), Or.inl hγ, hγl⟩
      have hlev : lev l (O.1 ∪ J.1) = if s ∈ J.1 then insert s β else β := by
        ext γ
        simp only [hβ, lev, mem_filter, mem_union]
        split_ifs with hsJ
        · rw [mem_insert, mem_filter]
          constructor
          · rintro ⟨hγ | hγ, hγl⟩
            · exact Or.inr ⟨hγ, hγl⟩
            · exact Or.inl (hlevJ γ hγ hγl)
          · rintro (rfl | ⟨hγ, hγl⟩)
            · exact ⟨Or.inr hsJ, hsl⟩
            · exact ⟨Or.inl hγ, hγl⟩
        · rw [mem_filter]
          constructor
          · rintro ⟨hγ | hγ, hγl⟩
            · exact ⟨hγ, hγl⟩
            · exact absurd (hlevJ γ hγ hγl ▸ hγ) hsJ
          · rintro ⟨hγ, hγl⟩
            exact ⟨Or.inl hγ, hγl⟩
      refine ⟨?_, ?_⟩
      · show A ((lev l (O.1 ∪ J.1)).erase s) * Ysh S lam s (O.1 ∪ J.1) *
          g (lev l (O.1 ∪ J.1)) = _
        rw [herase, Ysh, hind, hpar, hlev]
        by_cases hsJ : s ∈ J.1
        · simp only [ind, hsJ, if_true]; ring
        · simp only [ind, hsJ, if_false]; ring
      · show ind s (O.1 ∪ J.1) * A ((lev l (O.1 ∪ J.1)).erase s) *
          (g (insert s ((lev l (O.1 ∪ J.1)).erase s)) - g ((lev l (O.1 ∪ J.1)).erase s)) = _
        rw [hind, herase]; ring
    -- the inside sums
    have hZpos : 0 < ∑ J : Cfg (subtree S s), wt (subtree S s) lam J := by
      have he : (∅ : Finset (List α)) ∈ indepSets (treeG α) (subtree S s) :=
        SCClock.empty_mem_indepSets (G := treeG α) (subtree S s)
      have : Nonempty (Cfg (subtree S s)) := ⟨⟨∅, he⟩⟩
      exact sum_pos (fun J _ => hcWt_pos (treeG α) hlamT J) univ_nonempty
    have hpZ : occMsg S lam s * ∑ J : Cfg (subtree S s), wt (subtree S s) lam J =
        ∑ J : Cfg (subtree S s), wt (subtree S s) lam J * ind s J.1 := by
      have : occMsg S lam s = (∑ J : Cfg (subtree S s), wt (subtree S s) lam J * ind s J.1) /
          ∑ J : Cfg (subtree S s), wt (subtree S s) lam J := by
        unfold occMsg marg hcE hcZ; rfl
      rw [this, div_mul_cancel₀ _ hZpos.ne']
    have hsum : ∑ J : Cfg (subtree S s), wt (subtree S s) lam J * f (O.1 ∪ J.1) =
        (∑ J : Cfg (subtree S s), wt (subtree S s) lam J * ind s J.1) *
            (A β * (1 - occMsg S lam s) * g (insert s β)) -
          ((∑ J : Cfg (subtree S s), wt (subtree S s) lam J) -
            ∑ J : Cfg (subtree S s), wt (subtree S s) lam J * ind s J.1) *
            (A β * occMsg S lam s * g β) := by
      rw [sum_mul, sub_mul, sum_mul, sum_mul, ← sum_sub_distrib, ← sum_sub_distrib]
      refine sum_congr rfl fun J _ => ?_
      rw [(hJfacts J).1]; ring
    have hsum' : ∑ J : Cfg (subtree S s), wt (subtree S s) lam J * f' (O.1 ∪ J.1) =
        (∑ J : Cfg (subtree S s), wt (subtree S s) lam J * ind s J.1) *
          (A β * (g (insert s β) - g β)) := by
      rw [sum_mul]
      refine sum_congr rfl fun J _ => ?_
      rw [(hJfacts J).2]; ring
    rw [hsum, hsum']
    linear_combination (-(wt (S \ subtree S s) lam O * A β * g β)) * hpZ

end CritFPTAS.SCHeat.N

namespace CritFPTAS.SCHeat

open CritFPTAS CritFPTAS.SCAng CritFPTAS.SCRP CritFPTAS.SCAn.Poisson

/-- **(H5), the transfer identity** (node `h5_ident`), under the name requested by the round-1
workflow: the implication from the frozen statement `cfg_split` (its single `may_assume` entry) to
the frozen statement `h5_ident`. Identical to `N.h5_ident`. -/
theorem h5_ident_proof
    (H_cfg_split : ∀ {α : Type u} [Fintype α] [DecidableEq α] (S : Finset (List α))
      (lam : List α → ℝ) (v : List α) (F : Finset (List α) → Finset (List α) → ℝ),
      ∑ I : Cfg S, wt S lam I * F (I.1 \ subtree S v) (I.1 ∩ subtree S v) =
        ∑ I : Cfg (S \ subtree S v), wt (S \ subtree S v) lam I *
          (if v ≠ [] ∧ v.dropLast ∈ I.1 then
            ∑ J : Cfg ((subtree S v).erase v), wt ((subtree S v).erase v) lam J * F I.1 J.1
          else ∑ J : Cfg (subtree S v), wt (subtree S v) lam J * F I.1 J.1))
    {α : Type u} [Fintype α] [DecidableEq α] (S : Finset (List α))
    (lam : List α → ℝ) (hlam : ∀ v ∈ S, 0 < lam v) (l : ℕ) (s : List α) (hs : s ∈ level S l)
    (A g : Finset (List α) → ℝ) :
    hcE S lam (fun J => A ((lev l J).erase s) * Ysh S lam s J * g (lev l J)) =
      (1 - occMsg S lam s) * hcE S lam (fun J => ind s J * A ((lev l J).erase s) *
        (g (insert s ((lev l J).erase s)) - g ((lev l J).erase s))) :=
  N.h5_ident H_cfg_split S lam hlam l s hs A g

end CritFPTAS.SCHeat
