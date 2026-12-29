import CritFPTAS.SCForestDefsNodes

/-!
# SC-FOREST node [ROUTE-MASS] `cond_path_mass` (obligation `scforest`, leaf helper)

Frozen statement: `lean/CritFPTAS/SCForestNodes.lean:75`, theorem `CritFPTAS.SCForest.cond_path_mass`
(v2; section `helpers`). Proved here as `CritFPTAS.SCForest.N.cond_path_mass` (plan convention,
report §11.2) and restated as `CritFPTAS.SCForest.cond_path_mass_proof`, both with the verbatim
frozen type. No `may_assume` hypotheses.

Source (forest.md §1): "The probability mass of a prescribed live prefix of length `t` is at most
`C d^{-t}`"; §2.1: "the ear specifies one attempted trajectory of mass `d^{-N}`". Here the mass is
exactly `d^{-m}` for the bare walk started from any bare-live history.

## Proof

Induction on the horizon `m`, generalizing the history `u` and its length `j`.

* `m = 0`: the only live list of length `j+1` with suffix `barePath P u` is `barePath P u` itself
  (`bare_path_mass_spec`: the bare path is live of length `j+1`).
* `m → m+1`: `condE F (m+1) j u = avgL (ℓ ↦ condE F m (j+1) (ext u ℓ))` by definition. On a dead
  extension the forecast vanishes (`cond_path_mass_dead`, `DirectedProblem.bareRun_ext`); on a live
  one it is given by the induction hypothesis as a functional `Ψ` of `barePath P (ext u ℓ)`. The
  one-step row identity `SCGreen.bare_path_mass_row` (slots `1/d`: `avgL_slot_ind`, `slot_cover`,
  `slot_inj`) turns the letter average into `d⁻¹ Σ_x 1[x :: p live] Ψ(x :: barePath P u)` with
  `p = barePath P u`. Finally the live lists `σ` of length `j+m+2` with suffix `p` split disjointly
  by their vertex `x` at time `j+1` (`cond_path_mass_split`: `x :: p <:+ σ` for exactly one `x`,
  and `x :: p` is then live).
-/

set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace CritFPTAS
namespace SCForest
namespace N

open Finset Walks SimpleGraph SCGreen

/-! ### List helpers -/

section lists

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A nonempty suffix of a live list is live. -/
theorem cond_path_mass_live_suffix {G : SimpleGraph V} [DecidableRel G.Adj] {a : V}
    {l σ : List V} (hσ : IsLive G a σ) (hs : l <:+ σ) (hl : l ≠ []) : IsLive G a l := by
  obtain ⟨q, rfl⟩ := hs
  refine ⟨?_, List.Nodup.sublist (List.sublist_append_right q l) hσ.2.1,
    hσ.2.2.right_of_append⟩
  have h1 := hσ.1
  rw [List.getLast?_append] at h1
  cases hx : l.getLast? with
  | none => exact absurd (List.getLast?_eq_none_iff.1 hx) hl
  | some x =>
    rw [hx, Option.some_or] at h1
    exact h1

/-- A list extending `p` strictly has a vertex `x` with `x :: p` a suffix. -/
theorem cond_path_mass_next {p σ : List V} (hs : p <:+ σ) (hlen : p.length < σ.length) :
    ∃ x, x :: p <:+ σ := by
  obtain ⟨q, rfl⟩ := hs
  have hq : q ≠ [] := by
    rintro rfl
    simp at hlen
  refine ⟨q.getLast hq, q.dropLast, ?_⟩
  conv_rhs => rw [← List.dropLast_append_getLast hq]
  simp

/-- The vertex `x` with `x :: p <:+ σ` is unique. -/
theorem cond_path_mass_next_unique {p σ : List V} {x y : V} (hx : x :: p <:+ σ)
    (hy : y :: p <:+ σ) : x = y := by
  have := (List.suffix_of_suffix_length_le hx hy (by simp)).eq_of_length (by simp)
  exact (List.cons.inj this).1

/-- The live lists of length `n` with suffix `p` split disjointly by their vertex preceding `p`. -/
theorem cond_path_mass_split (G : SimpleGraph V) [DecidableRel G.Adj] (a : V) (n : ℕ)
    (p : List V) (hp : p.length < n) (f : List V → ℝ) :
    ∑ x : V, (if IsLive G a (x :: p) then
        ∑ σ ∈ (liveSet G a).filter (fun σ => σ.length = n ∧ x :: p <:+ σ), f σ else 0) =
      ∑ σ ∈ (liveSet G a).filter (fun σ => σ.length = n ∧ p <:+ σ), f σ := by
  have h1 : ∀ x : V, (if IsLive G a (x :: p) then
      ∑ σ ∈ (liveSet G a).filter (fun σ => σ.length = n ∧ x :: p <:+ σ), f σ else 0) =
      ∑ σ ∈ liveSet G a, (if σ.length = n ∧ x :: p <:+ σ then f σ else 0) := by
    intro x
    rw [← Finset.sum_filter]
    by_cases hx : IsLive G a (x :: p)
    · rw [if_pos hx]
    · rw [if_neg hx]
      symm
      refine Finset.sum_eq_zero fun σ hσ => ?_
      rw [Finset.mem_filter, mem_liveSet] at hσ
      exact absurd (cond_path_mass_live_suffix hσ.1 hσ.2.2 (List.cons_ne_nil x p)) hx
  rw [Finset.sum_congr rfl fun x _ => h1 x, Finset.sum_comm, Finset.sum_filter]
  refine Finset.sum_congr rfl fun σ _ => ?_
  by_cases h : σ.length = n ∧ p <:+ σ
  · rw [if_pos h]
    obtain ⟨x0, hx0⟩ := cond_path_mass_next h.2 (by omega)
    rw [Finset.sum_eq_single x0]
    · rw [if_pos ⟨h.1, hx0⟩]
    · intro x _ hne
      rw [if_neg]
      rintro ⟨-, hx⟩
      exact hne (cond_path_mass_next_unique hx hx0)
    · intro hn
      exact absurd (Finset.mem_univ x0) hn
  · rw [if_neg h]
    refine Finset.sum_eq_zero fun x _ => ?_
    rw [if_neg]
    rintro ⟨h1, h2⟩
    exact h ⟨h1, (List.suffix_cons x p).trans h2⟩

end lists

/-! ### Leaves -/

section helpers

variable {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ} (P : DirectedProblem V d)

/-- The forecast of the bare-path functional vanishes on a bare-dead history (a dead extension stays
dead: `DirectedProblem.bareRun_ext`). -/
theorem cond_path_mass_dead (Φ : List V → ℝ) : ∀ (m j : ℕ) (u : Word d j),
    P.bareRun u = none →
    condE (fun _ w => if (P.bareRun w).isSome then Φ (barePath P w) else 0) m j u = 0
  | 0, j, u, h => by
    show (if (P.bareRun u).isSome then Φ (barePath P u) else 0) = 0
    rw [h]
    rfl
  | m + 1, j, u, h => by
    show DeletionTree.avgL (fun ℓ => condE
      (fun _ w => if (P.bareRun w).isSome then Φ (barePath P w) else 0) m (j + 1) (ext u ℓ)) = 0
    have h0 : ∀ ℓ : Letter d, condE
        (fun _ w => if (P.bareRun w).isSome then Φ (barePath P w) else 0) m (j + 1)
          (ext u ℓ) = 0 := by
      intro ℓ
      refine cond_path_mass_dead Φ m (j + 1) (ext u ℓ) ?_
      rw [P.bareRun_ext, h]
      rfl
    simp only [h0]
    unfold DeletionTree.avgL
    simp

theorem cond_path_mass (hd : 2 ≤ d) (Φ : List V → ℝ) (m : ℕ) {j : ℕ} (u : Word d j)
    (hu : (P.bareRun u).isSome = true) :
    condE (fun _ w => if (P.bareRun w).isSome then Φ (barePath P w) else 0) m j u =
      ∑ σ ∈ (liveSet P.GS P.root).filter
          (fun σ => σ.length = j + m + 1 ∧ barePath P u <:+ σ),
        ((d : ℝ)⁻¹) ^ m * Φ σ := by
  induction m generalizing j with
  | zero =>
    obtain ⟨bs, hbs⟩ := Option.isSome_iff_exists.1 hu
    obtain ⟨hlive, hlen, -, -, -, -⟩ := bare_path_mass_spec P u bs hbs
    show (if (P.bareRun u).isSome then Φ (barePath P u) else 0) = _
    rw [if_pos hu]
    have hL : (liveSet P.GS P.root).filter
        (fun σ => σ.length = j + 0 + 1 ∧ barePath P u <:+ σ) = {barePath P u} := by
      ext σ
      rw [Finset.mem_filter, mem_liveSet, Finset.mem_singleton]
      constructor
      · rintro ⟨-, hσl, hs⟩
        exact (hs.eq_of_length (by rw [hlen, hσl])).symm
      · rintro rfl
        exact ⟨hlive, by rw [hlen], List.suffix_refl _⟩
    rw [hL, Finset.sum_singleton, pow_zero, one_mul]
  | succ m ih =>
    obtain ⟨bs, hbs⟩ := Option.isSome_iff_exists.1 hu
    obtain ⟨-, hlen, -, -, -, -⟩ := bare_path_mass_spec P u bs hbs
    let Ψ : List V → ℝ := fun l =>
      ∑ σ ∈ (liveSet P.GS P.root).filter (fun σ => σ.length = j + 1 + m + 1 ∧ l <:+ σ),
        ((d : ℝ)⁻¹) ^ m * Φ σ
    have hstep : ∀ ℓ : Letter d,
        condE (fun _ w => if (P.bareRun w).isSome then Φ (barePath P w) else 0) m (j + 1)
          (ext u ℓ) =
        if (P.bareRun (ext u ℓ)).isSome then Ψ (barePath P (ext u ℓ)) else 0 := by
      intro ℓ
      by_cases h : (P.bareRun (ext u ℓ)).isSome
      · rw [if_pos h]
        exact ih (ext u ℓ) h
      · rw [if_neg h]
        exact cond_path_mass_dead P Φ m (j + 1) (ext u ℓ) (Option.not_isSome_iff_eq_none.1 h)
    have hrow := bare_path_mass_row P hd Ψ u
    rw [if_pos hu] at hrow
    show DeletionTree.avgL (fun ℓ => condE
      (fun _ w => if (P.bareRun w).isSome then Φ (barePath P w) else 0) m (j + 1) (ext u ℓ)) = _
    rw [show (fun ℓ => condE
        (fun _ w => if (P.bareRun w).isSome then Φ (barePath P w) else 0) m (j + 1) (ext u ℓ)) =
        fun ℓ => if (P.bareRun (ext u ℓ)).isSome then Ψ (barePath P (ext u ℓ)) else 0 from
      funext hstep]
    unfold DeletionTree.avgL
    have key : (((d.factorial * d : ℕ) : ℝ))⁻¹ * ∑ ℓ : Letter d,
        (if (P.bareRun (ext u ℓ)).isSome then Ψ (barePath P (ext u ℓ)) else 0) =
        (d : ℝ)⁻¹ * ∑ x : V, (if IsLive P.GS P.root (x :: barePath P u) then Ψ (x :: barePath P u) else 0) := by
      have hpos : 0 < mass d j := by
        unfold mass
        have : (0 : ℝ) < ((d.factorial * d : ℕ) : ℝ) := by
          have : 0 < d.factorial * d := Nat.mul_pos (Nat.factorial_pos d) (by omega)
          exact_mod_cast this
        positivity
      apply mul_left_cancel₀ hpos.ne'
      rw [← hrow, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ℓ _ => ?_
      split_ifs
      · simp only [mass, pow_succ]
        ring
      · simp
    rw [key]
    rw [show j + (m + 1) + 1 = j + 1 + m + 1 by omega]
    rw [← cond_path_mass_split P.GS P.root (j + 1 + m + 1) (barePath P u)
      (by rw [hlen]; omega)
      (fun σ => ((d : ℝ)⁻¹) ^ (m + 1) * Φ σ)]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [pow_succ]
      ring
    · simp

end helpers

end N

open Finset Walks SimpleGraph SCGreen

section helpers

variable {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ} (P : DirectedProblem V d)

/-- **[ROUTE-MASS] Conditional path mass** (frozen `cond_path_mass`, SCForestNodes:75; forest.md §1:
"The probability mass of a prescribed live prefix of length `t` is at most `C d^{-t}`"). Verbatim
frozen type; proved by `N.cond_path_mass`. -/
theorem cond_path_mass_proof (hd : 2 ≤ d) (Φ : List V → ℝ) (m : ℕ) {j : ℕ} (u : Word d j)
    (hu : (P.bareRun u).isSome = true) :
    condE (fun _ w => if (P.bareRun w).isSome then Φ (barePath P w) else 0) m j u =
      ∑ σ ∈ (liveSet P.GS P.root).filter
          (fun σ => σ.length = j + m + 1 ∧ barePath P u <:+ σ),
        ((d : ℝ)⁻¹) ^ m * Φ σ :=
  N.cond_path_mass P hd Φ m u hu

end helpers

end SCForest
end CritFPTAS
