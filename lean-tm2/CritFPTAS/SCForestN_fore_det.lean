import CritFPTAS.SCForestForeDefs

/-!
# SC-FOREST node [FD-ASM] `fore_det` (obligation `scforest`, round 2)

Statement: `ForeDetStmt d` (`SCForestForeBase.lean`, the deterministic half of [F-FORE]), proved from
the five frozen round-2 sub-statements of `SCForestForeDefs.lean`, taken as the `may_assume`
hypotheses `H_fore_class`, `H_fore_f7`, `H_fore_paid`, `H_fore_sum`, `H_fore_last` (report
`SCFOREST-design.md` §15). Written by the round-2 planner to check that the split composes.

Source (forest.md §2.3): "On the actual pivot prefix charge each remaining ear to its prescribed
forecast … This pays for those ears whose success is counted. Consider any unpaid ear … Thus the total
unpaid cost is bounded by `Σ_{D>Ah} … ≤ Σ_{D>Ah} C d^{-εD} W_{⌈3D⌉}` … Combine the two orientations."

Proof. Constants `C₀ = 5`, `K₁ = 10`, `C₂ = 6`, `ε = 1/20`, `C₃ = d⁴`, `C₄` of [FD-LAST], `C'` of
[FD-SUM] at `C₀ = 5`, `A₀ = 510`. Split the chords of `foreW` into: meeting a tree assigned to the
newest pivot ([FD-LAST]); forward counted ([FD-PAID], first conjunct); reversed counted ([FD-PAID],
second conjunct); the rest. A chord of the rest is oriented by its owners (`¬ SameOwner`), its later
owner is not the newest pivot (else it is in the first class), so [FD-CLASS] gives a success at its own
departure in one orientation; that success is not counted, so a later success exists, and [FD-F7]
gives its witness; [FD-SUM] sums the rest.
-/

set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace CritFPTAS
namespace SCForest
namespace N

open Finset Walks SimpleGraph SCGreen

section foreDet

variable {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}

/-- Distinct members of a list have distinct chronological indices. -/
lemma fore_det_pivIdx_ne {l : List V} {a b : V} (ha : a ∈ l) (hb : b ∈ l) (hab : a ≠ b) :
    pivIdx l a ≠ pivIdx l b := by
  unfold pivIdx
  have h1 := List.idxOf_lt_length_of_mem ha
  have h2 := List.idxOf_lt_length_of_mem hb
  have h3 : l.idxOf a ≠ l.idxOf b := fun h => hab ((List.idxOf_inj ha).1 h)
  omega

/-- The owner of a rooted exterior vertex is a pivot. -/
lemma fore_det_owner_mem (P : DirectedProblem V d) (l : List V) (a : ExtData V)
    (ha : extAdm d V P l a) {x : V} (hx : Rooted (exH P l) (exX P l) x) :
    a.2 (treeRoot (exH P l) (exX P l) a.1 x) ∈ l := by
  have hX := (fd_arm_spec ha.1 _ x hx rfl).2.2.2.2.1
  exact List.mem_toFinset.1 (ha.2 _ hX).1

/-- A member with the largest chronological index is the head. -/
lemma fore_det_head {l : List V} {v : V} (hv : v ∈ l) (h : l.length ≤ pivIdx l v + 1) :
    l.head? = some v := by
  cases l with
  | nil => simp at hv
  | cons b l' =>
    by_cases hbv : b = v
    · simp [hbv]
    · exfalso
      have hv' : v ∈ l' := (List.mem_cons.1 hv).resolve_left (Ne.symm hbv)
      have hlt := List.idxOf_lt_length_of_mem hv'
      unfold pivIdx at h
      rw [List.idxOf_cons_ne _ hbv] at h
      simp only [List.length_cons] at h
      omega

/-- **One unpaid chord.** A chord of `foreW` (constants `5, 10, 6`) oriented `ownIdx x < ownIdx y`
that is neither in the last-pivot class nor counted in either orientation has an (F7) witness. -/
theorem fore_det_wit (H_fore_class : ForeClassStmt d) (H_fore_f7 : ForeF7Stmt d) {A : ℕ}
    (hA : 510 ≤ A) (P : DirectedProblem V d) (l : List V) (hl : IsLive P.GS P.root l)
    (a : ExtData V) (ha : extAdm d V P l a) {h : ℕ} (hh : 1 ≤ h) (e : Sym2 V) (x y : V)
    (hexy : e = s(x, y))
    (he : e ∈ chords (exH P l) (exX P l) a.1)
    (hcr : Crowded (exH P l) (exX P l) a.1 h e)
    (hso : ¬ SameOwner (exH P l) (exX P l) a.1 a.2 e)
    (hK : 10 * h < edgeDepth (exH P l) (exX P l) e)
    (hmid : ¬ MidTest (exH P l) (exX P l) P.GS l a.1 a.2 6 h e)
    (hord : ownIdx (exH P l) (exX P l) l a.1 a.2 x < ownIdx (exH P l) (exX P l) l a.1 a.2 y)
    (hL : ¬ FdLast P l a e) (hF : ¬ FdCntF P 5 10 A h l a e)
    (hR : ¬ FdCntR P 5 10 A h l a e) :
    FdF7Wit (exH P l) (exX P l) a.1 5 A h e := by
  classical
  subst hexy
  have hrooted : ∀ z ∈ s(x, y), Rooted (exH P l) (exX P l) z := (Finset.mem_filter.1 he).2.2.1
  have hyr := hrooted y (Sym2.mem_mk_right x y)
  have hroot : treeRoot (exH P l) (exX P l) a.1 x ≠ treeRoot (exH P l) (exX P l) a.1 y :=
    fun h' => hso ⟨x, y, rfl, Or.inl h'⟩
  have hyl : a.2 (treeRoot (exH P l) (exX P l) a.1 y) ∈ l := fore_det_owner_mem P l a ha hyr
  have hjt : ownIdx (exH P l) (exX P l) l a.1 a.2 y + 1 < l.length := by
    by_contra hc
    exact hL ⟨y, Sym2.mem_mk_right x y, fore_det_head hyl (by unfold ownIdx at hc; omega)⟩
  rcases H_fore_class 5 10 6 le_rfl (by norm_num) V P l hl a ha h hh x y he hcr hso hK hmid hord
      hjt with hP | hP
  · -- forward orientation
    have hnc : ¬ foreCounted (foreTest P.GS ∅ 5 10 h) (2 * A * h) (fdEarF P l a x y)
        (ownIdx (exH P l) (exX P l) l a.1 a.2 x) (ownIdx (exH P l) (exX P l) l a.1 a.2 y) :=
      fun hc => hF ⟨x, y, rfl, hso, hord, hc⟩
    have hex : ∃ s', ownIdx (exH P l) (exX P l) l a.1 a.2 y + 2 * A * h < s' ∧
        foreTest P.GS ∅ 5 10 h (fdEarF P l a x y) (ownIdx (exH P l) (exX P l) l a.1 a.2 x) s' := by
      by_contra hne
      push Not at hne
      exact hnc ⟨hP, fun s' hs' => hne s' hs'⟩
    obtain ⟨s', hs', hT⟩ := hex
    have hτlen : (l.drop (l.length - 1 - ownIdx (exH P l) (exX P l) l a.1 a.2 y)).length =
        ownIdx (exH P l) (exX P l) l a.1 a.2 y + 1 := by
      simp only [List.length_drop]; omega
    exact H_fore_f7 5 10 A le_rfl (by omega) V P l hl a ha h hh x y he hroot
      (l.drop (l.length - 1 - ownIdx (exH P l) (exX P l) l a.1 a.2 y))
      (by rw [← List.length_pos_iff]; omega) (fun v hv => List.mem_of_mem_drop hv)
      ∅ (Finset.empty_subset _) (ownIdx (exH P l) (exX P l) l a.1 a.2 x) s' (by omega)
      (by omega) hT
  · -- reversed orientation
    obtain ⟨-, hT0⟩ := hP
    have hnc : ¬ foreCounted (foreTest P.GS l.head?.toFinset 5 10 h) (2 * A * h)
        (fdEarR P l a x y) (l.length - 2 - ownIdx (exH P l) (exX P l) l a.1 a.2 y)
        (l.length - 2 - ownIdx (exH P l) (exX P l) l a.1 a.2 x) :=
      fun hc => hR ⟨x, y, rfl, hso, hord, hjt, hc⟩
    have hex : ∃ s', l.length - 2 - ownIdx (exH P l) (exX P l) l a.1 a.2 x + 2 * A * h < s' ∧
        foreTest P.GS l.head?.toFinset 5 10 h (fdEarR P l a x y)
          (l.length - 2 - ownIdx (exH P l) (exX P l) l a.1 a.2 y) s' := by
      by_contra hne
      push Not at hne
      exact hnc ⟨hT0, fun s' hs' => hne s' hs'⟩
    obtain ⟨s', hs', hT⟩ := hex
    have hτlen : (l.reverse.dropLast.drop (ownIdx (exH P l) (exX P l) l a.1 a.2 x)).length =
        l.length - 1 - ownIdx (exH P l) (exX P l) l a.1 a.2 x := by
      simp only [List.length_drop, List.length_dropLast, List.length_reverse]
    have he' : s(y, x) ∈ chords (exH P l) (exX P l) a.1 := by rw [Sym2.eq_swap]; exact he
    have hRm : l.head?.toFinset ⊆ l.toFinset := by
      intro v hv
      exact List.mem_toFinset.2 (List.mem_of_mem_head? (Option.mem_toFinset.1 hv))
    have hw := H_fore_f7 5 10 A le_rfl (by omega) V P l hl a ha h hh y x he' (Ne.symm hroot)
      (l.reverse.dropLast.drop (ownIdx (exH P l) (exX P l) l a.1 a.2 x))
      (by rw [← List.length_pos_iff]; omega)
      (fun v hv => List.mem_reverse.1 (List.mem_of_mem_dropLast (List.mem_of_mem_drop hv)))
      l.head?.toFinset hRm (l.length - 2 - ownIdx (exH P l) (exX P l) l a.1 a.2 y) s'
      (by omega) (by omega) hT
    rwa [Sym2.eq_swap] at hw

open Classical in
/-- **The split, on any set of chords.** -/
theorem fore_det_split (H_fore_class : ForeClassStmt d) (H_fore_f7 : ForeF7Stmt d)
    (H_fore_paid : ForePaidStmt d) {C' C₄ : ℝ}
    (HS : ∀ A : ℕ, 100 * 5 ≤ A →
      ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (l : List V),
        IsLive P.GS P.root l → ∀ a : ExtData V, extAdm d V P l a → ∀ h : ℕ, 1 ≤ h →
        ∀ E : Finset (Sym2 V), E ⊆ chords (exH P l) (exX P l) a.1 →
          (∀ e ∈ E, FdF7Wit (exH P l) (exX P l) a.1 5 A h e) →
          ∑ e ∈ E, ((d : ℝ)⁻¹) ^ (2 * edgeDepth (exH P l) (exX P l) e) ≤
            C' * remW (exH P l) (exX P l) d a.1 (1 / 20) A h)
    (HL : ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (l : List V),
      IsLive P.GS P.root l → ∀ a : ExtData V, extAdm d V P l a →
      ∑ e ∈ (chords (exH P l) (exX P l) a.1).filter (FdLast P l a),
        ((d : ℝ)⁻¹) ^ (2 * edgeDepth (exH P l) (exX P l) e) ≤ C₄)
    {A : ℕ} (hA : 510 ≤ A) (P : DirectedProblem V d) (l : List V) (hl : IsLive P.GS P.root l)
    (a : ExtData V) (ha : extAdm d V P l a) {h : ℕ} (hh : 1 ≤ h) :
    foreW (exH P l) (exX P l) P.GS d l a.1 a.2 6 10 h ≤
      (d : ℝ) ^ 4 * (forePsi (foreT P 5 10 h) (2 * A * h) P l +
        revPsi P (forePsi (foreT P 5 10 h) (2 * A * h)) l) + C₄ +
      C' * remW (exH P l) (exX P l) d a.1 (1 / 20) A h := by
  classical
  obtain ⟨hPF, hPR⟩ := H_fore_paid 5 10 A V P l hl a ha h hh
  have hLast := HL V P l hl a ha
  have hw0 : ∀ e : Sym2 V, (0 : ℝ) ≤ ((d : ℝ)⁻¹) ^ (2 * edgeDepth (exH P l) (exX P l) e) :=
    fun e => by positivity
  unfold foreW
  set F := (chords (exH P l) (exX P l) a.1).filter (fun e => Crowded (exH P l) (exX P l) a.1 h e ∧
      ¬ SameOwner (exH P l) (exX P l) a.1 a.2 e ∧ 10 * h < edgeDepth (exH P l) (exX P l) e ∧
      ¬ MidTest (exH P l) (exX P l) P.GS l a.1 a.2 6 h e) with hFdef
  have hFc : F ⊆ chords (exH P l) (exX P l) a.1 := Finset.filter_subset _ _
  have hFm : ∀ e ∈ F, e ∈ chords (exH P l) (exX P l) a.1 ∧ Crowded (exH P l) (exX P l) a.1 h e ∧
      ¬ SameOwner (exH P l) (exX P l) a.1 a.2 e ∧ 10 * h < edgeDepth (exH P l) (exX P l) e ∧
      ¬ MidTest (exH P l) (exX P l) P.GS l a.1 a.2 6 h e := fun e he => Finset.mem_filter.1 he
  set F1 := F.filter (fun e => ¬ FdLast P l a e) with hF1
  set F2 := F1.filter (fun e => ¬ FdCntF P 5 10 A h l a e) with hF2
  set F3 := F2.filter (fun e => ¬ FdCntR P 5 10 A h l a e) with hF3
  rw [← Finset.sum_filter_add_sum_filter_not F (FdLast P l a),
    ← Finset.sum_filter_add_sum_filter_not F1 (FdCntF P 5 10 A h l a),
    ← Finset.sum_filter_add_sum_filter_not F2 (FdCntR P 5 10 A h l a)]
  -- the four classes
  have b1 : ∑ e ∈ F.filter (FdLast P l a), ((d : ℝ)⁻¹) ^ (2 * edgeDepth (exH P l) (exX P l) e) ≤
      C₄ := by
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun e _ _ => hw0 e)) hLast
    intro e he
    rw [Finset.mem_filter] at he ⊢
    exact ⟨hFc he.1, he.2⟩
  have b2 : ∑ e ∈ F1.filter (FdCntF P 5 10 A h l a),
      ((d : ℝ)⁻¹) ^ (2 * edgeDepth (exH P l) (exX P l) e) ≤
        (d : ℝ) ^ 4 * forePsi (foreT P 5 10 h) (2 * A * h) P l := by
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun e _ _ => hw0 e)) hPF
    intro e he
    rw [Finset.mem_filter] at he ⊢
    exact ⟨hFc (Finset.mem_filter.1 he.1).1, he.2⟩
  have b3 : ∑ e ∈ F2.filter (FdCntR P 5 10 A h l a),
      ((d : ℝ)⁻¹) ^ (2 * edgeDepth (exH P l) (exX P l) e) ≤
        (d : ℝ) ^ 4 * revPsi P (forePsi (foreT P 5 10 h) (2 * A * h)) l := by
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun e _ _ => hw0 e)) hPR
    intro e he
    rw [Finset.mem_filter] at he ⊢
    exact ⟨hFc (Finset.mem_filter.1 (Finset.mem_filter.1 he.1).1).1, he.2⟩
  have b4 : ∑ e ∈ F3, ((d : ℝ)⁻¹) ^ (2 * edgeDepth (exH P l) (exX P l) e) ≤
      C' * remW (exH P l) (exX P l) d a.1 (1 / 20) A h := by
    refine HS A (by omega) V P l hl a ha h hh F3 ?_ ?_
    · intro e he
      exact hFc (Finset.mem_filter.1 (Finset.mem_filter.1 (Finset.mem_filter.1 he).1).1).1
    · intro e he
      have h3 := Finset.mem_filter.1 he
      have h2 := Finset.mem_filter.1 h3.1
      have h1 := Finset.mem_filter.1 h2.1
      obtain ⟨hec, hcr, hso, hK, hmid⟩ := hFm e h1.1
      induction e using Sym2.ind with
      | _ x y =>
        have hxr := (Finset.mem_filter.1 hec).2.2.1 x (Sym2.mem_mk_left x y)
        have hyr := (Finset.mem_filter.1 hec).2.2.1 y (Sym2.mem_mk_right x y)
        have hasg : a.2 (treeRoot (exH P l) (exX P l) a.1 x) ≠
            a.2 (treeRoot (exH P l) (exX P l) a.1 y) := fun h' => hso ⟨x, y, rfl, Or.inr h'⟩
        have hne := fore_det_pivIdx_ne (fore_det_owner_mem P l a ha hxr)
          (fore_det_owner_mem P l a ha hyr) hasg
        rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
        · exact fore_det_wit H_fore_class H_fore_f7 hA P l hl a ha hh _ x y rfl hec hcr hso hK
            hmid hlt h1.2 h2.2 h3.2
        · exact fore_det_wit H_fore_class H_fore_f7 hA P l hl a ha hh _ y x (Sym2.eq_swap) hec hcr
            hso hK hmid hgt h1.2 h2.2 h3.2
  linarith

end foreDet

/-- **[FD-ASM] The deterministic half of [F-FORE]** (`ForeDetStmt`, `SCForestForeBase.lean`) from the
five frozen round-2 sub-statements (`SCForestForeDefs.lean`). forest.md §2.3: "This pays for those
ears whose success is counted. Consider any unpaid ear … Thus the total unpaid cost is bounded by
`Σ_{D>Ah} C d^{-εD} W_{⌈3D⌉}` … Combine the two orientations." -/
theorem fore_det {d : ℕ} (hd : 2 ≤ d) (H_fore_class : ForeClassStmt d)
    (H_fore_f7 : ForeF7Stmt d) (H_fore_paid : ForePaidStmt d) (H_fore_sum : ForeSumStmt d)
    (H_fore_last : ForeLastStmt d) : ForeDetStmt d := by
  obtain ⟨C', hC', HS⟩ := H_fore_sum 5
  obtain ⟨C₄, hC₄, HL⟩ := H_fore_last
  refine ⟨5, 10, 6, 1 / 20, C', (d : ℝ) ^ 4, C₄, 510, by norm_num, by norm_num, by norm_num, hC',
    by positivity, hC₄, ?_⟩
  intro A hA V _ _ P l hl a ha h hh
  exact fore_det_split H_fore_class H_fore_f7 H_fore_paid HS HL hA P l hl a ha hh

end N
end SCForest
end CritFPTAS
