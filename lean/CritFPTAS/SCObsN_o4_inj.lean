import CritFPTAS.SCObsDefsPlan

/-!
# SC-OBS (obligation `scobs`): node `o4_inj` (node file, sorry-free)

Frozen statement: `CritFPTAS.SCObs.o4_inj : O4InjStmt` (`lean/CritFPTAS/SCObsSubNodes.lean:72`;
proposition `O4InjStmt`, `lean/CritFPTAS/SCObsDefsPlan.lean:259`); report
`formalization/reports/SCOBS-design.md` §11.3 (node table, hint) and §12.o4_inj.
May assume: nothing.

**Source** (report §4.3; observations.md §2): the descents of the ordered-deletion tree are simple
paths ("its node set injects into simple paths"); used for "the hypothesis on `Gw`" and for
"Hölder against the nominal mass to `z`".

**Proof.** For a live slot word `γ` (`SCGen.opState ord (T, u) γ = some q`) the vertex sequence
`opPath γ = [v_0 = u, …, v_{|γ|}]` satisfies, by induction along `γ` (`List.reverseRecOn`):
* `opPath (γ ++ [k]) = opPath γ ++ [v']` with `(R', v')` the `k`-th child of `q = (R, v)`
  (`o4_inj_append`);
* the child facts `R' ⊆ R − v`, `v' ∈ R'`, `v ~ v'` (`SCGen.mem_kids`, `SCGen.kids_root_mem`,
  `IsSlotOrder`), so the invariant "`opPath γ` is a `Nodup` `H`-chain ending at `v`, and its other
  vertices lie outside `R`" propagates (`o4_inj_inv`): the node sets decrease, the new vertex is
  in the new set, every old vertex is outside it.
Hence `opPath γ ∈ pfrom H u`. Injectivity on live words (`o4_inj_injective`), again along `γ`:
equal paths have equal lengths, equal parent paths (hence equal parent words, by induction) and
equal last vertices; the `k`-th and `k'`-th children of one node have the vertices `(ord R v)[k]`,
`(ord R v)[k']` (`o4_inj_kids_snd`), and `ord R v` is `Nodup`, so `k = k'`. Finally
`wd d (opPath γ) = d^{-|γ|}`, the left side is a sum over the live part of the finite sigma set
`{(n, f) : n < L}` (`Finset.sum_sigma`, `Finset.sum_filter`), and an injection into `pfrom H u`
with nonnegative summands gives the bound (`Walks.sum_le_of_inj`). No hypothesis on `d`, `u ∈ T`
or the degrees is needed.

Main theorem `CritFPTAS.SCObs.N.o4_inj : O4InjStmt` (§11.2 convention); `N.o4_inj_proof` is the
same theorem under the name requested by the prover task.

Reuse (exact names): `CritFPTAS.SCGen.opState`, `SCGen.opState_append`, `SCGen.mem_kids`,
`SCGen.kids_root_mem`, `SCGen.kids`, `SCGen.IsSlotOrder` (sorry-free `SCGenOrdPath`; the child-fact
block is the one inside `SCGen.opState_inv`); `CritFPTAS.Walks.pfrom`, `Walks.mem_pfrom`,
`Walks.wd`, `Walks.wd_nonneg`, `Walks.sum_le_of_inj` (root `WalksCycleA`); Lean core / Mathlib
`List.reverseRecOn`, `List.range_succ`, `List.range_succ_eq_map`, `List.take_append_of_le_length`,
`List.take_of_length_le`, `List.map_congr_left`, `List.nodup_append`, `List.isChain_append`,
`List.append_inj`, `List.getElem?_inj`, `List.mem_of_getElem?`, `List.eq_nil_or_concat'`,
`List.ofFn_inj'`, `List.length_ofFn`, `Option.isSome_iff_exists`, `Finset.sum_sigma`,
`Finset.sum_filter`.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace CritFPTAS.SCObs.N

open Finset SimpleGraph Walks

section o4inj

variable {V : Type} [DecidableEq V] {d : ℕ}

/-- Helper: `opPath γ` has `|γ| + 1` vertices. -/
theorem o4_inj_length (ord : Finset V → V → List V) (T : Finset V) (u : V) (γ : List (Fin d)) :
    (opPath ord T u γ).length = γ.length + 1 := by
  simp [opPath]

/-- Helper: the empty word gives the one-vertex path `[u]`. -/
theorem o4_inj_nil (ord : Finset V → V → List V) (T : Finset V) (u : V) :
    opPath ord T u ([] : List (Fin d)) = [u] := by
  simp [opPath, SCGen.opState]

/-- Helper: `opPath γ` starts at `u`. -/
theorem o4_inj_head (ord : Finset V → V → List V) (T : Finset V) (u : V) (γ : List (Fin d)) :
    (opPath ord T u γ).head? = some u := by
  simp [opPath, List.range_succ_eq_map, SCGen.opState]

/-- Helper: one more slot appends the vertex of the new node. -/
theorem o4_inj_append (ord : Finset V → V → List V) (T : Finset V) (u : V) (γ : List (Fin d))
    (k : Fin d) :
    opPath ord T u (γ ++ [k]) =
      opPath ord T u γ ++ [((SCGen.opState ord (T, u) (γ ++ [k])).map Prod.snd).getD u] := by
  unfold opPath
  rw [List.length_append, List.length_singleton, List.range_succ, List.map_append,
    List.map_singleton]
  congr 1
  · refine List.map_congr_left (fun m hm => ?_)
    rw [List.mem_range] at hm
    rw [List.take_append_of_le_length (by omega)]
  · rw [List.take_of_length_le (by simp)]

/-- Helper: a prefix of a live word is live. -/
theorem o4_inj_live_prefix (ord : Finset V → V → List V) (T : Finset V) (u : V)
    (γ : List (Fin d)) (k : Fin d) (h : (SCGen.opState ord (T, u) (γ ++ [k])).isSome) :
    (SCGen.opState ord (T, u) γ).isSome := by
  rw [SCGen.opState_append] at h
  cases hγ : SCGen.opState ord (T, u) γ with
  | none => rw [hγ] at h; simp at h
  | some q => simp

/-- Helper: the `k`-th child along a slot list has the `k`-th slot vertex. -/
theorem o4_inj_kids_snd {R : Finset V} {l : List V} {k : ℕ} {p : Finset V × V}
    (h : (SCGen.kids R l)[k]? = some p) : l[k]? = some p.2 := by
  induction l generalizing R k with
  | nil => simp [SCGen.kids] at h
  | cons a l ih =>
    cases k with
    | zero =>
      simp only [SCGen.kids, List.getElem?_cons_zero, Option.some.injEq] at h
      subst h; simp
    | succ k =>
      simp only [SCGen.kids, List.getElem?_cons_succ] at h
      simpa using ih h

variable {H : SimpleGraph V} [DecidableRel H.Adj] {ord : Finset V → V → List V}

/-- Helper (the child-fact block of `SCGen.opState_inv`): a child `(R', v')` of `(R, v)` has
`R' ⊆ R − v`, `v' ∈ R'` and `v ~ v'`. -/
theorem o4_inj_child (hord : SCGen.IsSlotOrder H ord) {q p : Finset V × V}
    (hp : p ∈ SCGen.kids (q.1.erase q.2) (ord q.1 q.2)) :
    p.1 ⊆ q.1.erase q.2 ∧ p.2 ∈ p.1 ∧ H.Adj q.2 p.2 := by
  obtain ⟨h1, h2⟩ := SCGen.mem_kids hp
  have hroot : p.2 ∈ p.1 := SCGen.kids_root_mem (fun x hx => by
      have := ((hord q.1 q.2).2 x).1 hx
      exact mem_erase.2 ⟨this.2.1, this.1⟩) (hord q.1 q.2).1 hp
  exact ⟨h1, hroot, (((hord q.1 q.2).2 p.2).1 h2).2.2⟩

/-- Helper (invariant along a live descent): `opPath γ` is a `Nodup` `H`-chain ending at the node
vertex, and its other vertices lie outside the node set. -/
theorem o4_inj_inv (hord : SCGen.IsSlotOrder H ord) (T : Finset V) (u : V) (γ : List (Fin d)) :
    ∀ q, SCGen.opState ord (T, u) γ = some q →
      (opPath ord T u γ).Nodup ∧ (opPath ord T u γ).IsChain H.Adj ∧
      (opPath ord T u γ).getLast? = some q.2 ∧
      ∀ x ∈ opPath ord T u γ, x ≠ q.2 → x ∉ q.1 := by
  induction γ using List.reverseRecOn with
  | nil =>
    intro q hq
    simp only [SCGen.opState, Option.some.injEq] at hq
    subst hq
    rw [o4_inj_nil]
    refine ⟨List.nodup_singleton u, List.isChain_singleton u, rfl, ?_⟩
    intro x hx hne
    exact absurd (List.mem_singleton.1 hx) hne
  | append_singleton γ k ih =>
    intro q' hq'
    rw [SCGen.opState_append] at hq'
    cases hγ : SCGen.opState ord (T, u) γ with
    | none => rw [hγ] at hq'; simp at hq'
    | some q =>
      rw [hγ, Option.bind_some] at hq'
      obtain ⟨hsub, hroot, hadj⟩ := o4_inj_child hord (List.mem_of_getElem? hq')
      obtain ⟨hnd, hch, hlast, hout⟩ := ih q hγ
      have hlastv : ((SCGen.opState ord (T, u) (γ ++ [k])).map Prod.snd).getD u = q'.2 := by
        rw [SCGen.opState_append, hγ, Option.bind_some, hq']; rfl
      rw [o4_inj_append, hlastv]
      have hR : q'.2 ∈ q.1.erase q.2 := hsub hroot
      have hnotin : q'.2 ∉ opPath ord T u γ := by
        intro hx
        by_cases hxq : q'.2 = q.2
        · rw [hxq] at hR; simp at hR
        · exact hout _ hx hxq (mem_erase.1 hR).2
      refine ⟨?_, ?_, ?_, ?_⟩
      · refine List.nodup_append.2 ⟨hnd, List.nodup_singleton _, fun a ha b hb => ?_⟩
        rw [List.mem_singleton] at hb
        subst hb
        exact fun h => hnotin (h ▸ ha)
      · refine List.isChain_append.2 ⟨hch, List.isChain_singleton _, fun x hx y hy => ?_⟩
        rw [hlast, Option.mem_some_iff] at hx
        simp only [List.head?_cons, Option.mem_some_iff] at hy
        subst hx; subst hy
        exact hadj
      · simp
      · intro x hx hne hxR
        have hxR' := hsub hxR
        rcases List.mem_append.1 hx with hx | hx
        · by_cases hxq : x = q.2
          · rw [hxq] at hxR'; simp at hxR'
          · exact hout x hx hxq (mem_erase.1 hxR').2
        · exact hne (List.mem_singleton.1 hx)

/-- Helper: a live descent is a simple path from `u`. -/
theorem o4_inj_mem_pfrom [Fintype V] (hord : SCGen.IsSlotOrder H ord) (T : Finset V) (u : V)
    (γ : List (Fin d)) (hl : (SCGen.opState ord (T, u) γ).isSome) :
    opPath ord T u γ ∈ pfrom H u := by
  obtain ⟨q, hq⟩ := Option.isSome_iff_exists.1 hl
  obtain ⟨hnd, hch, -, -⟩ := o4_inj_inv hord T u γ q hq
  exact mem_pfrom.2 ⟨o4_inj_head ord T u γ, hnd, hch⟩

/-- Helper: distinct live words give distinct descents (at the first differing slot the two
children have distinct vertices, since `ord` is `Nodup`). -/
theorem o4_inj_injective (hord : SCGen.IsSlotOrder H ord) (T : Finset V) (u : V)
    (γ : List (Fin d)) :
    ∀ γ' : List (Fin d), (SCGen.opState ord (T, u) γ).isSome →
      (SCGen.opState ord (T, u) γ').isSome → opPath ord T u γ = opPath ord T u γ' →
      γ = γ' := by
  induction γ using List.reverseRecOn with
  | nil =>
    intro γ' _ _ h
    have hlen := congrArg List.length h
    rw [o4_inj_length, o4_inj_length] at hlen
    simp only [List.length_nil, zero_add] at hlen
    exact (List.length_eq_zero_iff.1 (by omega)).symm
  | append_singleton γ k ih =>
    intro γ' hl hl' h
    have hlen := congrArg List.length h
    rw [o4_inj_length, o4_inj_length] at hlen
    obtain ⟨γ0, k', rfl⟩ : ∃ γ0 k', γ' = γ0 ++ [k'] := by
      rcases List.eq_nil_or_concat' γ' with h0 | ⟨L, b, hb⟩
      · subst h0; simp at hlen
      · exact ⟨L, b, hb⟩
    rw [o4_inj_append, o4_inj_append] at h
    have hlen0 : (opPath ord T u γ).length = (opPath ord T u γ0).length := by
      rw [o4_inj_length, o4_inj_length]; simp at hlen; omega
    obtain ⟨h1, h2⟩ := List.append_inj h hlen0
    have hpre := o4_inj_live_prefix ord T u γ k hl
    have e := ih γ0 hpre (o4_inj_live_prefix ord T u γ0 k' hl') h1
    subst e
    obtain ⟨q, hq⟩ := Option.isSome_iff_exists.1 hpre
    simp only [SCGen.opState_append, hq, Option.bind_some] at hl hl' h2
    obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 hl
    obtain ⟨p', hp'⟩ := Option.isSome_iff_exists.1 hl'
    rw [hp, hp'] at h2
    simp only [Option.map_some, Option.getD_some, List.cons.injEq, and_true] at h2
    have e1 := o4_inj_kids_snd hp
    have e2 := o4_inj_kids_snd hp'
    rw [h2, ← e2] at e1
    have hk : (k : ℕ) < (ord q.1 q.2).length := by
      rcases List.getElem?_eq_some_iff.1 (o4_inj_kids_snd hp) with ⟨hlt, -⟩
      exact hlt
    have hkk : (k : ℕ) = k' := (List.getElem?_inj hk (hord q.1 q.2).1).1 e1
    rw [Fin.ext hkk]

end o4inj

/-- **O4-INJ** (report §4.3; observations.md §2): the descents of the ordered-deletion tree are
simple paths, injectively, with `wd d (opPath γ) = d^{-|γ|}`; hence the weighted sum over live
words of length `< L` is at most the weighted sum over simple paths from `u`, for every `d`. -/
theorem o4_inj : O4InjStmt := by
  intro V _ _ H _ d ord hord T u F hF L
  set φ : (Σ n, Fin n → Fin d) → List V := fun x => opPath ord T u (List.ofFn x.2) with hφ
  set S : Finset (Σ n, Fin n → Fin d) :=
    ((range L).sigma (fun n => (univ : Finset (Fin n → Fin d)))).filter
      (fun x => (SCGen.opState ord (T, u) (List.ofFn x.2)).isSome) with hS
  have e1 : (∑ n ∈ range L, ∑ f : Fin n → Fin d,
      (if (SCGen.opState ord (T, u) (List.ofFn f)).isSome then
        ((d : ℝ)⁻¹) ^ n * F (opPath ord T u (List.ofFn f)) else 0)) =
      ∑ x ∈ S, wd d (φ x) * F (φ x) := by
    rw [hS, Finset.sum_filter, Finset.sum_sigma]
    refine sum_congr rfl fun n _ => sum_congr rfl fun f _ => ?_
    have hw : wd d (φ ⟨n, f⟩) = ((d : ℝ)⁻¹) ^ n := by
      simp only [hφ, wd, o4_inj_length, List.length_ofFn, Nat.add_sub_cancel]
    rw [hw]
  rw [e1]
  refine Walks.sum_le_of_inj φ (fun l _ => mul_nonneg (wd_nonneg d l) (hF l)) ?_ ?_
    (fun x _ => le_rfl)
  · intro x hx
    rw [hS, Finset.mem_filter] at hx
    exact o4_inj_mem_pfrom hord T u (List.ofFn x.2) hx.2
  · intro x hx y hy hxy
    rw [hS, Finset.mem_filter] at hx hy
    exact List.ofFn_inj'.1 (o4_inj_injective hord T u _ _ hx.2 hy.2 hxy)

/-- The node theorem under the name requested by the prover task (same type as `N.o4_inj`). -/
theorem o4_inj_proof : O4InjStmt := o4_inj

end CritFPTAS.SCObs.N
