import CritFPTAS.SCGenAPI

/-!
# SCGEN node `opDeltaF_rec` (obligation `sngen`, ORDERED-PATH function family, round 1)

Proof of the frozen statement `CritFPTAS.SCGen.opDeltaF_rec` (`SCGenOrdPathFun.lean:69`, node
**OPF-TELE**; `may_assume`: `Ef_sub_erase`).  Node-file convention of `reports/SCGEN-design.md`
§12.2: imports the sorry-free family module `CritFPTAS.SCGenAPI` only (never the template
`SCGenOrdPathFun`), namespace `CritFPTAS.SCGen.N`, the family's `open`/`variable` lines; the node
`N.opDeltaF_rec` has the frozen binders and conclusion verbatim plus the hypothesis
`(H_Ef_sub_erase : …)` copied from `scratch/sngen/plan/PlanSigs.lean`; `N.opDeltaF_rec_proof` is
the same theorem under the name requested by the round-1 task.

Source (template docstring, quoted): "**OPF-TELE** (sparse §4 "additional deletions `D_h` of
preceding vertices and earlier siblings"): off the support (`i ∉ U`),
`Δ_T(i, f) = −Σ_k p^{T_k}(u_k) Δ_{T_k}(u_k, f)` over the ordered-deletion children of `(T, i)`."

Proof.  Off the support, `f (J ∪ {i}) = f J` (`hfU` twice, `Finset.insert_inter_of_notMem`), so
`Δ_T(i, f) = E_{T−N[i]} f − E_{T−i} f`.  Telescoping any set function along the slot list
(`opDeltaF_rec_tele`, the pattern of `occf_tele`, induction on the list):
`E_R f − E_{R ∖ l} f = Σ_{(R_k, u_k) ∈ kids R l} (E_{R_k} f − E_{R_k − u_k} f)`; with `R = T − i`,
`l = ord T i`, `R ∖ l = T − N[i]` (`sdiff_ord_eq_delN`).  Each child term is
`p^{R_k}(u_k) Δ_{R_k}(u_k, f)` by `H_Ef_sub_erase` at `u_k ∈ R_k ⊆ T` (`kids_root_mem`, `mem_kids`),
`hZ` restricted to subsets of `R_k`.  `linear_combination`.

Reused (exact names): `CritFPTAS.SCGen.Ef`, `opDeltaF`, `occf`, `kids`, `IsSlotOrder`
(`SCGenAPI`/`SCGenOrdPath` definitions), `CritFPTAS.SCGen.sdiff_ord_eq_delN`, `mem_kids`,
`kids_root_mem` (`SCGenOrdPath`), the proof pattern of `CritFPTAS.SCGen.occf_tele` and
`opDelta_rec` (`SCGenOrdPath`); Mathlib `Finset.insert_inter_of_notMem`, `Finset.erase_subset`,
`Finset.mem_erase`, `List.map_congr_left`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.SCGen.N

open Finset

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {K : Type*} [Field K]

/-- Telescoping a set function along the slot list (generalizes `occf_tele`):
`g R − g (R ∖ l) = Σ_{(R_k, u_k) ∈ kids R l} (g R_k − g (R_k − u_k))`. -/
private theorem opDeltaF_rec_tele (g : Finset V → K) (l : List V) (R : Finset V) :
    g R - g (R \ l.toFinset) =
      ((kids R l).map (fun p => g p.1 - g (p.1.erase p.2))).sum := by
  induction l generalizing R with
  | nil => simp [kids]
  | cons u l ih =>
    have e : R \ (u :: l).toFinset = (R.erase u) \ l.toFinset := by
      ext x; simp only [mem_sdiff, List.toFinset_cons, mem_insert, List.mem_toFinset, mem_erase,
        not_or]; tauto
    rw [e]
    simp only [kids, List.map_cons, List.sum_cons]
    rw [← ih (R.erase u)]
    ring

/-- **OPF-TELE** (sparse §4 "additional deletions `D_h` of preceding vertices and earlier
siblings"): off the support (`i ∉ U`), `Δ_T(i, f) = −Σ_k p^{T_k}(u_k) Δ_{T_k}(u_k, f)` over the
ordered-deletion children of `(T, i)`.
(Node `N.opDeltaF_rec` of the frozen `CritFPTAS.SCGen.opDeltaF_rec`, `SCGenOrdPathFun.lean:69`;
frozen binders and conclusion verbatim, plus the `may_assume` hypothesis `H_Ef_sub_erase`.) -/
theorem opDeltaF_rec (b : V → K) {ord : Finset V → V → List V} (hord : IsSlotOrder G ord)
    {T : Finset V} {i : V} (hi : i ∈ T) {U : Finset V} (hiU : i ∉ U) (f : Finset V → K)
    (hfU : ∀ J, f J = f (J ∩ U)) (hZ : ∀ R ⊆ T, Zf G b R ≠ 0)
    (H_Ef_sub_erase : ∀ (b : V → K) {T : Finset V} {u : V} (hu : u ∈ T) (f : Finset V → K) (hZ : ∀ R
      ⊆ T, Zf G b R ≠ 0), Ef G b T f - Ef G b (T.erase u) f = occf G b T u * opDeltaF G b T u f) :
    opDeltaF G b T i f =
      -((kids (T.erase i) (ord T i)).map
          (fun p => occf G b p.1 p.2 * opDeltaF G b p.1 p.2 f)).sum := by
  -- off the support, inserting `i` does not change `f`
  have hins : (fun J => f (insert i J)) = f := by
    funext J
    rw [hfU (insert i J), Finset.insert_inter_of_notMem hiU, ← hfU J]
  have hL : opDeltaF G b T i f = Ef G b (delN G T i) f - Ef G b (T.erase i) f := by
    unfold opDeltaF
    rw [hins]
  -- telescoping `E_{T−i} f − E_{T−N[i]} f` along the slot list
  have ht := opDeltaF_rec_tele (fun R => Ef G b R f) (ord T i) (T.erase i)
  rw [sdiff_ord_eq_delN hord] at ht
  -- the slot list lies in `T − i` and has no repetition
  have hl : ∀ x ∈ ord T i, x ∈ T.erase i := fun x hx => by
    obtain ⟨h1, h2, _⟩ := ((hord T i).2 x).1 hx
    exact mem_erase.2 ⟨h2, h1⟩
  -- each child term is `p^{R_k}(u_k) Δ_{R_k}(u_k, f)`
  have hmap : (kids (T.erase i) (ord T i)).map
      (fun p => Ef G b p.1 f - Ef G b (p.1.erase p.2) f) =
      (kids (T.erase i) (ord T i)).map
        (fun p => occf G b p.1 p.2 * opDeltaF G b p.1 p.2 f) := by
    refine List.map_congr_left fun p hp => ?_
    have hsub : p.1 ⊆ T := (mem_kids hp).1.trans (erase_subset i T)
    exact H_Ef_sub_erase b (kids_root_mem hl (hord T i).1 hp) f
      (fun R hR => hZ R (hR.trans hsub))
  rw [hmap] at ht
  rw [hL]
  linear_combination -ht

/-- `opDeltaF_rec` under the name requested by the round-1 task (same type, verbatim). -/
theorem opDeltaF_rec_proof (b : V → K) {ord : Finset V → V → List V} (hord : IsSlotOrder G ord)
    {T : Finset V} {i : V} (hi : i ∈ T) {U : Finset V} (hiU : i ∉ U) (f : Finset V → K)
    (hfU : ∀ J, f J = f (J ∩ U)) (hZ : ∀ R ⊆ T, Zf G b R ≠ 0)
    (H_Ef_sub_erase : ∀ (b : V → K) {T : Finset V} {u : V} (hu : u ∈ T) (f : Finset V → K) (hZ : ∀ R
      ⊆ T, Zf G b R ≠ 0), Ef G b T f - Ef G b (T.erase u) f = occf G b T u * opDeltaF G b T u f) :
    opDeltaF G b T i f =
      -((kids (T.erase i) (ord T i)).map
          (fun p => occf G b p.1 p.2 * opDeltaF G b p.1 p.2 f)).sum :=
  opDeltaF_rec b hord hi hiU f hfU hZ H_Ef_sub_erase

end CritFPTAS.SCGen.N

end
