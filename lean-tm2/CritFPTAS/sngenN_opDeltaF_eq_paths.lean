import CritFPTAS.SCGenAPI

/-!
# SCGEN node `opDeltaF_eq_paths` (obligation `sngen`, OPF family, round 1 parallel proving)

Proof of the frozen statement `CritFPTAS.SCGen.opDeltaF_eq_paths` (`SCGenOrdPathFun.lean:80`, node
**OPF-UNROLL**; `may_assume`: `opDeltaF_rec`, taken as the explicit hypothesis `H_opDeltaF_rec`,
whose type is the frozen statement of `CritFPTAS.SCGen.opDeltaF_rec`, `SCGenOrdPathFun.lean:69`,
verbatim).  Node-file convention of `reports/SCGEN-design.md` §12.2: imports the sorry-free family
module `CritFPTAS.SCGenAPI` only (never the template `SCGenOrdPathFun`), namespace
`CritFPTAS.SCGen.N`, the family's `open`/`variable` lines.

Source (template docstring, quoted): "**OPF-UNROLL** (clocks §2 "stopping at first entrance to a
given function's support"): `Δ_T(i, f) = Σ_Γ (−1)^{|Γ|} ∏_h p^{T_h}(v_h) · Δ_{end Γ}(f)` over the
ordered paths from `(T, i)` stopped at their first entrance to `U`."  Source sentence
(`proof/clocks.md` §2 `:70`): "For the column at `z`, start a covariance descent at `z`, stopping at
first entrance to a given function's support and bounding its conditional oscillation by a
constant."

Proof (the pattern of `opDelta_eq_paths`, `SCGenOrdPath`, with the terminal factor
`Δ_{end Γ}(f)` in place of `1`).  Induction on the fuel `n` of `opathsUN`, for all roots `(T, i)`
with `i ∈ T` and `|T| < n`.  If `i ∈ U` the only path is the empty one, with `opathW [] = 1` and
`opEnd (T, i) [] = (T, i)`.  If `i ∉ U`, the paths are `p :: γ` over the children `p` of `(T, i)`
(`sum_map_flatMap`); `H_opDeltaF_rec` writes `Δ_T(i, f) = −Σ_p p^{p.1}(p.2) Δ_{p.1}(p.2, f)`, and
for each child the IH (`p.2 ∈ p.1` by `kids_root_mem`, `|p.1| ≤ |T| − 1` by `mem_kids`) together
with `opathW (p :: γ) = −p^{p.1}(p.2) · opathW γ` and `opEnd (T, i) (p :: γ) = opEnd p γ`
(`List.getLast?_cons`, `Option.getD_some`) gives the child's term (`List.sum_map_mul_left`).

Reused (exact names): `CritFPTAS.SCGen.opDeltaF`, `opathsUN`, `opathsU`, `opEnd` (SCGenAPI);
`CritFPTAS.SCGen.Zf`, `occf`, `kids`, `IsSlotOrder`, `opathW`, `mem_kids`, `kids_root_mem`,
`sum_map_flatMap` (SCGenOrdPath); the proof skeleton of `CritFPTAS.SCGen.opDelta_eq_paths`
(SCGenOrdPath); Lean core `List.getLast?_cons`, `List.getLast?_nil`, `Option.getD_some`,
`List.map_map`, `List.map_congr_left`, `List.sum_map_mul_left`, `List.map_cons`, `List.prod_cons`;
Mathlib `Finset.card_le_card`, `Finset.card_erase_of_mem`, `Finset.card_pos`,
`Finset.erase_subset`, `Finset.mem_erase`.
-/

noncomputable section

set_option linter.unusedSectionVars false
-- the binder names inside the verbatim `may_assume` hypothesis `H_opDeltaF_rec` are unused
set_option linter.unusedVariables false

namespace CritFPTAS.SCGen.N

open Finset

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {K : Type*} [Field K]

/-- The last node of a nonempty path `p :: γ` from any root is the last node of `γ` from `p`. -/
theorem opDeltaF_eq_paths_opEnd_cons (r p : Finset V × V) (γ : List (Finset V × V)) :
    opEnd r (p :: γ) = opEnd p γ := by
  unfold opEnd
  rw [List.getLast?_cons, Option.getD_some]

/-- The weight of a path `p :: γ` is `−p^{p.1}(p.2)` times the weight of `γ`. -/
theorem opDeltaF_eq_paths_opathW_cons (b : V → K) (p : Finset V × V) (γ : List (Finset V × V)) :
    opathW G b (p :: γ) = -occf G b p.1 p.2 * opathW G b γ := by
  simp only [opathW, List.map_cons, List.prod_cons]

/-- Fuel form of the unrolling: for every fuel `n > |T|`, `Δ_T(i, f)` is the sum over
`opathsUN ord n T i U`, given the one-step recursion `H_opDeltaF_rec`. -/
theorem opDeltaF_eq_paths_fuel (b : V → K) {ord : Finset V → V → List V}
    (hord : IsSlotOrder G ord) {U : Finset V} (f : Finset V → K) (hfU : ∀ J, f J = f (J ∩ U))
    (H_opDeltaF_rec : ∀ (b : V → K) {ord : Finset V → V → List V} (hord : IsSlotOrder G ord) {T :
      Finset V} {i : V} (hi : i ∈ T) {U : Finset V} (hiU : i ∉ U) (f : Finset V → K) (hfU : ∀ J, f J
      = f (J ∩ U)) (hZ : ∀ R ⊆ T, Zf G b R ≠ 0), opDeltaF G b T i f = -((kids (T.erase i) (ord T
      i)).map (fun p => occf G b p.1 p.2 * opDeltaF G b p.1 p.2 f)).sum) :
    ∀ (n : ℕ) (T : Finset V) (i : V), i ∈ T → T.card < n → (∀ R ⊆ T, Zf G b R ≠ 0) →
      opDeltaF G b T i f =
        ((opathsUN ord n T i U).map (fun Γ =>
          opathW G b Γ * opDeltaF G b (opEnd (T, i) Γ).1 (opEnd (T, i) Γ).2 f)).sum := by
  intro n
  induction n with
  | zero => intro T i _ h; omega
  | succ n ih =>
    intro T i hi hcard hZ
    unfold opathsUN
    by_cases hiU : i ∈ U
    · rw [if_pos hiU]
      simp [opathW, opEnd]
    · rw [if_neg hiU, sum_map_flatMap, H_opDeltaF_rec b hord hi hiU f hfU hZ]
      have hcong : (kids (T.erase i) (ord T i)).map
          (fun p => (((opathsUN ord n p.1 p.2 U).map (fun γ => p :: γ)).map (fun Γ =>
            opathW G b Γ * opDeltaF G b (opEnd (T, i) Γ).1 (opEnd (T, i) Γ).2 f)).sum) =
          (kids (T.erase i) (ord T i)).map
            (fun p => (-1 : K) * (occf G b p.1 p.2 * opDeltaF G b p.1 p.2 f)) := by
        refine List.map_congr_left fun p hp => ?_
        obtain ⟨hp1, _⟩ := mem_kids hp
        have hroot : p.2 ∈ p.1 := kids_root_mem (fun x hx => by
            have := ((hord T i).2 x).1 hx
            exact mem_erase.2 ⟨this.2.1, this.1⟩) (hord T i).1 hp
        have hc : p.1.card < n := by
          have := card_le_card hp1
          have hT1 := card_pos.2 ⟨i, hi⟩
          rw [card_erase_of_mem hi] at this
          omega
        rw [ih p.1 p.2 hroot hc (fun R hR => hZ R (hR.trans (hp1.trans (erase_subset i T)))),
          List.map_map]
        have hfun : ((fun Γ => opathW G b Γ * opDeltaF G b (opEnd (T, i) Γ).1
              (opEnd (T, i) Γ).2 f) ∘ fun γ => p :: γ) =
            fun γ => -occf G b p.1 p.2 *
              (opathW G b γ * opDeltaF G b (opEnd p γ).1 (opEnd p γ).2 f) := by
          funext γ
          simp only [Function.comp_apply, opDeltaF_eq_paths_opathW_cons,
            opDeltaF_eq_paths_opEnd_cons]
          ring
        rw [hfun, List.sum_map_mul_left]
        ring
      rw [hcong, List.sum_map_mul_left]
      ring

/-- **OPF-UNROLL** (clocks §2 "stopping at first entrance to a given function's support"):
`Δ_T(i, f) = Σ_Γ (−1)^{|Γ|} ∏_h p^{T_h}(v_h) · Δ_{end Γ}(f)` over the ordered paths from `(T, i)`
stopped at their first entrance to `U`.  (Node name of the §12.2 convention, used by the assembly
`sngenFinal` as `N.opDeltaF_eq_paths`; binders and conclusion verbatim the frozen statement, plus
the `may_assume` hypothesis `H_opDeltaF_rec`.) -/
theorem opDeltaF_eq_paths (b : V → K) {ord : Finset V → V → List V} (hord : IsSlotOrder G ord)
    {T : Finset V} {i : V} (hi : i ∈ T) {U : Finset V} (f : Finset V → K)
    (hfU : ∀ J, f J = f (J ∩ U)) (hZ : ∀ R ⊆ T, Zf G b R ≠ 0)
    (H_opDeltaF_rec : ∀ (b : V → K) {ord : Finset V → V → List V} (hord : IsSlotOrder G ord) {T :
      Finset V} {i : V} (hi : i ∈ T) {U : Finset V} (hiU : i ∉ U) (f : Finset V → K) (hfU : ∀ J, f J
      = f (J ∩ U)) (hZ : ∀ R ⊆ T, Zf G b R ≠ 0), opDeltaF G b T i f = -((kids (T.erase i) (ord T
      i)).map (fun p => occf G b p.1 p.2 * opDeltaF G b p.1 p.2 f)).sum) :
    opDeltaF G b T i f =
      ((opathsU ord T i U).map (fun Γ =>
        opathW G b Γ * opDeltaF G b (opEnd (T, i) Γ).1 (opEnd (T, i) Γ).2 f)).sum :=
  opDeltaF_eq_paths_fuel b hord f hfU H_opDeltaF_rec (T.card + 1) T i hi (Nat.lt_succ_self _) hZ

/-- **OPF-UNROLL**, the same statement under the name `opDeltaF_eq_paths_proof` requested by the
round-1 task (type: the frozen statement of `CritFPTAS.SCGen.opDeltaF_eq_paths` with the
`may_assume` hypothesis `H_opDeltaF_rec`, both verbatim). -/
theorem opDeltaF_eq_paths_proof (b : V → K) {ord : Finset V → V → List V}
    (hord : IsSlotOrder G ord)
    {T : Finset V} {i : V} (hi : i ∈ T) {U : Finset V} (f : Finset V → K)
    (hfU : ∀ J, f J = f (J ∩ U)) (hZ : ∀ R ⊆ T, Zf G b R ≠ 0)
    (H_opDeltaF_rec : ∀ (b : V → K) {ord : Finset V → V → List V} (hord : IsSlotOrder G ord) {T :
      Finset V} {i : V} (hi : i ∈ T) {U : Finset V} (hiU : i ∉ U) (f : Finset V → K) (hfU : ∀ J, f J
      = f (J ∩ U)) (hZ : ∀ R ⊆ T, Zf G b R ≠ 0), opDeltaF G b T i f = -((kids (T.erase i) (ord T
      i)).map (fun p => occf G b p.1 p.2 * opDeltaF G b p.1 p.2 f)).sum) :
    opDeltaF G b T i f =
      ((opathsU ord T i U).map (fun Γ =>
        opathW G b Γ * opDeltaF G b (opEnd (T, i) Γ).1 (opEnd (T, i) Γ).2 f)).sum :=
  opDeltaF_eq_paths b hord hi f hfU hZ H_opDeltaF_rec

end CritFPTAS.SCGen.N
