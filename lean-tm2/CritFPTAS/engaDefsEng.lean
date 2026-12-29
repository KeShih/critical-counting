import CritFPTAS.EngAM
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# ENGINE-A (obligation `enga`, v1): shared definitions, statement propositions, conditional
# assemblies (sorry-free)

Design log: `formalization/reports/ENGA-design.md` §12 (statement review v1 and the parallel
proving plan). This module is **sorry-free**; node proof files `lean/CritFPTAS/engaN_<node>.lean`
import it (never the skeleton `EngANodes.lean`, which contains the open nodes).

## Contents

1. **Definitions used by the node statements**, moved verbatim (v1) from the v0 skeleton
   `EngANodes.lean`: `WtBd`, `RecBd`, `CandBd`, `pot`, `mass`, and the proved `mass_nonneg`.
2. **The frozen node statements as propositions** `P_<node>`: the exact type of the frozen node
   `<node>` of `EngANodes.lean` (checked there by `example : P_<node> := @<node>`, so the two
   cannot drift apart). A node proof file proves `N.<node> : P_<a> → … → P_<node>`, taking the
   nodes it may assume as explicit hypotheses (report §12.5). These propositions appear only as
   hypotheses of conditional lemmas and node files, never in a target.
3. **Conditional assemblies** (`*_of`): the v0 skeleton proofs of `pot_runFrom`, `engA_error`
   and `engA_spec`, with the nodes they use as explicit hypotheses. The skeleton and the final
   assembly `engaFinal.lean` instantiate them.
-/

namespace CritFPTAS.EngA

open CriticalCounting.Ising.Cost CriticalCounting.Ising.Cost.TimeM CriticalCounting.Walks.Cost
open scoped RealInnerProductSpace

section Defs

variable {U X : Type} [DecidableEq U] [DecidableEq X]

/-- Weights of an instance in `[−1, 1]` (contact.md §5.3: "unary `a_j(u,ℓ) ∈ [−1,1]` and a final
weight `f(u_s) ∈ [−1,1]`"). -/
def WtBd (I : Inst U X) : Prop := (∀ j u ℓ, |I.wt j u ℓ| ≤ 1) ∧ ∀ u, |I.fin u| ≤ 1

/-- Records with weights in `[−1,1]` and nonnegative masses. -/
def RecBd (recs : List (Rec U X)) : Prop := ∀ c ∈ recs, |c.w| ≤ 1 ∧ 0 ≤ c.m

/-- Candidates with weights in `[−1,1]` and nonnegative masses. -/
def CandBd (cs : List (Cand X)) : Prop := ∀ c ∈ cs, |c.w| ≤ 1 ∧ 0 ≤ c.m

/-- The potential `V_j = Σ m · w · exInt(j, r, u, E)` of a record list (contact.md §5.2,
Theorem 2 proof step 1). -/
def pot (I : Inst U X) (j r : ℕ) (recs : List (Rec U X)) : ℚ :=
  (recs.map fun c => c.m * c.w * exInt I j r c.u c.E).sum

/-- The total mass of a record list. -/
def mass (recs : List (Rec U X)) : ℚ := (recs.map Rec.m).sum

omit [DecidableEq U] [DecidableEq X] in
theorem mass_nonneg {recs : List (Rec U X)} (hr : RecBd recs) : 0 ≤ mass recs := by
  unfold mass
  exact List.sum_nonneg fun x hx => by
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
    exact (hr c hc).2

end Defs

/-! ## The frozen node statements as propositions (v1)

Each `P_<node>` is the type of the frozen theorem `CritFPTAS.EngA.<node>` of `EngANodes.lean`
(the skeleton checks `example : P_<node> := @<node>`). -/

section Props

/-- Node E-REP (`exInt_gram_rep`). -/
def P_exInt_gram_rep : Prop :=
  ∀ {U X : Type} [DecidableEq U] [DecidableEq X] (I : Inst U X), WtBd I → ∀ (j r : ℕ) (u : U),
    ∃ (Λ : EuclideanSpace ℝ (Fin r → Fin I.L)) (Φ : List X → EuclideanSpace ℝ (Fin r → Fin I.L)),
      ‖Λ‖ ≤ 1 ∧ (∀ E, ‖Φ E‖ ≤ 1) ∧ (∀ E, (exInt I j r u E : ℝ) = ⟪Φ E, Λ⟫) ∧
      ∀ E E', (avoid I (E ++ E') u r : ℝ) = ⟪Φ E, Φ E'⟫

/-- Node E-HERD (`herdPool_error`). -/
def P_herdPool_error : Prop :=
  ∀ {U X : Type} [DecidableEq U] [DecidableEq X] (I : Inst U X), WtBd I → ∀ (M j r : ℕ),
    1 ≤ M → ∀ (u : U) (cs : List (Cand X)), CandBd cs →
    |((pot I j r (herdPool I M r u cs) : ℚ) : ℝ) -
        ((cs.map fun c => c.m * c.w * exInt I j r u c.E).sum : ℝ)| ≤
      ((cs.map Cand.m).sum : ℝ) / Real.sqrt (M : ℝ) ∧
    mass (herdPool I M r u cs) = (cs.map Cand.m).sum ∧ RecBd (herdPool I M r u cs)

/-- Node E-EXT (`extend_sum`). -/
def P_extend_sum : Prop :=
  ∀ {U X : Type} [DecidableEq U] [DecidableEq X] (I : Inst U X), WtBd I → ∀ (j r : ℕ)
    (c : Rec U X), |c.w| ≤ 1 ∧ 0 ≤ c.m → 0 < I.L →
    ((extend I j c).map fun p => p.2.m * p.2.w * exInt I (j + 1) r p.1 p.2.E).sum =
      c.m * c.w * exInt I j (r + 1) c.u c.E ∧
    ((extend I j c).map fun p => p.2.m).sum ≤ c.m ∧
    ∀ p ∈ extend I j c, |p.2.w| ≤ 1 ∧ 0 ≤ p.2.m

/-- Node E-STEP (`step_error`). -/
def P_step_error : Prop :=
  ∀ {U X : Type} [DecidableEq U] [DecidableEq X] (I : Inst U X), WtBd I → 0 < I.L →
    ∀ (M j r : ℕ), 1 ≤ M → ∀ (recs : List (Rec U X)), RecBd recs →
    |((pot I (j + 1) r (step I M j r recs) : ℚ) : ℝ) - (pot I j (r + 1) recs : ℝ)| ≤
      (mass recs : ℝ) / Real.sqrt (M : ℝ) ∧
    mass (step I M j r recs) ≤ mass recs ∧ RecBd (step I M j r recs)

/-- Node E-BITS (`engA_size_le`). -/
def P_engA_size_le : Prop :=
  ∃ C : ℕ, ∀ (U X : Type) [DecidableEq U] [DecidableEq X]
    (I : Inst U X) (start : List (Rec U X)) (D M : ℕ), I.Valid D start →
      sizeQ (engA I M start) ≤ (I.s + I.L + M + Nat.size D + 2) ^ C

/-- Node E-VAL (`engAM_val`). -/
def P_engAM_val : Prop :=
  ∀ {U X : Type} [DecidableEq U] [DecidableEq X] (I : Inst U X) (IM : InstM I) (cI : ℕ),
    IM.Honest cI → ∀ (M : ℕ) (start : List (Rec U X)),
    (engAM I IM.nextM IM.arrM IM.ersM IM.wtM IM.finM IM.ceU IM.ceX M start).val = engA I M start

/-- Node E-TIME (`engAM_time_le`). -/
def P_engAM_time_le : Prop :=
  ∃ C : ℕ, ∀ (U X : Type) [DecidableEq U] [Fintype U] [DecidableEq X]
    (I : Inst U X) (IM : InstM I) (start : List (Rec U X)) (M D nE cI : ℕ),
    I.Valid D start → ErsLE I start nE → IM.Honest cI →
      (engAM I IM.nextM IM.arrM IM.ersM IM.wtM IM.finM IM.ceU IM.ceX M start).time ≤
        (I.s + I.L + M + Fintype.card U + nE + start.length + Nat.size D + cI + IM.ceU + IM.ceX +
          2) ^ C

/-- Node E-VALS (`engAM_vals`, v1 sub-node of `engAM_val` and `engAM_time_le`). -/
def P_engAM_vals : Prop :=
  ∀ {U X : Type} [DecidableEq U] [DecidableEq X] (I : Inst U X) (IM : InstM I) (cI : ℕ),
    IM.Honest cI →
    (∀ (F : List X) (u : U) (r : ℕ),
      (avoidRowM I IM.nextM IM.arrM IM.ceU IM.ceX (I.L : ℚ) F u r).val = avoidRow I F u r) ∧
    (∀ (F : List X) (u : U) (r : ℕ),
      (avoidM I IM.nextM IM.arrM IM.ceU IM.ceX (I.L : ℚ) F u r).val = avoid I F u r) ∧
    (∀ (u : U) (r : ℕ) (c c' : Cand X),
      (gramEM I IM.nextM IM.arrM IM.ceU IM.ceX (I.L : ℚ) u r c c').val = gramE I u r c c') ∧
    (∀ (M r : ℕ) (u : U) (cs : List (Cand X)),
      (herdPoolM I IM.nextM IM.arrM IM.ceU IM.ceX (I.L : ℚ) (M : ℚ) M r u cs).val =
        herdPool I M r u cs) ∧
    (∀ (j : ℕ) (c : Rec U X),
      (extendM I IM.nextM IM.arrM IM.ersM IM.wtM IM.ceX (I.L : ℚ) j c).val = extend I j c) ∧
    (∀ (M j r : ℕ) (recs : List (Rec U X)),
      (stepM I IM.nextM IM.arrM IM.ersM IM.wtM IM.ceU IM.ceX (I.L : ℚ) (M : ℚ) M j r recs).val =
        step I M j r recs) ∧
    (∀ (M j r : ℕ) (recs : List (Rec U X)),
      (runFromM I IM.nextM IM.arrM IM.ersM IM.wtM IM.ceU IM.ceX (I.L : ℚ) (M : ℚ) M j r
        recs).val = runFrom I M j r recs)

/-- Node E-AVROW (`avoidRow_inv`, v1 sub-node). -/
def P_avoidRow_inv : Prop :=
  ∀ {U X : Type} [DecidableEq U] [DecidableEq X] [Fintype U] (I : Inst U X) (F : List X) (u : U)
    (r : ℕ),
    (∀ p ∈ avoidRow I F u r, OnGrid (I.L ^ r) 1 p.2 ∧ 0 ≤ p.2) ∧
    ((avoidRow I F u r).map Prod.snd).sum ≤ 1 ∧ (avoidRow I F u r).length ≤ Fintype.card U

/-- Node E-GRID (`step_grid`, v1 sub-node). -/
def P_step_grid : Prop :=
  ∀ {U X : Type} [DecidableEq U] [DecidableEq X] (I : Inst U X) (D nE M j r Q W e : ℕ),
    (∀ j u ℓ, OnGrid D 1 (I.wt j u ℓ)) → (∀ u ℓ, (I.ers u ℓ).length ≤ nE) →
    ∀ (recs : List (Rec U X)),
    (∀ c ∈ recs, OnGrid Q 1 c.m ∧ 0 ≤ c.m ∧ OnGrid W 1 c.w ∧ c.E.length ≤ e) → mass recs ≤ 1 →
    (∀ c ∈ step I M j r recs, OnGrid (Q * I.L * M) 1 c.m ∧ 0 ≤ c.m ∧ OnGrid (W * D) 1 c.w ∧
        c.E.length ≤ e + nE) ∧
      mass (step I M j r recs) ≤ 1 ∧ (step I M j r recs).length ≤ recs.length * I.L * M

/-- Node E-LEN (`step_length_le`, v1 sub-node). -/
def P_step_length_le : Prop :=
  ∀ {U X : Type} [DecidableEq U] [DecidableEq X] [Fintype U] (I : Inst U X) (M j r : ℕ)
    (recs : List (Rec U X)), (step I M j r recs).length ≤ Fintype.card U * M

/-- Node E-T-AVOID (`avoidM_time_le`, v1 sub-node). -/
def P_avoidM_time_le : Prop :=
  ∃ C : ℕ, ∀ (U X : Type) [DecidableEq U] [Fintype U] [DecidableEq X] (I : Inst U X)
    (IM : InstM I) (cI : ℕ), IM.Honest cI → ∀ (F : List X) (u : U) (r : ℕ),
      (avoidM I IM.nextM IM.arrM IM.ceU IM.ceX (I.L : ℚ) F u r).time ≤
        (r + I.L + Fintype.card U + F.length + cI + IM.ceU + IM.ceX + 2) ^ C

/-- Node E-T-HERD (`herdPoolM_time_le`, v1 sub-node). -/
def P_herdPoolM_time_le : Prop :=
  ∃ C : ℕ, ∀ (U X : Type) [DecidableEq U] [Fintype U] [DecidableEq X] (I : Inst U X)
    (IM : InstM I) (cI : ℕ), IM.Honest cI → 0 < I.L →
    ∀ (M r : ℕ) (u : U) (cs : List (Cand X)) (Q W e : ℕ), 0 < Q → 0 < W →
      (∀ c ∈ cs, OnGrid Q 1 c.m ∧ 0 ≤ c.m ∧ OnGrid W 1 c.w ∧ c.E.length ≤ e) →
      (cs.map Cand.m).sum ≤ 1 →
      (herdPoolM I IM.nextM IM.arrM IM.ceU IM.ceX (I.L : ℚ) (M : ℚ) M r u cs).time ≤
        (cs.length + M + r + I.L + Fintype.card U + e + Nat.size Q + Nat.size W + cI + IM.ceU +
          IM.ceX + 2) ^ C

/-- Node E-T-STEP (`stepM_time_le`, v1 sub-node). -/
def P_stepM_time_le : Prop :=
  ∃ C : ℕ, ∀ (U X : Type) [DecidableEq U] [Fintype U] [DecidableEq X] (I : Inst U X)
    (IM : InstM I) (cI D nE : ℕ), IM.Honest cI → 0 < I.L → 0 < D →
    (∀ j u ℓ, OnGrid D 1 (I.wt j u ℓ)) → (∀ u ℓ, (I.ers u ℓ).length ≤ nE) →
    ∀ (M j r : ℕ) (recs : List (Rec U X)) (Q W e : ℕ), 0 < Q → 0 < W →
      (∀ c ∈ recs, OnGrid Q 1 c.m ∧ 0 ≤ c.m ∧ OnGrid W 1 c.w ∧ c.E.length ≤ e) →
      mass recs ≤ 1 →
      (stepM I IM.nextM IM.arrM IM.ersM IM.wtM IM.ceU IM.ceX (I.L : ℚ) (M : ℚ) M j r recs).time ≤
        (recs.length + M + r + I.L + Fintype.card U + e + nE + Nat.size Q + Nat.size W +
          Nat.size D + cI + IM.ceU + IM.ceX + 2) ^ C

end Props

/-! ## Conditional assemblies (the v0 skeleton proofs, nodes as hypotheses) -/

section Of

variable {U X : Type} [DecidableEq U] [DecidableEq X]

/-- Theorem 2 summed over the cuts (proof step 5: "Sum over `j = 1..s`"), from `step_error`. -/
theorem pot_runFrom_of (H_step_error : P_step_error) (I : Inst U X) (hI : WtBd I)
    (hL : 0 < I.L) (M : ℕ) (hM : 1 ≤ M) :
    ∀ (r j : ℕ) (recs : List (Rec U X)), RecBd recs →
      |((pot I (j + r) 0 (runFrom I M j r recs) : ℚ) : ℝ) - (pot I j r recs : ℝ)| ≤
        (r : ℝ) * (mass recs : ℝ) / Real.sqrt (M : ℝ)
  | 0, j, recs, _ => by simp [runFrom]
  | r + 1, j, recs, hr => by
    obtain ⟨h1, h2, h3⟩ := H_step_error I hI hL M j r hM recs hr
    have ih := pot_runFrom_of H_step_error I hI hL M hM r (j + 1) (step I M j r recs) h3
    rw [show j + (r + 1) = j + 1 + r by omega]
    simp only [runFrom]
    have hm0 : (0 : ℝ) ≤ (mass (step I M j r recs) : ℝ) := by exact_mod_cast mass_nonneg h3
    have hm1 : ((mass (step I M j r recs) : ℚ) : ℝ) ≤ (mass recs : ℝ) := by exact_mod_cast h2
    have hsq : 0 < Real.sqrt (M : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hM)
    have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    have e1 : (r : ℝ) * (mass (step I M j r recs) : ℝ) / Real.sqrt M ≤
        (r : ℝ) * (mass recs : ℝ) / Real.sqrt M := by
      gcongr
    calc _ ≤ |((pot I (j + 1 + r) 0 (runFrom I M (j + 1) r (step I M j r recs)) : ℚ) : ℝ) -
              (pot I (j + 1) r (step I M j r recs) : ℝ)| +
            |((pot I (j + 1) r (step I M j r recs) : ℚ) : ℝ) - (pot I j (r + 1) recs : ℝ)| :=
          abs_sub_le _ _ _
      _ ≤ (r : ℝ) * (mass recs : ℝ) / Real.sqrt M + (mass recs : ℝ) / Real.sqrt M :=
          add_le_add (ih.trans e1) h1
      _ = ((r + 1 : ℕ) : ℝ) * (mass recs : ℝ) / Real.sqrt M := by push_cast; ring

/-- Corollary 3 (`|T̂ − T| ≤ s/√M`), from `step_error`. -/
theorem engA_error_of (H_step_error : P_step_error) (I : Inst U X) (start : List (Rec U X))
    (D M : ℕ) (hv : I.Valid D start) (hM : 1 ≤ M) :
    |(engA I M start : ℝ) - (target I start : ℝ)| ≤ (I.s : ℝ) / Real.sqrt (M : ℝ) := by
  have hg : ∀ {x : ℚ}, OnGrid D 1 x → |x| ≤ 1 := fun {x} h => by
    obtain ⟨_, _, h⟩ := h; exact_mod_cast h
  have hI : WtBd I := ⟨fun j u ℓ => hg (hv.wt_grid j u ℓ), fun u => hg (hv.fin_grid u)⟩
  have hr : RecBd start := fun c hc => ⟨hg (hv.start_w c hc), (hv.start_m c hc).2⟩
  have key := pot_runFrom_of H_step_error I hI hv.L_pos M hM I.s 0 start hr
  have e1 : engA I M start = pot I (0 + I.s) 0 (runFrom I M 0 I.s start) := by
    simp only [engA, pot, exInt]
  have e2 : target I start = pot I 0 I.s start := rfl
  rw [e1, e2]
  have hm1 : (mass start : ℝ) ≤ 1 := by exact_mod_cast hv.mass_le
  have hsq : 0 < Real.sqrt (M : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hM)
  refine key.trans ?_
  rw [div_le_div_iff_of_pos_right hsq]
  have : (0 : ℝ) ≤ I.s := Nat.cast_nonneg _
  nlinarith

end Of

/-- **ENGINE-A specification** from its nodes (the v0 assembly of `engA_spec`). -/
theorem engA_spec_of (H_step_error : P_step_error) (H_engA_size_le : P_engA_size_le)
    (H_engAM_val : P_engAM_val) (H_engAM_time_le : P_engAM_time_le) :
    ∃ C : ℕ, ∀ (U X : Type) [DecidableEq U] [Fintype U] [DecidableEq X]
    (I : Inst U X) (IM : InstM I) (start : List (Rec U X)) (M D nE cI : ℕ),
    I.Valid D start → ErsLE I start nE → IM.Honest cI → 1 ≤ M →
      |(engA I M start : ℝ) - (target I start : ℝ)| ≤ (I.s : ℝ) / Real.sqrt (M : ℝ) ∧
      sizeQ (engA I M start) ≤ (I.s + I.L + M + Nat.size D + 2) ^ C ∧
      (engAM I IM.nextM IM.arrM IM.ersM IM.wtM IM.finM IM.ceU IM.ceX M start).val =
        engA I M start ∧
      (engAM I IM.nextM IM.arrM IM.ersM IM.wtM IM.finM IM.ceU IM.ceX M start).time ≤
        (I.s + I.L + M + Fintype.card U + nE + start.length + Nat.size D + cI + IM.ceU + IM.ceX +
          2) ^ C := by
  obtain ⟨C₁, h₁⟩ := H_engA_size_le
  obtain ⟨C₂, h₂⟩ := H_engAM_time_le
  refine ⟨max C₁ C₂, fun U X _ _ _ I IM start M D nE cI hv hE hIM hM => ⟨?_, ?_, ?_, ?_⟩⟩
  · exact engA_error_of H_step_error I start D M hv hM
  · exact (h₁ U X I start D M hv).trans (Nat.pow_le_pow_right (by omega) (le_max_left _ _))
  · exact H_engAM_val I IM cI hIM M start
  · exact (h₂ U X I IM start M D nE cI hv hE hIM).trans
      (Nat.pow_le_pow_right (by omega) (le_max_right _ _))

end CritFPTAS.EngA
