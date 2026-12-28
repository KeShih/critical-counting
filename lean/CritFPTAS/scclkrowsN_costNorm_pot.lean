import CritFPTAS.SCClkRowsDefsStmt
import CritFPTAS.sngreenN_bare_path_mass

/-!
# scclkrows node `costNorm_pot` ([COST-POT]): proof (sorry-free)

Frozen statement: `SCClkRowsNodes.lean` v1, line 56 (`CritFPTAS.SCClkRows.N.costNorm_pot`),
signature copied verbatim from `frozen/scclkrows/plan/PlanSigs.lean` (node-file convention, design
report §11.2). No `may_assume` hypotheses.

Source (clocks.md §1: "For deterministic vertex functions `f ≥ 0`, put `‖f‖_G = sup_x (G f)(x)`.
Then `‖f(v_j)‖_* ≤ C‖f‖_G`"; exterior.tex §`forecast`: "In particular `‖f(v_j)‖_* ≤ ‖f‖_G`"). Here
the constant is `C = 1`.

## Proof

For a list `l` (a bare path, newest vertex first) put
`Pot(l) = Σ_{l'} d^{-(|l'|-|l|)} f(head l')`, over the live lists `l'` of `G[S]` from the root that
have `l` as a suffix (the possible future bare paths through `l`; `costNorm_pot_Pot`).

* `costNorm_pot_step` (one-step potential inequality): for a live `l`,
  `f(head l) + d⁻¹ Σ_u [u :: l live] Pot(u :: l) ≤ Pot(l)`. The term `l' = l` gives `f(head l)`;
  the sets `{l' : u :: l <:+ l'}` are pairwise disjoint in `u` (two suffixes of `l'` of the same
  length coincide) and contained in `{l' : l <:+ l'} ∖ {l}`.
* `costNorm_pot_main` (induction on the horizon `k`, generalising the prefix): at every word `w`,
  `remSum (curVal f) k t w ≤ Pot(barePath w)`. On a bare-live row the current term is
  `f(v_t) = f(head (barePath w))` (`SCGreen.bare_path_mass_spec`), and the average of the next row's
  bounds is `d⁻¹ Σ_u [u :: barePath w live] Pot(u :: barePath w)` by the reused row identity
  `SCGreen.bare_path_mass_row` (each fresh `S`-neighbour of `v_t` occupies exactly one slot,
  `slot_cover`/`slot_inj`, chosen with probability `1/d`, `avgL_slot_ind`), after cancelling the
  nominal mass `mass d t > 0`; then `costNorm_pot_step`. Dead rows contribute `0`
  (`om_remSum_dead`).
* `costNorm_pot_le_green`: for every `l = v :: rest`, `Pot(l) ≤ Σ_y G(v,y) f(y)`: the map
  `m ++ l ↦ m ++ [v]` (`List.take`) is injective on the extensions of `l` and lands in the live lists
  from `v` (prefixes of live lists are live), with the same weight `d^{-|m|}` and head; and
  `Σ_{l'' live from v} d^{-(|l''|-1)} f(head l'') = Σ_y G(v,y) f(y)` (`costNorm_pot_live_green`,
  fibres over the head, `Walks.sum_path_eq_sum_live`, `Walks.greenFn_symm`).
* Main theorem: `K ≥ 0` (from `PotLe` at the root, all terms nonnegative) covers the dead words.

Reused: `SCGreen.bare_path_mass_row`, `SCGreen.bare_path_mass_spec` (sngreenN_bare_path_mass, root),
`SCGreen.barePath` (SCGreenDefs), `Walks.liveSet`, `Walks.IsLive`, `Walks.mem_liveSet`,
`Walks.sum_path_eq_sum_live` (WalksModel), `Walks.greenFn`, `Walks.greenFn_symm`,
`Walks.greenFn_nonneg` (WalksDefs), `om_remSum_dead`, `om_avgL_mono`, `remSum`, `UnifRem`
(ScaleDefs), `DeletionTree.avgL`, `DeletionTree.am_card_pos` (AngularMax), `mass` (Histories);
Mathlib/core `Finset.sum_biUnion`, `Finset.sum_image`, `Finset.sum_fiberwise`,
`Fintype.sum_option`, `Finset.add_sum_erase`, `List.suffix_of_suffix_length_le`,
`List.IsSuffix.eq_of_length`, `List.take_length_add_append`, `List.IsChain.prefix`,
`List.Nodup.sublist`.
-/

set_option linter.unusedSectionVars false

noncomputable section

namespace CritFPTAS
namespace SCClkRows
namespace NP

open Finset SimpleGraph

section costNormPotHelpers

variable {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}

/-- `f` at the head (newest vertex) of a list, `0` on the empty list. -/
def costNorm_pot_hv (f : V → ℝ) (l : List V) : ℝ :=
  match l.head? with
  | some y => f y
  | none => 0

theorem costNorm_pot_hv_nonneg {f : V → ℝ} (hf : ∀ y, 0 ≤ f y) (l : List V) :
    0 ≤ costNorm_pot_hv f l := by
  rcases l with _ | ⟨y, l⟩
  · simp [costNorm_pot_hv]
  · simp [costNorm_pot_hv, hf]

/-- The potential of a bare path `l` (newest first): the sum over the live lists `l'` of `G[S]`
from the root having `l` as a suffix of `d^{-(|l'|-|l|)} f(head l')`. -/
def costNorm_pot_Pot (P : DirectedProblem V d) (f : V → ℝ) (l : List V) : ℝ :=
  ∑ l' ∈ (Walks.liveSet P.GS P.root).filter (fun l' => l <:+ l'),
    ((d : ℝ)⁻¹) ^ (l'.length - l.length) * costNorm_pot_hv f l'

theorem costNorm_pot_Pot_nonneg (P : DirectedProblem V d) {f : V → ℝ} (hf : ∀ y, 0 ≤ f y)
    (l : List V) : 0 ≤ costNorm_pot_Pot P f l :=
  Finset.sum_nonneg fun l' _ =>
    mul_nonneg (pow_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) _) (costNorm_pot_hv_nonneg hf l')

/-- **One-step potential inequality.** For a live list `l` from the root,
`f(head l) + d⁻¹ Σ_u [u :: l live] Pot(u :: l) ≤ Pot(l)`. -/
theorem costNorm_pot_step (P : DirectedProblem V d) {f : V → ℝ} (hf : ∀ y, 0 ≤ f y)
    {l : List V} (hl : Walks.IsLive P.GS P.root l) :
    costNorm_pot_hv f l + (d : ℝ)⁻¹ * ∑ u : V,
      (if Walks.IsLive P.GS P.root (u :: l) then costNorm_pot_Pot P f (u :: l) else 0) ≤
      costNorm_pot_Pot P f l := by
  set L := Walks.liveSet P.GS P.root with hLdef
  set g : List V → ℝ := fun l' => ((d : ℝ)⁻¹) ^ (l'.length - l.length) * costNorm_pot_hv f l'
    with hg
  have hg0 : ∀ l', 0 ≤ g l' := fun l' =>
    mul_nonneg (pow_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) _) (costNorm_pot_hv_nonneg hf l')
  set A : V → Finset (List V) := fun u => L.filter (fun l' => (u :: l) <:+ l') with hA
  set B : Finset (List V) := L.filter (fun l' => l <:+ l') with hB
  have hPot : costNorm_pot_Pot P f l = ∑ l' ∈ B, g l' := rfl
  have hPotu : ∀ u, (d : ℝ)⁻¹ * costNorm_pot_Pot P f (u :: l) = ∑ l' ∈ A u, g l' := by
    intro u
    unfold costNorm_pot_Pot
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l' hl' => ?_
    have hlen : (u :: l).length ≤ l'.length := ((Finset.mem_filter.1 hl').2).length_le
    simp only [List.length_cons] at hlen
    simp only [hg, List.length_cons]
    rw [← mul_assoc, ← pow_succ']
    congr 2
    omega
  have hle1 : (d : ℝ)⁻¹ * ∑ u : V, (if Walks.IsLive P.GS P.root (u :: l) then
      costNorm_pot_Pot P f (u :: l) else 0) ≤ ∑ u : V, ∑ l' ∈ A u, g l' := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun u _ => ?_
    rw [← hPotu u]
    split_ifs
    · exact le_rfl
    · rw [mul_zero]
      exact mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) (costNorm_pot_Pot_nonneg P hf _)
  have hdisj : ((Finset.univ : Finset V) : Set V).PairwiseDisjoint A := by
    intro u _ u' _ huu'
    show Disjoint (A u) (A u')
    rw [Finset.disjoint_left]
    intro l' h1 h2
    have s1 := (Finset.mem_filter.1 h1).2
    have s2 := (Finset.mem_filter.1 h2).2
    have he := (List.suffix_of_suffix_length_le s1 s2 (by simp)).eq_of_length (by simp)
    exact huu' (List.cons_eq_cons.1 he).1
  have hbu : ∑ u : V, ∑ l' ∈ A u, g l' = ∑ l' ∈ (Finset.univ : Finset V).biUnion A, g l' :=
    (Finset.sum_biUnion hdisj).symm
  have hsub : (Finset.univ : Finset V).biUnion A ⊆ B.erase l := by
    intro l' h
    obtain ⟨u, -, hu⟩ := Finset.mem_biUnion.1 h
    obtain ⟨hL, hs⟩ := Finset.mem_filter.1 hu
    refine Finset.mem_erase.2 ⟨?_, Finset.mem_filter.2 ⟨hL, (List.suffix_cons u l).trans hs⟩⟩
    rintro rfl
    have := hs.length_le
    simp at this
  have hmem : l ∈ B := Finset.mem_filter.2 ⟨(Walks.mem_liveSet P.GS).2 hl, List.suffix_refl l⟩
  have hgl : g l = costNorm_pot_hv f l := by simp [hg]
  calc costNorm_pot_hv f l + (d : ℝ)⁻¹ * ∑ u : V, (if Walks.IsLive P.GS P.root (u :: l) then
          costNorm_pot_Pot P f (u :: l) else 0)
        ≤ g l + ∑ l' ∈ B.erase l, g l' := by
          rw [hgl]
          refine add_le_add le_rfl (hle1.trans ?_)
          rw [hbu]
          exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun l' _ _ => hg0 l'
    _ = costNorm_pot_Pot P f l := by rw [hPot, Finset.add_sum_erase B g hmem]

/-- `Σ_{l'' live from v} d^{-(|l''|-1)} f(head l'') = Σ_y G(v,y) f(y)` (fibres over the head;
`Walks.sum_path_eq_sum_live`, `Walks.greenFn_symm`). -/
theorem costNorm_pot_live_green (G : SimpleGraph V) [DecidableRel G.Adj] (f : V → ℝ) (v : V) :
    ∑ l'' ∈ Walks.liveSet G v, ((d : ℝ)⁻¹) ^ (l''.length - 1) * costNorm_pot_hv f l'' =
      ∑ y, Walks.greenFn G d v y * f y := by
  rw [← Finset.sum_fiberwise (Walks.liveSet G v) (fun l => l.head?), Fintype.sum_option]
  have hnone : ∑ l ∈ (Walks.liveSet G v).filter (fun l => l.head? = none),
      ((d : ℝ)⁻¹) ^ (l.length - 1) * costNorm_pot_hv f l = 0 := by
    apply Finset.sum_eq_zero
    intro l hl
    obtain ⟨hL, hh⟩ := Finset.mem_filter.1 hl
    have hlast := ((Walks.mem_liveSet G).1 hL).1
    rw [List.head?_eq_none_iff] at hh
    subst hh
    simp at hlast
  rw [hnone, zero_add]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Walks.greenFn_symm G d v y, Walks.greenFn,
    Walks.sum_path_eq_sum_live G (fun n => ((d : ℝ)⁻¹) ^ n) y v, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l hl => ?_
  have hh := (Finset.mem_filter.1 hl).2
  simp [costNorm_pot_hv, hh]

/-- **Potential versus the Green function.** For every list `v :: rest`,
`Pot(v :: rest) ≤ Σ_y G(v,y) f(y)` (every live extension `m ++ v :: rest` from the root gives the
live list `m ++ [v]` from `v`, injectively, with the same weight and head). -/
theorem costNorm_pot_le_green (P : DirectedProblem V d) {f : V → ℝ} (hf : ∀ y, 0 ≤ f y)
    (v : V) (rest : List V) :
    costNorm_pot_Pot P f (v :: rest) ≤ ∑ y, Walks.greenFn P.GS d v y * f y := by
  set g' : List V → ℝ := fun l'' => ((d : ℝ)⁻¹) ^ (l''.length - 1) * costNorm_pot_hv f l''
    with hg'
  set φ : List V → List V := fun l' => l'.take (l'.length - rest.length) with hφdef
  set B : Finset (List V) := (Walks.liveSet P.GS P.root).filter (fun l' => (v :: rest) <:+ l')
    with hB
  have hφ : ∀ l' ∈ B, ∃ m, l' = m ++ v :: rest ∧ φ l' = m ++ [v] := by
    intro l' hl'
    obtain ⟨m, rfl⟩ := (Finset.mem_filter.1 hl').2
    refine ⟨m, rfl, ?_⟩
    simp only [hφdef, List.length_append, List.length_cons]
    rw [show m.length + (rest.length + 1) - rest.length = m.length + 1 by omega,
      List.take_length_add_append]
    simp
  have hinj : Set.InjOn φ B := by
    intro l₁ h₁ l₂ h₂ he
    obtain ⟨m₁, rfl, e₁⟩ := hφ l₁ h₁
    obtain ⟨m₂, rfl, e₂⟩ := hφ l₂ h₂
    have h12 : m₁ ++ [v] = m₂ ++ [v] := by rw [← e₁, ← e₂]; exact he
    rw [List.append_left_inj] at h12
    rw [h12]
  have hval : ∀ l' ∈ B, ((d : ℝ)⁻¹) ^ (l'.length - (v :: rest).length) * costNorm_pot_hv f l' =
      g' (φ l') := by
    intro l' hl'
    obtain ⟨m, rfl, e⟩ := hφ l' hl'
    rw [e]
    simp only [hg', List.length_append, List.length_cons, List.length_nil]
    congr 1
    · congr 1; omega
    · cases m <;> simp [costNorm_pot_hv]
  have himg : B.image φ ⊆ Walks.liveSet P.GS v := by
    intro l'' h
    obtain ⟨l', hl', rfl⟩ := Finset.mem_image.1 h
    obtain ⟨m, rfl, e⟩ := hφ l' hl'
    rw [e, Walks.mem_liveSet]
    have hlive := (Walks.mem_liveSet P.GS).1 (Finset.mem_filter.1 hl').1
    have hpre : (m ++ [v]) <+: (m ++ v :: rest) := ⟨rest, by simp⟩
    exact ⟨by simp, List.Nodup.sublist hpre.sublist hlive.2.1, hlive.2.2.prefix hpre⟩
  have hg'0 : ∀ l'', 0 ≤ g' l'' := fun l'' =>
    mul_nonneg (pow_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) _) (costNorm_pot_hv_nonneg hf l'')
  calc costNorm_pot_Pot P f (v :: rest) = ∑ l' ∈ B, g' (φ l') := Finset.sum_congr rfl hval
    _ = ∑ l'' ∈ B.image φ, g' l'' := (Finset.sum_image hinj).symm
    _ ≤ ∑ l'' ∈ Walks.liveSet P.GS v, g' l'' :=
        Finset.sum_le_sum_of_subset_of_nonneg himg fun l'' _ _ => hg'0 l''
    _ = ∑ y, Walks.greenFn P.GS d v y * f y := costNorm_pot_live_green P.GS f v

/-- **The remaining sum is at most the potential of the bare path** (induction on the horizon). -/
theorem costNorm_pot_main (hd : 2 ≤ d) (P : DirectedProblem V d) {f : V → ℝ}
    (hf : ∀ y, 0 ≤ f y) : ∀ (k t : ℕ) (w : Word d t),
      remSum P.bareLiveP (curVal P f) k t w ≤ costNorm_pot_Pot P f (SCGreen.barePath P w)
  | 0, t, w => by
    simp only [remSum]
    exact costNorm_pot_Pot_nonneg P hf _
  | k + 1, t, w => by
    cases hb : P.bareRun w with
    | none =>
      rw [om_remSum_dead _ _ (k + 1) t w (by simp [DirectedProblem.bareLiveP, hb])]
      exact costNorm_pot_Pot_nonneg P hf _
    | some bs =>
      have hlive : P.bareLiveP t w := by simp [DirectedProblem.bareLiveP, hb]
      rw [remSum, if_pos hlive]
      obtain ⟨hL, -, hhead, -, -, -⟩ := SCGreen.bare_path_mass_spec P w bs hb
      have hcur : curVal P f t w = costNorm_pot_hv f (SCGreen.barePath P w) := by
        simp only [curVal, hb, costNorm_pot_hv, hhead]
      have hrow := SCGreen.bare_path_mass_row P hd (costNorm_pot_Pot P f) w
      rw [hb] at hrow
      simp only [Option.isSome_some, if_true] at hrow
      have hpt : ∀ ℓ : Letter d, remSum P.bareLiveP (curVal P f) k (t + 1) (ext w ℓ) ≤
          (if (P.bareRun (ext w ℓ)).isSome then
            costNorm_pot_Pot P f (SCGreen.barePath P (ext w ℓ)) else 0) := by
        intro ℓ
        by_cases h' : (P.bareRun (ext w ℓ)).isSome
        · rw [if_pos h']
          exact costNorm_pot_main hd P hf k (t + 1) (ext w ℓ)
        · rw [if_neg h', om_remSum_dead _ _ k (t + 1) (ext w ℓ) h']
      have hm : 0 < mass d t := by
        unfold mass
        exact pow_pos (inv_pos.2 (DeletionTree.am_card_pos hd)) t
      have hav : DeletionTree.avgL (fun ℓ : Letter d =>
          (if (P.bareRun (ext w ℓ)).isSome then
            costNorm_pot_Pot P f (SCGreen.barePath P (ext w ℓ)) else 0)) =
          (d : ℝ)⁻¹ * ∑ u : V, (if Walks.IsLive P.GS P.root (u :: SCGreen.barePath P w) then
            costNorm_pot_Pot P f (u :: SCGreen.barePath P w) else 0) := by
        apply mul_left_cancel₀ hm.ne'
        rw [← hrow]
        unfold DeletionTree.avgL
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun ℓ _ => ?_
        split_ifs
        · rw [mass, mass, pow_succ]; ring
        · ring
      have hstep := costNorm_pot_step P hf hL
      have h2 := (om_avgL_mono hpt).trans (le_of_eq hav)
      rw [hcur]
      linarith

end costNormPotHelpers

/-- **[COST-POT]** (clocks.md §1: "For deterministic vertex functions `f ≥ 0`, put
`‖f‖_G = sup_x (G f)(x)`. Then `‖f(v_j)‖_* ≤ C‖f‖_G`"; exterior.tex §`forecast`: "In particular
`‖f(v_j)‖_* ≤ ‖f‖_G`"). The remaining expected sum of `f(v_j)` from a bare-live prefix at `v_h` is at
most `Σ_y G(v_h, y) f(y)`: every future visit to `y` follows a simple path of `G[S]` from `v_h`, of
probability `d^{-length}`. Proof with the verbatim frozen type. -/
theorem costNorm_pot_proof {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ} (hd : 2 ≤ d)
    (P : DirectedProblem V d) (f : V → ℝ) (hf : ∀ y, 0 ≤ f y) {K : ℝ} (hK : PotLe P.GS d f K) :
    UnifRem P.bareLiveP (curVal P f) K := by
  intro k t w
  have hK0 : 0 ≤ K :=
    (Finset.sum_nonneg fun y _ => mul_nonneg (Walks.greenFn_nonneg P.GS d P.root y) (hf y)).trans
      (hK P.root)
  cases hb : P.bareRun w with
  | none =>
    rw [om_remSum_dead _ _ k t w (by simp [DirectedProblem.bareLiveP, hb])]
    exact hK0
  | some bs =>
    obtain ⟨-, -, hhead, -, -, -⟩ := SCGreen.bare_path_mass_spec P w bs hb
    obtain ⟨rest, hrest⟩ : ∃ rest, SCGreen.barePath P w = bs.cur :: rest := by
      cases hl' : SCGreen.barePath P w with
      | nil => rw [hl'] at hhead; simp at hhead
      | cons a rest =>
        rw [hl'] at hhead
        simp only [List.head?_cons, Option.some.injEq] at hhead
        exact ⟨rest, by rw [hhead]⟩
    refine (costNorm_pot_main hd P hf k t w).trans ?_
    rw [hrest]
    exact (costNorm_pot_le_green P hf bs.cur rest).trans (hK bs.cur)

/-- **[COST-POT]** under its plan name (§11.2; used by the assembly as `NP.costNorm_pot`);
signature verbatim from the frozen template. -/
theorem costNorm_pot {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ} (hd : 2 ≤ d)
    (P : DirectedProblem V d) (f : V → ℝ) (hf : ∀ y, 0 ≤ f y) {K : ℝ} (hK : PotLe P.GS d f K) :
    UnifRem P.bareLiveP (curVal P f) K :=
  costNorm_pot_proof hd P f hf hK

/-- Consumer form: the node discharges the `may_assume` proposition `CostPotStmt d`
(`SCClkRowsDefsStmt.lean`) used by `rootFailCur_unifRem`. -/
theorem costNorm_pot_asStmt {d : ℕ} (hd : 2 ≤ d) : CostPotStmt d := by
  intro V _ _ P f hf K hK
  exact costNorm_pot hd P f hf hK

end NP
end SCClkRows
end CritFPTAS
