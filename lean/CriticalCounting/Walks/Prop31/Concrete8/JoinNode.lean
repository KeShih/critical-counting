import CriticalCounting.Walks.Prop31.Concrete8.JoinC

/-!
# Concrete8/JoinNode: (eq:join) in the residual-set notation of §9 (L6 prefix trees)

Lane L15. Paper (§9.2, (eq:M), tex 760–766, and B3 §7):

> … `M_t² ≤ Σ` over the candidate sites of `‖W̃u‖²`; by (eq:join) with the common fixed restriction
> `D ∪ D_{<t}` … (uses of (eq:join) are with `U_p` of the form in Setting J — angles of a fixed
> directed site `y` whose predecessor is in the prior — multiplied by bounded same-sign lifted
> multipliers, which is allowed because `‖M U_p u‖ ≤ ‖M‖ ‖U_p u‖`).

§9 (lane L13, `Word/MBound.lean`, `hJoin`) writes the compared angles as
`hcAngle G λ ((S_p ∖ D₀) ∖ U(a)) y` and `hcAngle G λ (((S_p ∖ D₀) ∖ U(a)).erase v_p) y`, summed over L6's
`prefTree` with weights `Hist.mu`. Here:
* `prefTree_eq_tree`, `sum_prefTree_eq`: L6's prefix tree with `Hist.mu` is L9's `Join.tree` with `d^{-t}`;
* `UfC_eq_res`: the concrete `Uf` with prior `V ∖ (W ∖ D₀)` at the query start
  `⟨S_* ∖ {u}, y, ι⟩` (`u ∈ D₀`, `W ⊆ S_*`) is `‖(Ỹ¹ − Ỹ⁰)u‖²` for the residual `W ∖ D₀`;
* **`join_node`**: (eq:join) in this notation:
  `Σ_{p ∈ prefTree s₀} µ(p) ‖(Ỹ¹_p − Ỹ⁰_p) u‖² ≤ (P₈ · G_{S_*}(x, y) + E) ‖u‖²` (constants of `join_concrete`).
What remains for L13's `hJoin` is the bounded calibration multiplier `e^{h(X)}` (§9, analytic).

## Deviations
None.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset
open scoped Classical

namespace CriticalCounting.Walks.Prop31.Concrete8

open CriticalCounting CriticalCounting.Walks.HardCore CriticalCounting.Walks.Prop31.Scale
open CriticalCounting.Walks.Prop31.Glue CriticalCounting.Walks.Prop31.Lift Sec8
open CriticalCounting.HardCore.Walk CriticalCounting.HardCore.Geometry

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ}

section Tree

variable (P : PortNumbering G d)

/-- L6's prefix tree of a good start is L9's tree. -/
lemma prefTree_eq_tree {st : HState V d} (hst : P.Good st) : prefTree P st = Join.tree P st := by
  ext ⟨t, w⟩
  rw [Join.mem_tree]
  simp only [prefTree, mem_sigma, mem_range, mem_filter, mem_univ, true_and, Join.Live]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨?_, h⟩
    obtain ⟨s', hs'⟩ := Option.isSome_iff_exists.mp h
    have := P.runF_lt_card hst hs'
    omega

/-- Sums over L6's prefix tree with `Hist.mu` are sums over L9's tree with `d^{-t}`. -/
lemma sum_prefTree_eq {st : HState V d} (hst : P.Good st) (F : Pref d → ℝ) :
    ∑ p ∈ prefTree P st, Hist.mu P st p.1 p.2 * F p =
      ∑ p ∈ Join.tree P st, ((d : ℝ) ^ p.1)⁻¹ * F p := by
  rw [prefTree_eq_tree P hst]
  refine sum_congr rfl fun p hp => ?_
  have hl := Join.mem_tree.mp hp
  unfold Hist.mu Join.Live at *
  rw [if_pos hl, inv_pow]

/-- On live words L13's `pSet`/`pEnd` are L9's `stOf` components (`resSet`, `vx`). -/
lemma stOf_eq_of_live {st : HState V d} {p : Pref d} (h : Join.Live P st p.1 p.2) :
    ∃ s', P.runF st p.1 p.2 = some s' ∧ Join.stOf P st p.1 p.2 = s' := by
  obtain ⟨s', hs'⟩ := Option.isSome_iff_exists.mp h
  exact ⟨s', hs', by unfold Join.stOf; rw [hs']; rfl⟩

end Tree

section Res

variable (P : PortNumbering G d) {κ : Type} [Fintype κ] [DecidableEq κ] {Ω : κ → Type}
  [∀ j, DecidableEq (Ω j)] [∀ j, Fintype (Ω j)] (Dw : ∀ j, Ω j → Finset V)

/-- The residual-set form of the root angle at the query start `⟨S_* ∖ {u}, y, ι⟩`. -/
lemma rootAng_res {Sst W D₀ : Finset V} {u y : V} {ι : Fin (d + 1)} (hW : W ⊆ Sst) (hu : u ∈ D₀)
    (E : Finset V) (a : Lift.Asg Ω) :
    rootAng P Dw ⟨Sst.erase u, y, ι⟩ (E ∪ (univ \ (W \ D₀))) a =
      (hcAngle G (lamC d) ((W \ D₀) \ (E ∪ Lift.Asg.U Dw a)) y : ℂ) := by
  have hset : (Sst.erase u) \ (E ∪ (univ \ (W \ D₀)) ∪ Lift.Asg.U Dw a) =
      (W \ D₀) \ (E ∪ Lift.Asg.U Dw a) := by
    ext v
    simp only [mem_sdiff, mem_erase, mem_union, mem_univ, true_and]
    constructor
    · rintro ⟨⟨hvu, hvS⟩, h⟩
      refine ⟨by_contra fun h' => h (Or.inl (Or.inr h')), fun h' => h ?_⟩
      rcases h' with h' | h'
      · exact Or.inl (Or.inl h')
      · exact Or.inr h'
    · rintro ⟨⟨hvW, hvD⟩, h⟩
      refine ⟨⟨fun h' => hvD (h' ▸ hu), hW hvW⟩, fun h' => h ?_⟩
      rcases h' with (h' | h') | h'
      · exact Or.inl h'
      · exact absurd ⟨hvW, hvD⟩ h'
      · exact Or.inr h'
  unfold rootAng angL
  simp only [runL_nil]
  rw [hset]

/-- **The concrete `Uf` in residual-set form**: with prior `V ∖ (W ∖ D₀)` at the query start
`⟨S_* ∖ {u}, y, ι⟩`, `u ∈ D₀`, `W ⊆ S_*`, it is `‖(Ỹ¹ − Ỹ⁰)u‖²` for `Y⁰ = Y_y((W∖D₀)∖U)`,
`Y¹ = Y_y(((W∖D₀)∖U) ∖ {v})`. -/
theorem UfC_eq_res (ρ : ∀ j, Ω j → ℝ) (α : ℝ) (sl : ℕ) (σ : Sgn) (u0 : Lift.Asg Ω → ℂ)
    {Sst W D₀ : Finset V} {u y : V} {ι : Fin (d + 1)} (hW : W ⊆ Sst) (hu : u ∈ D₀) (v : V) :
    UfC P Dw ⟨Sst.erase u, y, ι⟩ ρ α sl σ u0 (univ \ (W \ D₀)) v =
      nrm2 ρ sl (fun a =>
        lift ρ α sl σ (fun a' => (hcAngle G (lamC d) (((W \ D₀) \ Lift.Asg.U Dw a').erase v) y : ℂ))
          u0 a -
        lift ρ α sl σ (fun a' => (hcAngle G (lamC d) ((W \ D₀) \ Lift.Asg.U Dw a') y : ℂ)) u0 a) := by
  unfold UfC
  have h1 : rootAng P Dw ⟨Sst.erase u, y, ι⟩ (insert v (univ \ (W \ D₀))) =
      fun a' => (hcAngle G (lamC d) (((W \ D₀) \ Lift.Asg.U Dw a').erase v) y : ℂ) := by
    funext a'
    rw [show insert v (univ \ (W \ D₀)) = {v} ∪ (univ \ (W \ D₀)) from rfl,
      rootAng_res P Dw (y := y) (ι := ι) hW hu {v} a']
    have e : (W \ D₀) \ ({v} ∪ Lift.Asg.U Dw a') = ((W \ D₀) \ Lift.Asg.U Dw a').erase v := by
      ext x; simp only [mem_sdiff, mem_union, mem_singleton, mem_erase]; tauto
    rw [e]
  have h0 : rootAng P Dw ⟨Sst.erase u, y, ι⟩ (univ \ (W \ D₀)) =
      fun a' => (hcAngle G (lamC d) ((W \ D₀) \ Lift.Asg.U Dw a') y : ℂ) := by
    funext a'
    have := rootAng_res P Dw (E := ∅) (y := y) (ι := ι) hW hu a'
    rw [empty_union] at this
    rw [this, empty_union]
  rw [h1, h0]

end Res

section Main

variable (P : PortNumbering G d) {Sst : Finset V} {m : ℕ} {ℓ : Fin m → ℕ}
  {σw : Fin m → Dart V d} {qw : Fin m → V} {ρ : Anova.PW (fun j => Word d (ℓ j))}

/-- **(eq:join) in residual-set notation** (L6's prefix tree, `Hist.mu`, residual
`S_p ∖ D₀`, deleted site `v_p`, query site `y` with predecessor `u ∈ D₀`): the hypotheses and the
constants are those of `join_concrete` for the query start `⟨S_* ∖ {u}, y, ι⟩`. -/
theorem join_node (hd : 2 ≤ d) (hinj : PortInj P) {α Sp Vb β : ℝ} (hα : 0 < α) (hα1 : α ≤ 1)
    (sl : ℕ) (hT : (sysOf P Sst ℓ σw qw ρ).Trial α Sp sl Vb β) (hSp : 0 ≤ Sp)
    {s₀ : HState V d} {q₀ : V} (hs₀ : DirStart P Sst s₀ q₀)
    {u y : V} {ι : Fin (d + 1)} (hdir : DirStart P Sst ⟨Sst.erase u, y, ι⟩ u) {D₀ : Finset V}
    (huD : u ∈ D₀) (hq : ∀ j, qw j ∈ D₀ ∪ (univ \ s₀.S))
    (hDc : AccLe G d Sst (indS (D₀ ∪ (univ \ s₀.S))) (Vb + 93 * Sp))
    (sbar : V → ℝ) (hs0 : ∀ z, 0 ≤ sbar z)
    (hcov : ∀ z ∈ Sst, ∑ j, ∑ ω, rhoS ρ j ω *
      (if z ∈ (sysOf P Sst ℓ σw qw ρ).Dw j ω then 1 else 0) ≤ sbar z)
    (hsmall : ∀ z ∈ Sst, α * √(sbar z) ≤ 1) {B : ℝ}
    (hB : ∀ x ∈ Sst, ∑ z, green (Geom.onSet G Sst) d x z * sbar z ≤ B) {γJ : ℝ}
    (hγJ : 4 * α ^ 2 * B ≤ γJ ^ 2)
    {L c₀ : ℝ} (hthr : Geom.pathConst d * (c₀ + 2) * L ^ 5 + Geom.cmax d ≤ Sp)
    (hloc : AccLe G d Sst (Geom.nbW G [y]) Sp)
    (hL : 2 + Real.log ((Fintype.card V : ℝ) + 2) ≤ L) (hc₀ : 0 ≤ c₀)
    {ε0 a δ γ γ1 γ2 σ1 : ℝ} (hε0 : 0 < ε0) (hε1 : ε0 ≤ 1)
    (hsm : Small81 d hd (Fintype.card V) (Fintype.card V) β γJ a ε0
      (((Fintype.card V : ℝ) + 1) * Real.exp (-(c₀ * L ^ 4))) δ γ γ1 γ2 σ1)
    (hεδ : ((Fintype.card V : ℝ) + 1) * Real.exp (-(c₀ * L ^ 4)) ≤ δ)
    (σ : Sgn) (u0 : Lift.Asg (Supp ρ) → ℂ) :
    ∑ p ∈ prefTree P s₀, Hist.mu P s₀ p.1 p.2 *
        nrm2 (rhoS ρ) sl (fun a =>
          lift (rhoS ρ) α sl σ (fun a' => (hcAngle G (lamC d)
            (((Join.resSet P s₀ D₀ p) \ Lift.Asg.U (sysOf P Sst ℓ σw qw ρ).Dw a').erase
              (Join.vx P s₀ p)) y : ℂ)) u0 a -
          lift (rhoS ρ) α sl σ (fun a' => (hcAngle G (lamC d)
            ((Join.resSet P s₀ D₀ p) \ Lift.Asg.U (sysOf P Sst ℓ σw qw ρ).Dw a') y : ℂ)) u0 a) ≤
      (P8C d hd β a δ σ1 (Geom.b0 L) (1 + Geom.partCoeff d * Geom.Ppart d c₀ L * L ^ 4 *
          (ε0⁻¹) ^ 3) * gr G d Sst s₀.x y +
        (16 * (8 * ((m : ℝ) + 1)) ^ sl * (Fintype.card V * Real.exp (-(c₀ * L ^ 4))) +
          Fintype.card V * (CprCh d (Holo.Cch d hd) * (2 + 2 * β) ^ 2) *
            (((d : ℝ) + 1) / d * (Fintype.card V * (2 * Real.exp (-(c₀ * L ^ 4)))) + δ))) *
        nrm2 (rhoS ρ) sl u0 := by
  have hS₀ : s₀.S ⊆ Sst := by rw [hs₀.2.2]; exact erase_subset _ _
  have h := join_concrete P hd hinj hα hα1 sl hT hSp hs₀ hdir (mem_union_left _ huD) hq hDc sbar
    hs0 hcov hsmall hB hγJ hthr hloc hL hc₀ hε0 hε1 hsm hεδ σ u0
  rw [sum_prefTree_eq P hs₀.1]
  refine le_trans (le_of_eq (sum_congr rfl fun p hp => ?_)) h
  congr 1
  have hl := Join.mem_tree.mp hp
  have hsub : (Join.stOf P s₀ p.1 p.2).S ⊆ Sst := (Join.stOf_sub hl).trans hS₀
  unfold Join.resSet
  rw [UfC_eq_res P _ (rhoS ρ) α sl σ u0 hsub huD]

end Main

end CriticalCounting.Walks.Prop31.Concrete8
