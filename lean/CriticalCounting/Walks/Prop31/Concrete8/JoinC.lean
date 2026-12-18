import CriticalCounting.Walks.Prop31.Concrete8.JoinOn
import CriticalCounting.Walks.Prop31.Concrete8.Masses

/-!
# Concrete8/JoinC: (eq:join) on the concrete objects (B3 S8.29)

Lane L15. Paper (§8, "Joining two paths", tex 683–692):

> Fix a directed site `y` and a common fixed prior. For a prefix `p` with last vertex `v` let `U_p`
> be the lifted change of the angle at `y` on deleting `v` after the emissions of `p`, and
> `h_p = G_{V∖(D∪E_p)}(v, y)`. Then `Σ_p d^{-|p|} ‖U_p u‖² ⪯ (G(x,y) + nδ)‖u‖²`. (eq:join)

## Statement
**`join_concrete`**: for an outer directed start `s₀` (predecessor `q₀`), a query directed start `st`
at `y` (predecessor `u₀`), a fixed prior `D₀` with `D_c = D₀ ∪ (V ∖ S(s₀))` admissible
(`u₀, q_j ∈ D_c`, `b(D_c) ≤ V + 93S`), under `Trial`, the mask data, the path threshold `≤ S`,
`b(N[y]) ≤ S`, `Small81` and `ε_w ≤ δ`:
`Σ_{p ∈ T(s₀)} d^{-|p|} Uf(V∖(S_p∖D₀), v_p) ≤ (P₈ · G_{S_*}(x, y) + E) ‖u‖²`, with
`P₈ = P8C … K₀`, `G_{S_*} = gr G d S_*` (current graph), and the explicit error
`E = 16(8(m+1))^s · |V|e^{-c₀L⁴} + |V| · C'_ch(2+2β)² · ((d+1)/d · 2|V|e^{-c₀L⁴} + δ)`
(bad prefixes · crude bound, bad joined words and `δ`). `Uf = UfC` (lifted change of the root angle
of `st`, sign `σ`); the tree, `v_p`, `S_p` are L9's (`Join.tree`, `Join.vx`, `Join.resSet`).

## Deviations
Green function of the current graph `G[S_*]` instead of `G` (stronger, see `JoinOn`); the error is
kept explicit and homogeneous in `‖u‖²` (L9's paper form `(|V|+1)(1+C_I)δ` mixes `‖u‖²` into `δ`).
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

lemma sum_rhoS_le_one {ι : Type} [Fintype ι] {X : ι → Type} [∀ j, Fintype (X j)]
    [∀ j, DecidableEq (X j)] (ρ : Anova.PW X) (j : ι) : ∑ ω, rhoS ρ j ω ≤ 1 := by
  rw [← ρ.sum_one j]
  unfold rhoS
  calc ∑ ω : Supp ρ j, ρ.p j ω.1
      = ∑ v ∈ (univ : Finset (Supp ρ j)).map ⟨Subtype.val, Subtype.val_injective⟩, ρ.p j v := by
        rw [sum_map]; rfl
    _ ≤ ∑ v, ρ.p j v :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) fun v _ _ => ρ.nonneg j v

variable (P : PortNumbering G d) {Sst : Finset V} {m : ℕ} {ℓ : Fin m → ℕ}
  {σw : Fin m → Dart V d} {qw : Fin m → V} {ρ : Anova.PW (fun j => Word d (ℓ j))}

/-- **(eq:join) on the concrete objects** (explicit, homogeneous error). -/
theorem join_concrete (hd : 2 ≤ d) (hinj : PortInj P) {α Sp Vb β : ℝ} (hα : 0 < α) (hα1 : α ≤ 1)
    (sl : ℕ) (hT : (sysOf P Sst ℓ σw qw ρ).Trial α Sp sl Vb β) (hSp : 0 ≤ Sp)
    {s₀ : HState V d} {q₀ : V} (hs₀ : DirStart P Sst s₀ q₀)
    {st : HState V d} {u₀ : V} (hdir : DirStart P Sst st u₀) {D₀ : Finset V}
    (hu₀ : u₀ ∈ D₀ ∪ (univ \ s₀.S)) (hq : ∀ j, qw j ∈ D₀ ∪ (univ \ s₀.S))
    (hDc : AccLe G d Sst (indS (D₀ ∪ (univ \ s₀.S))) (Vb + 93 * Sp))
    (sbar : V → ℝ) (hs0 : ∀ z, 0 ≤ sbar z)
    (hcov : ∀ z ∈ Sst, ∑ j, ∑ ω, rhoS ρ j ω *
      (if z ∈ (sysOf P Sst ℓ σw qw ρ).Dw j ω then 1 else 0) ≤ sbar z)
    (hsmall : ∀ z ∈ Sst, α * √(sbar z) ≤ 1) {B : ℝ}
    (hB : ∀ x ∈ Sst, ∑ z, green (Geom.onSet G Sst) d x z * sbar z ≤ B) {γJ : ℝ}
    (hγJ : 4 * α ^ 2 * B ≤ γJ ^ 2)
    {L c₀ : ℝ} (hthr : Geom.pathConst d * (c₀ + 2) * L ^ 5 + Geom.cmax d ≤ Sp)
    (hloc : AccLe G d Sst (Geom.nbW G [st.x]) Sp)
    (hL : 2 + Real.log ((Fintype.card V : ℝ) + 2) ≤ L) (hc₀ : 0 ≤ c₀)
    {ε0 a δ γ γ1 γ2 σ1 : ℝ} (hε0 : 0 < ε0) (hε1 : ε0 ≤ 1)
    (hsm : Small81 d hd (Fintype.card V) (Fintype.card V) β γJ a ε0
      (((Fintype.card V : ℝ) + 1) * Real.exp (-(c₀ * L ^ 4))) δ γ γ1 γ2 σ1)
    (hεδ : ((Fintype.card V : ℝ) + 1) * Real.exp (-(c₀ * L ^ 4)) ≤ δ)
    (σ : Sgn) (u : Lift.Asg (Supp ρ) → ℂ) :
    ∑ p ∈ Join.tree P s₀, ((d : ℝ) ^ p.1)⁻¹ *
        UfC P (sysOf P Sst ℓ σw qw ρ).Dw st (rhoS ρ) α sl σ u
          (univ \ Join.resSet P s₀ D₀ p) (Join.vx P s₀ p) ≤
      (P8C d hd β a δ σ1 (Geom.b0 L) (1 + Geom.partCoeff d * Geom.Ppart d c₀ L * L ^ 4 *
          (ε0⁻¹) ^ 3) * gr G d Sst s₀.x st.x +
        (16 * (8 * ((m : ℝ) + 1)) ^ sl * (Fintype.card V * Real.exp (-(c₀ * L ^ 4))) +
          Fintype.card V * (CprCh d (Holo.Cch d hd) * (2 + 2 * β) ^ 2) *
            (((d : ℝ) + 1) / d * (Fintype.card V * (2 * Real.exp (-(c₀ * L ^ 4)))) + δ))) *
        nrm2 (rhoS ρ) sl u := by
  set K₀ : ℝ := 1 + Geom.partCoeff d * Geom.Ppart d c₀ L * L ^ 4 * (ε0⁻¹) ^ 3
  set nu := nrm2 (rhoS ρ) sl u with hnu
  have hnu0 : 0 ≤ nu := nrm2_nonneg (rhoS_pos ρ) sl u
  have hCp : 0 ≤ CprCh d (Holo.Cch d hd) := by
    unfold CprCh
    have := cCh_pos hd; have := (one_le_CCh hd).trans (le_max_left (CCh d) (Holo.Cch d hd))
    positivity
  have hK₀ : 0 ≤ K₀ := by
    have h1 : 0 ≤ Geom.Ppart d c₀ L := by
      unfold Geom.Ppart Geom.P1 Geom.P2 Geom.distConst
      have := Geom.pathConst_pos d
      have : 0 ≤ CriticalCounting.HardCore.Walk.PreSlot.lagLoss d := by
        unfold CriticalCounting.HardCore.Walk.PreSlot.lagLoss; positivity
      have : 0 ≤ L := by
        have := Real.log_nonneg (by
          have : (0 : ℝ) ≤ Fintype.card V := Nat.cast_nonneg _; linarith :
          (1 : ℝ) ≤ (Fintype.card V : ℝ) + 2)
        linarith
      positivity
    have : 0 ≤ Geom.partCoeff d := by
      unfold Geom.partCoeff
      have := Geom.bubbleConst_pos d; have := Geom.ptConst_pos d
      positivity
    have : 0 ≤ L ^ 4 := by positivity
    have : 0 ≤ (ε0⁻¹) ^ 3 := by positivity
    positivity
  have hM0 : 0 ≤ P8C d hd β a δ σ1 (Geom.b0 L) K₀ := by
    have h := P8C_mono hd hsm.a0 hsm.δ0 hsm.σ0 hsm.σ1h (β := β) (Geom.b0 L) hK₀
    have e : P8C d hd β a δ σ1 (Geom.b0 L) 0 = 1 := by unfold P8C; ring
    linarith
  have hH := lemma81_concrete P hd hinj hα sl hT hSp hdir hu₀ hq hDc sbar hs0 hcov hsmall hB hγJ
    hthr hloc hL hc₀ (b := Geom.b0 L) (K₀ := K₀) hsm σ u
  have hx : s₀.x ∈ Sst := by
    have := hs₀.1.1; rw [hs₀.2.2] at this; exact mem_of_mem_erase this
  have hS₀ : s₀.S ⊆ Sst := by rw [hs₀.2.2]; exact erase_subset _ _
  have hq₀ : q₀ ∉ s₀.S := by rw [hs₀.2.2]; exact Finset.notMem_erase q₀ Sst
  have hbadP := badP_le hd P hinj (S₀ := s₀.S) (x := s₀.x) (ι := s₀.inc) hs₀.2.1 hq₀ hS₀ hx
    (Sp := Sp) hthr hL hc₀
  have hbadW := badW_le hd (degree_le_of_portNumbering P) (Sst := Sst) s₀.x st.x (Sp := Sp)
    hε0 hε1 (by have := Geom.cmax_nonneg d; linarith) hL hc₀
  have hs₀eq : s₀ = ⟨s₀.S, s₀.x, s₀.inc⟩ := rfl
  rw [← hs₀eq] at hbadP
  have hW : insert s₀.x s₀.S ⊆ Sst := insert_subset hx hS₀
  have h := join_bound_on hinj hH hsm.δ0 hεδ (by positivity) (mul_nonneg hM0 hnu0)
    (fun D z => UfC_nonneg P _ st (rhoS ρ) (rhoS_pos ρ) α sl σ u D z)
    (fun D z => by
      have := UfC_le_crude P (sysOf P Sst ℓ σw qw ρ).Dw st hd (rhoS ρ) (rhoS_pos ρ)
        (fun j => sum_rhoS_le_one ρ j) hα hα1 sl σ u D z
      simpa using this) hbadP hbadW hW
  rw [Join.resG_eq_green_onSet hx] at h
  refine h.trans (le_of_eq ?_)
  simp only [gr]
  ring

end CriticalCounting.Walks.Prop31.Concrete8
