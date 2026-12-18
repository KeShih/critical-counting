import CriticalCounting.Walks.Prop31.Final.Defs
import CriticalCounting.Walks.Prop31.WordA.Close
import CriticalCounting.Walks.Prop31.Join.ConvLift
import CriticalCounting.Walks.Prop31.Sec8.Scalar

/-!
# Walks Prop 3.1, lane L18 (helper M): the bounded conversion back to angles (`AnaT.conv`)

Paper (*Critical Ising and hard-core counting by compressing walks*, §9.2, tex 816–823, and §8 end):

> Consequently (eq:tel)–(eq:predict) and the bounded conversion back to angles reduce (eq:one) to
> bounding [...] (eq:remaining).
>
> The divided difference of `ℓ` converts angular changes to log changes. Live angles are uniformly
> separated from zero by (eq:map). On each product of the separated live and zero ranges with a
> live argument, this divided difference is bounded away from zero. Use its reciprocal there and
> zero at the zero pair. Disjoint contours and (eq:trial) bound the lifted conversion factors.
> Same-sign commutation places them outside the tested difference.

Blueprint B3 S8.33(c) (lane L9 `Join.conv_lift_bounds`, `Join.convert_le_clm`), B4.0.1 (lane L16
`WordA.node_close'`), I8.

## What is proved
* `LamF` (lane L13) **is** `ℓ(Y^{D∪D_χ}_p) − ℓ(Y^D_p)` with the §6 angles `Y^E_p(a) = angAt p (E ∪ U(a))`
  of `sysOf` (by definition; used verbatim below).
* `angAt_InK`: every §6 angle of a good start is `0` or `≥ Y_min(d)` (the reached state is good, so
  a live last vertex has angle `F(children) ≥ Y_min` by `gibbs` and `angF_ge_Ymin`).
* `pred_out`: the last vertex of a live prefix has a neighbour outside `S_p` (its predecessor).
* `close_pref`: B4.0.1 for the angle `a ↦ Y^{D'}_p(a)` at the node `v_p` (residual `S_p ∖ D'`),
  for every `D' ∋ q_j` with `b(S_* ∖ (S_p ∖ D')) ≤ V_b + 100S` (L16's `node_close'`).
* `ConvOK`, `convG`, `convR`, `convOK_spec`: L9's lifted bound `‖r̃‖ ≤ C_r` at `y₀ = Y_min(d)`,
  `A = Y_min(d) + 2`, with tolerance `γ₀ = convG d > 0` and `C_r = convR d ≥ 0` (fixed: they depend
  on `d` only; chosen by `Classical.epsilon` from L9's existential).
* `conv_core`: `‖(Ỹ^{D∪E}_p − Ỹ^D_p)u‖² ≤ C_r² ‖(ℓ(Ỹ^{D∪E}_p) − ℓ(Ỹ^D_p))~u‖²` for a retained prefix
  (`b(S_*∖S_p) ≤ S`), `b(D) ≤ V_b`, `b(E) ≤ S`, `β ≤ γ₀`.
* **`conv_ctx`**: the field `conv` of `Wire9.AnaT` for `ctxOf σ ρ c0 p j` with `C_cv = convR d ²`.

## Deviations (from the brief of this helper; no change of the paper's claims)
The brief suggested `C_cv = (2 + 2C_mβ)²` from L16's `‖m̃‖` bound. That is the converse direction
(`‖(ℓ(Ỹ¹) − ℓ(Ỹ⁰))u‖ ≤ ‖m̃‖ ‖(Ỹ¹ − Ỹ⁰)u‖`, `ℓ(Y¹) − ℓ(Y⁰) = m(Y¹ − Y⁰)`); `conv` needs
`‖(Ỹ¹ − Ỹ⁰)u‖ ≲ ‖(ℓ(Ỹ¹) − ℓ(Ỹ⁰))u‖`, i.e. the reciprocal `r = 1/m` (unbounded near the zero pair,
since `m(Y,Y) = −2 tanh Y → 0`). It is the paper's (S8.33(c)) conversion with `‖r̃‖ ≤ C_r`, which
needs the separation `Y ∈ {0} ∪ [Y_min, 2]` proved here. Hence `C_cv = C_r²` and `β ≤ γ₀ = convG d`.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset

namespace CriticalCounting.Walks.Prop31.Final

open CriticalCounting CriticalCounting.Walks.HardCore CriticalCounting.Walks.Prop31.Lift
  CriticalCounting.Walks.Prop31.Scale CriticalCounting.Walks.Prop31.Word
  CriticalCounting.Walks.Prop31.FC

/-! ### L9's lifted conversion constant at `y₀ = Y_min(d)` -/

/-- L9's lifted bound `‖r̃‖ ≤ C_r` (S8.33(c)) with tolerance `γ₀`, at `y₀ = Y_min(d)`,
`A = Y_min(d) + 2`. -/
def ConvOK (d : ℕ) (γ₀ Cr : ℝ) : Prop :=
  0 < γ₀ ∧ 0 ≤ Cr ∧ ∀ {ι' : Type} [Fintype ι'] [DecidableEq ι']
    (Ψ : EuclideanSpace ℂ ι' ≃L[ℂ] EuclideanSpace ℂ ι') (Y₁ Y₂ : ι' → ℝ) (γ : ℝ), γ ≤ γ₀ →
    (∀ a, Join.InK (Sec8.Ymin d) (Y₁ a) ∧ Y₁ a ≤ Sec8.Ymin d + 2) →
    (∀ a, Join.InK (Sec8.Ymin d) (Y₂ a) ∧ Y₂ a ≤ Sec8.Ymin d + 2) →
    ‖liftCLM Ψ (fun a => (Y₁ a : ℂ)) - diagCLM (fun a => (Y₁ a : ℂ))‖ ≤ γ →
    ‖liftCLM Ψ (fun a => (Y₂ a : ℂ)) - diagCLM (fun a => (Y₂ a : ℂ))‖ ≤ γ →
    ‖liftCLM Ψ (fun a => ((Join.rConv (Y₁ a) (Y₂ a) : ℝ) : ℂ))‖ ≤ Cr

lemma exists_convOK {d : ℕ} (hd : 2 ≤ d) : ∃ x : ℝ × ℝ, ConvOK d x.1 x.2 := by
  have hy := Sec8.Ymin_pos hd
  obtain ⟨γ₀, hγ₀, Cr, Cm, h⟩ :=
    Join.conv_lift_bounds.{0} hy (A := Sec8.Ymin d + 2) (by linarith)
  refine ⟨(γ₀, max Cr 0), hγ₀, le_max_right _ _, ?_⟩
  intro ι' _ _ Ψ Y₁ Y₂ γ hγ h1 h2 c1 c2
  exact (h Ψ Y₁ Y₂ γ hγ h1 h2 c1 c2).1.trans (le_max_left _ _)

/-- The tolerance `γ₀(d)` of the lifted conversion bound. -/
def convG (d : ℕ) : ℝ := (Classical.epsilon fun x : ℝ × ℝ => ConvOK d x.1 x.2).1

/-- The lifted conversion constant `C_r(d)`. -/
def convR (d : ℕ) : ℝ := (Classical.epsilon fun x : ℝ × ℝ => ConvOK d x.1 x.2).2

lemma convOK_spec {d : ℕ} (hd : 2 ≤ d) : ConvOK d (convG d) (convR d) :=
  Classical.epsilon_spec (p := fun x : ℝ × ℝ => ConvOK d x.1 x.2) (exists_convOK hd)

lemma convG_pos {d : ℕ} (hd : 2 ≤ d) : 0 < convG d := (convOK_spec hd).1

lemma convR_nonneg {d : ℕ} (hd : 2 ≤ d) : 0 ≤ convR d := (convOK_spec hd).2.1

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ} (P : PortNumbering G d) (Sst : Finset V)

/-! ### Angles of good starts are separated from zero -/

lemma stAngle_mem (hd : 2 ≤ d) (o : Option (HState V d)) :
    PortNumbering.stAngle G (lamC d) o ∈ Set.Icc (0 : ℝ) 2 := by
  rcases o with _ | s
  · simp only [PortNumbering.stAngle]; exact ⟨le_rfl, by norm_num⟩
  · have h := hcAngle_mem (G := G) hd s.S s.x
    exact ⟨h.1, h.2.trans (A0_lt_two hd).le⟩

/-- Every §6 angle of a good start is `0` or at least `Y_min(d)`. -/
lemma angAt_InK (hd : 2 ≤ d) {st : HState V d} (hst : P.Good st) (p : Pref d) (E : Finset V) :
    Join.InK (Sec8.Ymin d) (angAt P st p E) := by
  unfold angAt
  rcases h : P.runF st p.1 p.2 with _ | s'
  · exact Or.inl rfl
  · simp only
    by_cases hx : s'.x ∈ s'.S \ E
    · right
      have hg : P.Good ⟨s'.S \ E, s'.x, s'.inc⟩ :=
        ⟨hx, fun u hu hmem => (P.runF_good hst _ _ h).2 u hu (mem_sdiff.1 hmem).1⟩
      have e := P.gibbs (lamC_pos hd).le hg
      simp only at e
      rw [e]
      exact Sec8.angF_ge_Ymin hd fun i => stAngle_mem hd _
    · left
      exact hcAngle_of_not_mem hx

lemma angAt_le (hd : 2 ≤ d) (st : HState V d) (p : Pref d) (E : Finset V) :
    angAt P st p E ≤ Sec8.Ymin d + 2 := by
  rw [angAt_eq]
  have h := hcAngle_mem (G := G) hd (pSet P st p \ E) (pEnd P st p)
  have := Sec8.Ymin_pos hd
  linarith [h.2, A0_lt_two hd]

/-! ### The predecessor of the last vertex -/

lemma pEnd_eq_stOfC {st : HState V d} {p : Pref d} (h : Join.Live P st p.1 p.2) :
    pEnd P st p = (Join.stOf P st p.1 p.2).x := by
  unfold pEnd
  rw [Join.runF_eq_some_stOf h]
  rfl

lemma pSet_eq_stOfC {st : HState V d} {p : Pref d} (h : Join.Live P st p.1 p.2) :
    pSet P st p = (Join.stOf P st p.1 p.2).S := by
  unfold pSet
  rw [Join.runF_eq_some_stOf h]
  rfl

/-- The last vertex of a live prefix of a directed start has a neighbour outside `S_p`. -/
lemma pred_out {st : HState V d} {u : V} (hst : DirStart P Sst st u) (p : Pref d)
    (hmem : pEnd P st p ∈ pSet P st p) :
    ∃ ι u', P.nbr (pEnd P st p) ι = some u' ∧ u' ∉ pSet P st p := by
  have hl : Join.Live P st p.1 p.2 := by
    unfold Join.Live
    by_contra hn
    simp only [Bool.not_eq_true, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at hn
    simp [pSet, hn] at hmem
  rw [pEnd_eq_stOfC P hl, pSet_eq_stOfC P hl]
  obtain ⟨t, w⟩ := p
  cases t with
  | zero =>
    refine ⟨st.inc, u, ?_, ?_⟩
    · rw [Join.stOf_zero]; exact hst.2.1
    · rw [Join.stOf_zero, hst.2.2]; exact notMem_erase u Sst
  | succ t =>
    have hadj := (Join.stOf_succ_adj hl).symm
    obtain ⟨ι, hι⟩ := (P.adj_iff _ _).1 hadj
    refine ⟨ι, _, hι, fun h => ?_⟩
    exact notMem_erase _ _ (Join.stOf_succ_sub hl h)

/-! ### B4.0.1 at the last vertex of the outer prefix -/

section Close

variable {m : ℕ} {ℓ : Fin m → ℕ} (σ : Fin m → Dart V d) (q : Fin m → V)
  (ρ : Anova.PW (fun j => Word d (ℓ j)))

lemma sdiff_union_eqC (A B C : Finset V) : A \ (B ∪ C) = (A \ B) \ C := by
  ext x; simp only [mem_sdiff, mem_union, not_or]; tauto

/-- **B4.0.1 for the §6 angle of the outer prefix** (residual `S_p ∖ D'`, site `v_p`). -/
theorem close_pref {α S Vb β : ℝ} {s : ℕ} (hT : (sysOf P Sst ℓ σ q ρ).Trial α S s Vb β)
    (hα : 0 < α) (hβ : 0 ≤ β) (sg : Sgn) {st : HState V d} {u : V} (hst : DirStart P Sst st u)
    (p : Pref d) {D' : Finset V} (hqD : ∀ j, q j ∈ D')
    (hcost : AccLe G d Sst (indS (Sst \ (pSet P st p \ D'))) (Vb + 100 * S)) :
    ‖liftCLM (simE (rhoS_pos ρ) s hα sg)
        (fun a : AsgS (Supp ρ) s => ((angAt P st p (D' ∪ Asg.U (sysOf P Sst ℓ σ q ρ).Dw a.1) : ℝ) : ℂ)) -
      diagCLM (fun a : AsgS (Supp ρ) s =>
        ((angAt P st p (D' ∪ Asg.U (sysOf P Sst ℓ σ q ρ).Dw a.1) : ℝ) : ℂ))‖ ≤ β := by
  have hRS : pSet P st p \ D' ⊆ Sst := fun z hz => by
    have h1 := pSet_subset P st p (mem_sdiff.1 hz).1
    rw [hst.2.2] at h1
    exact (mem_erase.1 h1).2
  have hq : ∀ j, q j ∉ pSet P st p \ D' := fun j h => (mem_sdiff.1 h).2 (hqD j)
  have hpred : ∀ z, some (pEnd P st p) = some z → z ∈ pSet P st p \ D' →
      ∃ ι u', P.nbr z ι = some u' ∧ u' ∉ pSet P st p \ D' := by
    intro z hz hzR
    cases hz
    obtain ⟨ι, u', h1, h2⟩ := pred_out P Sst hst p (mem_sdiff.1 hzR).1
    exact ⟨ι, u', h1, fun h => h2 (mem_sdiff.1 h).1⟩
  have h := WordA.node_close' P Sst σ q ρ hT hα hβ sg hRS hq hpred hcost
  have e : (fun a : AsgS (Supp ρ) s =>
      ((angAt P st p (D' ∪ Asg.U (sysOf P Sst ℓ σ q ρ).Dw a.1) : ℝ) : ℂ)) =
      fun a : AsgS (Supp ρ) s => (angO G d ((pSet P st p \ D') \
        Asg.U (sysOf P Sst ℓ σ q ρ).Dw a.1) (some (pEnd P st p)) : ℂ) := by
    funext a
    rw [angAt_eq, sdiff_union_eqC]
    rfl
  rw [e]
  exact h

end Close

/-! ### The conversion -/

section Core

variable {m : ℕ} {ℓ : Fin m → ℕ} (σ : Fin m → Dart V d) (q : Fin m → V)
  (ρ : Anova.PW (fun j => Word d (ℓ j)))

/-- The prior of the node `v_p` with residual `S_p ∖ D'` costs at most `b(S_*∖S_p) + b(D')`. -/
lemma cost_node {st : HState V d} {p : Pref d} {D' : Finset V} {S c : ℝ}
    (hRet : RetS P Sst st S p) (hD' : AccLe G d Sst (indS D') c) :
    AccLe G d Sst (indS (Sst \ (pSet P st p \ D'))) (S + c) := by
  have h1 : AccLe G d Sst (indS (Sst \ pSet P st p)) S := hRet
  refine (h1.add hD').mono (fun z => (indS_mono (fun x hx => ?_) z).trans
    (indS_union_le _ _ z)) le_rfl
  simp only [mem_sdiff, mem_union] at hx ⊢
  tauto

/-- **The bounded conversion back to angles** (S8.33(c) with B4.0.1 at `v_p`):
`‖(Ỹ^{D∪E}_p − Ỹ^D_p)u‖² ≤ C_r² ‖(ℓ(Y^{D∪E}_p) − ℓ(Y^D_p))~ u‖²`. -/
theorem conv_core (hd : 2 ≤ d) {α S Vb β : ℝ} {s : ℕ}
    (hT : (sysOf P Sst ℓ σ q ρ).Trial α S s Vb β) (hα : 0 < α) (hβ0 : 0 ≤ β)
    (hβ : β ≤ convG d) (hS : 0 ≤ S) (sg : Sgn) {st : HState V d} {u : V}
    (hst : DirStart P Sst st u) {D E : Finset V} (hqD : ∀ j, q j ∈ D)
    (hDc : AccLe G d Sst (indS D) Vb) (hE : AccLe G d Sst (indS E) S) (p : Pref d)
    (hRet : RetS P Sst st S p) (u0 : Asg (Supp ρ) → ℂ) :
    nrm2 (rhoS ρ) s (fun a => lift (rhoS ρ) α s sg ((sysOf P Sst ℓ σ q ρ).Y st p (D ∪ E)) u0 a -
        lift (rhoS ρ) α s sg ((sysOf P Sst ℓ σ q ρ).Y st p D) u0 a) ≤
      convR d ^ 2 * ‖toE (rhoS ρ) s (lift (rhoS ρ) α s sg (fun a =>
        ((Join.ell (angAt P st p ((D ∪ E) ∪ Asg.U (sysOf P Sst ℓ σ q ρ).Dw a)) -
          Join.ell (angAt P st p (D ∪ Asg.U (sysOf P Sst ℓ σ q ρ).Dw a)) : ℝ) : ℂ)) u0)‖ ^ 2 := by
  set A := sysOf P Sst ℓ σ q ρ with hA
  set Ψ := simE (rhoS_pos ρ) s hα sg with hΨ
  set Y0 : AsgS (Supp ρ) s → ℝ := fun a => angAt P st p (D ∪ Asg.U A.Dw a.1) with hY0
  set Y1 : AsgS (Supp ρ) s → ℝ := fun a => angAt P st p ((D ∪ E) ∪ Asg.U A.Dw a.1) with hY1
  have hc0 : ‖liftCLM Ψ (fun a => (Y0 a : ℂ)) - diagCLM (fun a => (Y0 a : ℂ))‖ ≤ β :=
    close_pref P Sst σ q ρ hT hα hβ0 sg hst p hqD
      ((cost_node P Sst hRet hDc).mono (fun _ => le_rfl) (by linarith))
  have hc1 : ‖liftCLM Ψ (fun a => (Y1 a : ℂ)) - diagCLM (fun a => (Y1 a : ℂ))‖ ≤ β :=
    close_pref P Sst σ q ρ hT hα hβ0 sg hst p (D' := D ∪ E)
      (fun j => mem_union_left _ (hqD j))
      ((cost_node P Sst hRet (accLe_indS_union Sst hDc hE)).mono (fun _ => le_rfl)
        (by linarith))
  have hK0 : ∀ a, Join.InK (Sec8.Ymin d) (Y0 a) := fun a => angAt_InK P hd hst.1 p _
  have hK1 : ∀ a, Join.InK (Sec8.Ymin d) (Y1 a) := fun a => angAt_InK P hd hst.1 p _
  have hr := (convOK_spec hd).2.2 Ψ Y0 Y1 β hβ (fun a => ⟨hK0 a, angAt_le P hd st p _⟩)
    (fun a => ⟨hK1 a, angAt_le P hd st p _⟩) hc0 hc1
  have hconv := Join.convert_le_clm Ψ (Sec8.Ymin_pos hd) hK0 hK1 hr (fun _ => 1)
    (toE (rhoS ρ) s u0)
  rw [liftCLM_one] at hconv
  have hL : toE (rhoS ρ) s (fun a => lift (rhoS ρ) α s sg (A.Y st p (D ∪ E)) u0 a -
        lift (rhoS ρ) α s sg (A.Y st p D) u0 a) =
      (liftCLM Ψ (fun a => (Y1 a : ℂ)) - liftCLM Ψ (fun a => (Y0 a : ℂ))) (toE (rhoS ρ) s u0) := by
    show toE (rhoS ρ) s (lift (rhoS ρ) α s sg (A.Y st p (D ∪ E)) u0 -
        lift (rhoS ρ) α s sg (A.Y st p D) u0) = _
    rw [toE_sub, ← liftCLM_simE (rhoS_pos ρ) s hα, ← liftCLM_simE (rhoS_pos ρ) s hα]
    rfl
  have hR : toE (rhoS ρ) s (lift (rhoS ρ) α s sg (fun a =>
        ((Join.ell (angAt P st p ((D ∪ E) ∪ Asg.U A.Dw a)) -
          Join.ell (angAt P st p (D ∪ Asg.U A.Dw a)) : ℝ) : ℂ)) u0) =
      (liftCLM Ψ (fun a => (Join.ell (Y1 a) : ℂ)) - liftCLM Ψ (fun a => (Join.ell (Y0 a) : ℂ)))
        (toE (rhoS ρ) s u0) := by
    rw [← liftCLM_sub, ← liftCLM_simE (rhoS_pos ρ) s hα]
    congr 2
    funext a
    push_cast
    rfl
  rw [← norm_toE_sq s (rhoS_pos ρ), hL, hR]
  calc _ ≤ (convR d * ‖(liftCLM Ψ (fun a => (Join.ell (Y1 a) : ℂ)) -
          liftCLM Ψ (fun a => (Join.ell (Y0 a) : ℂ))) (toE (rhoS ρ) s u0)‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (by exact hconv) 2
    _ = _ := by ring

/-- **The field `conv` of `Wire9.AnaT`** for the context `ctxOf σ ρ c0 p j` of a retained outer
prefix (`b(S_*∖S_p) ≤ S`), with `C_cv = convR d ²` and `β ≤ convG d`. -/
theorem conv_ctx (hd : 2 ≤ d) (c0 : Ctx V d (Supp ρ)) (hρw : c0.ρw = rhoS ρ)
    (hDw : c0.Dw = (sysOf P Sst ℓ σ q ρ).Dw) {S Vb β : ℝ}
    (hT : (sysOf P Sst ℓ σ q ρ).Trial c0.α S c0.s Vb β) (hα : 0 < c0.α) (hβ0 : 0 ≤ β)
    (hβ : β ≤ convG d) (hS : 0 ≤ S) {u : V} (hst : DirStart P Sst c0.st u)
    (hqD : ∀ j, q j ∈ c0.D) (hDc : AccLe G d Sst (indS c0.D) Vb)
    (hq : ∀ j, P.nbr (σ j).1 (σ j).2 = some (q j)) (hW3 : Wire9.W3live P Sst σ q ρ)
    (hW1 : ∀ j v, ρ.p j v ≠ 0 → AccLe G d Sst
      (Geom.nbW G (Geom.nomPath P (σ j).1 (σ j).2 (q j) (ℓ j) v)) S)
    (p : Pref d) (hRet : RetS P Sst c0.st S p) (j : Fin m) :
    ∀ χ, ρ.p j χ ≠ 0 → termOf P Sst σ q ρ c0 p j χ ≤ convR d ^ 2 *
      ‖toE (ctxOf σ ρ c0 p j).ρw (ctxOf σ ρ c0 p j).s (lift (ctxOf σ ρ c0 p j).ρw
        (ctxOf σ ρ c0 p j).α (ctxOf σ ρ c0 p j).s (ctxOf σ ρ c0 p j).sg
        (LamF P (ctxOf σ ρ c0 p j).st (ctxOf σ ρ c0 p j).p (ctxOf σ ρ c0 p j).D
          (ctxOf σ ρ c0 p j).Dw (ctxOf σ ρ c0 p j).σ₀ χ) (ctxOf σ ρ c0 p j).u)‖ ^ 2 := by
  intro χ hχ
  have hE := accLe_wErase_of_nbW P Sst (hq j) (hW3 j χ hχ).2.2 (hW1 j χ hχ)
  have h := conv_core P Sst σ q ρ hd hT hα hβ0 hβ hS c0.sg hst hqD hDc hE p hRet c0.u
  unfold termOf
  simp only [ctxOf]
  rw [hρw, hDw]
  exact h

end Core

end CriticalCounting.Walks.Prop31.Final
