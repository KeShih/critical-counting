import CriticalCounting.Walks.Prop31.Final.JMul

/-!
# Walks Prop 3.1, lane L18-J: the common core of the four joins of §9

Paper (*Critical Ising and hard-core counting by compressing walks*, §9.2, (eq:M), and §9.3, tex
830–836):

> Fixing `χ, t` and a candidate site `y` first, (eq:join) bounds the sum over `p` by
> `P(G(x,y) + nδ)`, since the earlier word erasures are fixed. The extra exponential multiplier has
> bounded lifted norm. [...] For fixed `χ, t, γ` through `y`, apply (eq:join) to sum the squared
> responses over `p`. All earlier fresh and continuation erasures are fixed.

## The core (`JCoreProp`, `exists_core`)
For an outer directed start `st` (predecessor `u₀`), a **`p`-independent** prior `D₀ ∋ u₀, q_j` of
cost `≤ V_b + 2S`, and a site `y` whose predecessor `u` (port `ι`) is in `D₀`, the node of the outer
prefix `p` has residual `S_p ∖ D₀` (with vacancies `U(a)`), target `v_p` and site `y`; then
`Σ_{p ∈ prefTree} µ(p) ‖(e^{h}(Y¹_p − Y⁰_p))~u‖² ≤ (64e⁵b²)² C L^K (G_{S_*}(x, y) + 2(n+2)e^{-L²}) ‖u‖²`.

Proof: retained prefixes (`RetS … S`) are in range (`NodeIn` of cost `S + V_b + 2S`, plus `b({v}) ≤ S`),
so the multiplier is removed (`nrm2_nodeW_le_mul`) and L15's `join_poly` applies to the plain
differences of all prefixes; non-retained prefixes have mass `≤ n e^{-L⁴}` (`nonret_mass_le`) and
the crude bound `(8(m+1))^s (2e³)² ≤ 4e⁶e^{2L²}` (`nrm2_nodeW_crude`).

## Deviations
The constants are existential (from L15's `join_poly`); `L₈` is enlarged by `4e⁶ + 16` for the
crude term.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset

namespace CriticalCounting.Walks.Prop31.Final

open CriticalCounting CriticalCounting.Walks.HardCore CriticalCounting.Walks.Prop31.Lift
  CriticalCounting.Walks.Prop31.Scale CriticalCounting.Walks.Prop31.Word
  CriticalCounting.Walks.Prop31.WordA CriticalCounting.HardCore.Walk

/-- **The core join property** (constants `L₈, C, C_β, K`). -/
def JCoreProp (d : ℕ) (L₈ C : ℝ) (Cβ K : ℕ) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : PortNumbering G d), PortInj P →
  ∀ (Sst : Finset V) (m : ℕ) (ℓ : Fin m → ℕ) (σw : Fin m → Dart V d) (qw : Fin m → V)
    (ρ : Anova.PW (fun j => Word d (ℓ j))) (α S Vb β : ℝ) (sl : ℕ),
    0 < α → α ≤ 1 → (sysOf P Sst ℓ σw qw ρ).Trial α S sl Vb β → 0 ≤ S →
  ∀ (st : HState V d) (u₀ : V), DirStart P Sst st u₀ →
  ∀ (D₀ : Finset V), u₀ ∈ D₀ → (∀ j, qw j ∈ D₀) → AccLe G d Sst (indS D₀) (Vb + 2 * S) →
  ∀ (y : V) (ι : Fin (d + 1)) (u : V), P.nbr y ι = some u → u ∈ D₀ →
  ∀ (sbar : V → ℝ), (∀ z, 0 ≤ sbar z) →
    (∀ z ∈ Sst, ∑ j, ∑ ω, rhoS ρ j ω *
      (if z ∈ (sysOf P Sst ℓ σw qw ρ).Dw j ω then 1 else 0) ≤ sbar z) →
    (∀ z ∈ Sst, α * √(sbar z) ≤ 1) →
  ∀ (B : ℝ), (∀ x ∈ Sst, ∑ z, green (Geom.onSet G Sst) d x z * sbar z ≤ B) →
    2 * α * √B ≤ β →
  ∀ (L : ℝ), L₈ + Real.log ((Fintype.card V : ℝ) + 2) ≤ L →
    Geom.pathConst d * (1 + 2) * L ^ 5 + Geom.cmax d ≤ S →
    (∀ z, AccLe G d Sst (Geom.nbW G [z]) S) →
    0 < β → β ≤ (L ^ Cβ)⁻¹ → (sl : ℝ) ≤ L → m ≤ 2 * (Fintype.card V + 2) →
  ∀ (sg : Sgn) (κ₀ b : ℝ), 0 ≤ κ₀ → κ₀ ≤ 1 → 1 ≤ b → β ≤ 1 / (8 * b) →
  ∀ (u0 : Asg (Supp ρ) → ℂ),
    ∑ p ∈ prefTree P st, Hist.mu P st p.1 p.2 *
      nrm2 (rhoS ρ) sl (lift (rhoS ρ) α sl sg (nodeW G d κ₀ b (pEnd P st p)
        (fun a => (pSet P st p \ D₀) \ Asg.U (sysOf P Sst ℓ σw qw ρ).Dw a) (some y)) u0) ≤
      calK b * C * L ^ K * (gr G d Sst st.x y +
        2 * ((Fintype.card V : ℝ) + 2) * Real.exp (-(L ^ 2))) * nrm2 (rhoS ρ) sl u0

section Aux

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ}

lemma indS_single_le_nbW (v z : V) : indS {v} z ≤ Geom.nbW G [v] z := by
  refine indS_le_of_subset (fun z => by unfold Geom.nbW; positivity) (fun z hz => ?_) z
  rw [mem_singleton] at hz
  subst hz
  simp [Geom.nbW, HardCore.Geometry.nbhd]

/-- A node with a missing site in its residual has zero calibrated difference. -/
lemma nodeW_eq_zero_of_not_mem {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : ι → Type*}
    (κ₀ b : ℝ) (v : V) (Wf : Asg Ω → Finset V) (y : V) (hy : ∀ a, y ∉ Wf a) :
    nodeW G d κ₀ b v Wf (some y) = 0 := by
  funext a
  have h0 : angO G d (Wf a) (some y) = 0 := by
    simp only [angO, hcAngle, if_neg (hy a)]
  have h1 : angO G d ((Wf a).erase v) (some y) = 0 := by
    simp only [angO, hcAngle, if_neg (fun h => hy a (mem_of_mem_erase h))]
  simp [nodeW, calW, h0, h1]

lemma nrm2_zero_fn {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : ι → Type*}
    [∀ j, DecidableEq (Ω j)] [∀ j, Fintype (Ω j)] (ρ : ∀ j, Ω j → ℝ) (s : ℕ) :
    nrm2 ρ s (0 : Asg Ω → ℂ) = 0 := by
  simp [nrm2]

end Aux

/-- **The core join** (constants from L15's `join_poly`). -/
theorem exists_core {d : ℕ} (hd : 2 ≤ d) :
    ∃ (L₈ C : ℝ) (Cβ K : ℕ), 0 ≤ L₈ ∧ 1 ≤ C ∧ JCoreProp d L₈ C Cβ K := by
  obtain ⟨L₈', C', Cβ, K, hL₈', hJ⟩ := Concrete8.join_poly hd
  refine ⟨max L₈' (4 * Real.exp 6 + 16), max C' 1, Cβ, K, by positivity, le_max_right _ _, ?_⟩
  intro V _ _ G _ P hinj Sst m ℓ σw qw ρ α S Vb β sl hα hα1 hT hS st u₀ hdir D₀ hu₀D hqD hD₀
    y ι u hyu huD sbar hs0 hcov hsmall B hB hαB L hL hthr hloc hβ0 hβ hsl hm sg κ₀ b hκ hκ1 hb hβb
    u0
  classical
  set n := Fintype.card V with hn_def
  set Dw := (sysOf P Sst ℓ σw qw ρ).Dw with hDw
  have hρ := rhoS_pos ρ
  have hnu := nrm2_nonneg hρ sl u0
  have hlog0 : 0 ≤ Real.log ((n : ℝ) + 2) := Real.log_nonneg (by
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg _; linarith)
  have hmx1 := le_max_left L₈' (4 * Real.exp 6 + 16)
  have hmx2 := le_max_right L₈' (4 * Real.exp 6 + 16)
  have hL' : L₈' + Real.log ((n : ℝ) + 2) ≤ L := by linarith
  have hLbig : 4 * Real.exp 6 + 16 ≤ L := by linarith
  have he6 : 0 ≤ 4 * Real.exp 6 := by positivity
  have hL4 : 4 ≤ L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hn : (n : ℝ) + 2 ≤ Real.exp L := by
    have := Real.exp_le_exp.mpr (show Real.log ((n : ℝ) + 2) ≤ L by linarith)
    rwa [Real.exp_log (by positivity)] at this
  have hLlog : 2 + Real.log ((n : ℝ) + 2) ≤ L := by linarith
  have hC1 : (1 : ℝ) ≤ max C' 1 := le_max_right _ _
  have hK1 : (1 : ℝ) ≤ calK b := one_le_calK hb
  have hLK : (1 : ℝ) ≤ L ^ K := one_le_pow₀ hL1
  have hgr0 : 0 ≤ gr G d Sst st.x y := gr_nonneg G d Sst st.x y
  have hE0 : 0 ≤ Real.exp (-(L ^ 2)) := (Real.exp_pos _).le
  have hRHS0 : 0 ≤ calK b * max C' 1 * L ^ K * (gr G d Sst st.x y +
      2 * ((n : ℝ) + 2) * Real.exp (-(L ^ 2))) * nrm2 (rhoS ρ) sl u0 := by
    have : 0 ≤ L ^ K := by positivity
    have : 0 ≤ calK b := calK_nonneg b
    positivity
  have hstS : st.S ⊆ Sst := by rw [hdir.2.2]; exact erase_subset _ _
  -- the node functions
  set f : Pref d → ℝ := fun p => nrm2 (rhoS ρ) sl (lift (rhoS ρ) α sl sg (nodeW G d κ₀ b
    (pEnd P st p) (fun a => (pSet P st p \ D₀) \ Asg.U Dw a) (some y)) u0) with hf
  -- case A: the site is never alive
  by_cases hyA : y ∉ Sst ∨ y = u
  · have hzero : ∀ p, f p = 0 := by
      intro p
      simp only [hf]
      rw [nodeW_eq_zero_of_not_mem κ₀ b _ _ y (fun a h => ?_), lift_zero, nrm2_zero_fn]
      have h1 := mem_sdiff.1 (mem_sdiff.1 h).1
      rcases hyA with h' | h'
      · exact h' (hstS (pSet_subset P st p h1.1))
      · exact h1.2 (h' ▸ huD)
    refine le_trans (le_of_eq ?_) hRHS0
    exact sum_eq_zero fun p _ => by
      have h0 := hzero p
      simp only [hf] at h0
      rw [h0, mul_zero]
  push Not at hyA
  obtain ⟨hyS, hyne⟩ := hyA
  have hqry : DirStart P Sst ⟨Sst.erase u, y, ι⟩ u := by
    refine ⟨⟨mem_erase.2 ⟨hyne, hyS⟩, fun u' hu' => ?_⟩, hyu, rfl⟩
    have : u' = u := by
      have h2 : P.nbr y ι = some u' := hu'
      rw [hyu] at h2; exact (Option.some.inj h2).symm
    subst this
    exact notMem_erase _ _
  have hq' : ∀ j, qw j ∈ D₀ ∪ (univ \ st.S) := fun j => mem_union_left _ (hqD j)
  have hcost' : AccLe G d Sst (indS (D₀ ∪ (univ \ st.S))) (Vb + 93 * S) := by
    have h1 : AccLe G d Sst (indS (Sst \ (Sst \ D₀))) (Vb + 2 * S) :=
      hD₀.mono (fun z => indS_mono (fun w hw => by
        simp only [mem_sdiff] at hw; tauto) z) le_rfl
    refine (accLe_compl (Sst := Sst) h1).mono (fun z => indS_mono (fun w hw => ?_) z) (by linarith)
    simp only [mem_union, mem_sdiff, mem_univ, true_and] at hw ⊢
    rcases hw with hw | hw
    · exact fun h => h.2 hw
    · intro h
      apply hw
      rw [hdir.2.2]
      exact mem_erase.2 ⟨fun e => h.2 (e ▸ hu₀D), h.1⟩
  -- L15's (eq:join) for the plain differences
  have hjoin := hJ V G P hinj Sst m ℓ σw qw ρ α S Vb β sl hα hα1 hT hS st u₀ hdir u y ι hqry D₀
    huD hq' hcost' sbar hs0 hcov hsmall B hB hαB L hL' hthr (hloc y) hβ0 hβ hsl hm sg u0
  clear hJ
  set g : Pref d → ℝ := fun p => nrm2 (rhoS ρ) sl (fun a =>
    lift (rhoS ρ) α sl sg (fun a' => (hcAngle G (lamC d)
      (((Join.resSet P st D₀ p) \ Asg.U Dw a').erase (Join.vx P st p)) y : ℂ)) u0 a -
    lift (rhoS ρ) α sl sg (fun a' => (hcAngle G (lamC d)
      ((Join.resSet P st D₀ p) \ Asg.U Dw a') y : ℂ)) u0 a) with hg
  have hg0 : ∀ p, 0 ≤ g p := fun p => nrm2_nonneg hρ sl _
  -- the crude bound
  set Ccr : ℝ := (8 * ((m : ℝ) + 1)) ^ sl * (2 * Real.exp 3) ^ 2 with hCcr
  have hCcr0 : 0 ≤ Ccr := by positivity
  have hcrude : ∀ p, f p ≤ Ccr * nrm2 (rhoS ρ) sl u0 := by
    intro p
    have h := nrm2_nodeW_crude (G := G) hρ (Concrete8.sum_rhoS_le_one ρ) hα hα1 sl sg hd (b := b) hκ hκ1
      (by linarith) (pEnd P st p) (fun a => (pSet P st p \ D₀) \ Asg.U Dw a) (some y) u0
    rw [Fintype.card_fin] at h
    exact h
  -- retained prefixes: the multiplier is removed
  have hret : ∀ p ∈ prefTree P st, RetS P Sst st S p → f p ≤ calK b * g p := by
    intro p hp hR
    have hl := live_of_mem_prefTree P hp
    set R := pSet P st p \ D₀ with hRdef
    have hN : NodeIn P Sst qw R (some (y, ι)) (S + (Vb + 2 * S)) := {
      sub := sdiff_subset.trans ((pSet_subset P st p).trans hstS)
      q := fun j hj => (mem_sdiff.1 hj).2 (hqD j)
      pred := fun b' hb' _ => by
        cases hb'
        exact ⟨u, hyu, fun h => (mem_sdiff.1 h).2 huD⟩
      cost := by
        refine (hR.add hD₀).mono (fun z => ?_) le_rfl
        refine (indS_mono (D' := (Sst \ pSet P st p) ∪ D₀) (fun w hw => ?_) z).trans
          (indS_union_le _ _ z)
        simp only [hRdef, mem_sdiff, mem_union] at hw ⊢
        tauto }
    have hv : AccLe G d Sst (indS {pEnd P st p}) S :=
      (hloc (pEnd P st p)).mono (fun z => indS_single_le_nbW _ z) le_rfl
    have hNC := hN.nclose σw ρ hd hT hα hβ0.le sg (pEnd P st p) hv hS (by linarith)
    have hmul := nrm2_nodeW_le_mul hρ sl hα sg hd hκ hκ1 hb hβb (pEnd P st p)
      (fun a => R \ Asg.U Dw a) (some y) hNC.1 hNC.2 u0
    refine hmul.trans (le_of_eq ?_)
    congr 1
    simp only [hg]
    rw [resSet_eq P hl, ← pEnd_eq_vx P hl]
    have e : (fun a => (angO G d ((R \ Asg.U Dw a).erase (pEnd P st p)) (some y) : ℂ) -
        (angO G d (R \ Asg.U Dw a) (some y) : ℂ)) =
        (fun a' => (hcAngle G (lamC d) ((R \ Asg.U Dw a').erase (pEnd P st p)) y : ℂ)) -
        (fun a' => (hcAngle G (lamC d) (R \ Asg.U Dw a') y : ℂ)) := rfl
    rw [e, lift_sub]
    rfl
  -- pointwise split
  have hpt : ∀ p ∈ prefTree P st, Hist.mu P st p.1 p.2 * f p ≤
      calK b * (Hist.mu P st p.1 p.2 * g p) + Ccr * nrm2 (rhoS ρ) sl u0 *
        (Hist.mu P st p.1 p.2 * (if ¬ RetS P Sst st S p then 1 else 0)) := by
    intro p hp
    have hmu := Hist.mu_nonneg P st p.1 p.2
    have hK0 := calK_nonneg b
    by_cases hR : RetS P Sst st S p
    · rw [if_neg (not_not.2 hR), mul_zero, mul_zero, add_zero]
      have h1 := mul_le_mul_of_nonneg_left (hret p hp hR) hmu
      linarith
    · rw [if_pos hR, mul_one]
      have h1 := mul_le_mul_of_nonneg_left (hcrude p) hmu
      have h2 : 0 ≤ calK b * (Hist.mu P st p.1 p.2 * g p) :=
        mul_nonneg hK0 (mul_nonneg hmu (hg0 p))
      linarith
  have hsum := sum_le_sum hpt
  rw [sum_add_distrib, ← mul_sum, ← mul_sum] at hsum
  have e1 : ∑ p ∈ prefTree P st, Hist.mu P st p.1 p.2 *
      (if ¬ RetS P Sst st S p then (1 : ℝ) else 0) =
      ∑ p ∈ (prefTree P st).filter (fun p => ¬ RetS P Sst st S p), Hist.mu P st p.1 p.2 := by
    rw [sum_filter]; exact sum_congr rfl fun p _ => by split_ifs <;> simp
  rw [e1] at hsum
  have hmass := nonret_mass_le hd P hinj hdir (S := S) hthr hLlog
  -- the crude error is below `e^{-L²}`
  have hcut : Ccr * ((n : ℝ) * Real.exp (-(1 * L ^ 4))) ≤ Real.exp (-(L ^ 2)) := by
    have hpow := Concrete8.crude_pow_le hL4 hn hm hsl
    have hcut0 := Concrete8.exp_cut_le (C := 4 * Real.exp 6) he6 (by linarith) (by linarith) hn
    have e2 : (2 * Real.exp 3) ^ 2 = 4 * Real.exp 6 := by
      rw [mul_pow, ← Real.exp_nat_mul]; norm_num
    have hne : (n : ℝ) * Real.exp (-(1 * L ^ 4)) ≤ ((n : ℝ) + 1) * Real.exp (-(L ^ 4)) := by
      rw [one_mul]; nlinarith [Real.exp_pos (-(L ^ 4))]
    have hne0 : 0 ≤ (n : ℝ) * Real.exp (-(1 * L ^ 4)) := by positivity
    calc Ccr * ((n : ℝ) * Real.exp (-(1 * L ^ 4)))
        = (8 * ((m : ℝ) + 1)) ^ sl * (4 * Real.exp 6) * ((n : ℝ) * Real.exp (-(1 * L ^ 4))) := by
          rw [hCcr, e2]
      _ ≤ Real.exp (2 * L ^ 2) * (4 * Real.exp 6) * (((n : ℝ) + 1) * Real.exp (-(L ^ 4))) := by
          gcongr
      _ = 4 * Real.exp 6 * Real.exp (2 * L ^ 2) * (((n : ℝ) + 1) * Real.exp (-(L ^ 4))) := by ring
      _ ≤ Real.exp (-(L ^ 2)) := hcut0
  -- assemble
  set A : ℝ := calK b * max C' 1 * L ^ K with hA
  have hA1 : 1 ≤ A := by
    have h1 : 1 ≤ calK b * max C' 1 := one_le_mul_of_one_le_of_one_le hK1 hC1
    exact one_le_mul_of_one_le_of_one_le h1 hLK
  set E := ((n : ℝ) + 2) * Real.exp (-(L ^ 2)) with hEdef
  have hE0' : 0 ≤ E := by positivity
  have hstep1 : calK b * ∑ p ∈ prefTree P st, Hist.mu P st p.1 p.2 * g p ≤
      A * (gr G d Sst st.x y + E) * nrm2 (rhoS ρ) sl u0 := by
    have h1 := mul_le_mul_of_nonneg_left hjoin (calK_nonneg b)
    refine h1.trans ?_
    have hC'C : C' ≤ max C' 1 := le_max_left _ _
    have hX : 0 ≤ L ^ K * (gr G d Sst st.x y + E) * nrm2 (rhoS ρ) sl u0 := by positivity
    have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hC'C hX) (calK_nonneg b)
    calc calK b * (C' * L ^ K * (gr G d Sst st.x y + E) * nrm2 (rhoS ρ) sl u0)
        = calK b * (C' * (L ^ K * (gr G d Sst st.x y + E) * nrm2 (rhoS ρ) sl u0)) := by ring
      _ ≤ calK b * (max C' 1 * (L ^ K * (gr G d Sst st.x y + E) * nrm2 (rhoS ρ) sl u0)) := h2
      _ = A * (gr G d Sst st.x y + E) * nrm2 (rhoS ρ) sl u0 := by rw [hA]; ring
  have hstep2 : Ccr * nrm2 (rhoS ρ) sl u0 *
      ∑ p ∈ (prefTree P st).filter (fun p => ¬ RetS P Sst st S p), Hist.mu P st p.1 p.2 ≤
      A * E * nrm2 (rhoS ρ) sl u0 := by
    have h1 := mul_le_mul_of_nonneg_left hmass (mul_nonneg hCcr0 hnu)
    have hn2 : (1 : ℝ) ≤ (n : ℝ) + 2 := by
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg _
      linarith
    have h3 : Real.exp (-(L ^ 2)) ≤ E := by
      rw [hEdef]; exact le_mul_of_one_le_left hE0 hn2
    have h2 : Real.exp (-(L ^ 2)) ≤ A * E := h3.trans (le_mul_of_one_le_left hE0' hA1)
    calc Ccr * nrm2 (rhoS ρ) sl u0 *
          ∑ p ∈ (prefTree P st).filter (fun p => ¬ RetS P Sst st S p), Hist.mu P st p.1 p.2
        ≤ Ccr * nrm2 (rhoS ρ) sl u0 * ((n : ℝ) * Real.exp (-(1 * L ^ 4))) := h1
      _ = (Ccr * ((n : ℝ) * Real.exp (-(1 * L ^ 4)))) * nrm2 (rhoS ρ) sl u0 := by ring
      _ ≤ Real.exp (-(L ^ 2)) * nrm2 (rhoS ρ) sl u0 := mul_le_mul_of_nonneg_right hcut hnu
      _ ≤ A * E * nrm2 (rhoS ρ) sl u0 := mul_le_mul_of_nonneg_right h2 hnu
  calc _ ≤ _ := hsum
    _ ≤ A * (gr G d Sst st.x y + E) * nrm2 (rhoS ρ) sl u0 + A * E * nrm2 (rhoS ρ) sl u0 :=
        add_le_add hstep1 hstep2
    _ = calK b * max C' 1 * L ^ K * (gr G d Sst st.x y +
        2 * ((n : ℝ) + 2) * Real.exp (-(L ^ 2))) * nrm2 (rhoS ρ) sl u0 := by
        rw [hA, hEdef]; ring

end CriticalCounting.Walks.Prop31.Final
