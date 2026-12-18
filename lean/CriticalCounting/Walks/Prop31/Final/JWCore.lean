import CriticalCounting.Walks.Prop31.Final.JWAux

/-!
# Walks Prop 3.1, lane L18-J: the weighted join with the calibration multiplier (I7(b) core)

Paper (*Critical Ising and hard-core counting by compressing walks*, §8, tex 690–692, and §9.3
"The two return terms"):

> One may multiply the split sum by any common nonnegative function of the joined word.
> [...] Both bounds in (eq:twohazards) are independent of the split at `v`. They can thus multiply
> the entire sum in (eq:sharing).

## The weighted core (`JWProp`, `exists_wcore`)
Data as in `JCoreProp` (outer start `st`, `p`-independent prior `D₀`, site `y` with predecessor in
`D₀`), plus a `p`-dependent predicate `Act`, a `p`-dependent weight `0 ≤ r ≤ Φ` and a weight
`0 ≤ φ ≤ 3` of joined words with the **domination** `r(p) ≤ φ(p·π)` for every active tree word `p`
and every residual path `π : v_p → y`. Then
`Σ_p µ(p) 1_{Act}(p) r(p) ‖W̃_p u‖² ≤ (64e⁵b²)² C L^K ‖u‖² Σ_{ω : x → y} d^{-|ω|} φ(ω)
  + (64e⁵b²)² C (9 + 2Φ)(n+2)² e^{-L²} ‖u‖²`.

Proof: good prefixes (`GoodIC`) are retained, so `‖W̃_p u‖² ≤ (64e⁵b²)² Uf_p` (`ret_node_le`);
`r Uf_p = A_p (G_p + δ) r ≤ A_p Σ_π d^{-|π|} φ(p·π) + C_I δ Φ` (domination, L9 `A_le_CI`); L9's
`join_weighted` with L15's `lemma81_poly` and `badW_le`; bad prefixes by the crude bound.

## Deviations
Constants existential (L15's `lemma81_poly`, raised to `C ≥ 1` by `lemma81Hyp_mono`).
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset
open scoped Classical

namespace CriticalCounting.Walks.Prop31.Final

open CriticalCounting CriticalCounting.Walks.HardCore CriticalCounting.Walks.Prop31.Lift
  CriticalCounting.Walks.Prop31.Scale CriticalCounting.Walks.Prop31.Word
  CriticalCounting.Walks.Prop31.WordA CriticalCounting.HardCore.Walk

/-- The crude error of the bad prefixes is below `e^{-L²}`. -/
lemma crude_cut {L : ℝ} (hL : 4 * Real.exp 6 + 16 ≤ L) {n m sl : ℕ}
    (hn : (n : ℝ) + 2 ≤ Real.exp L) (hm : m ≤ 2 * (n + 2)) (hsl : (sl : ℝ) ≤ L) :
    (8 * ((m : ℝ) + 1)) ^ sl * (2 * Real.exp 3) ^ 2 * ((n : ℝ) * Real.exp (-(1 * L ^ 4))) ≤
      Real.exp (-(L ^ 2)) := by
  have he6 : 0 ≤ 4 * Real.exp 6 := by positivity
  have hpow := Concrete8.crude_pow_le (by linarith) hn hm hsl
  have hcut0 := Concrete8.exp_cut_le (C := 4 * Real.exp 6) he6 (by linarith) (by linarith) hn
  have e2 : (2 * Real.exp 3) ^ 2 = 4 * Real.exp 6 := by
    rw [mul_pow, ← Real.exp_nat_mul]; norm_num
  have hne : (n : ℝ) * Real.exp (-(1 * L ^ 4)) ≤ ((n : ℝ) + 1) * Real.exp (-(L ^ 4)) := by
    rw [one_mul]; exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
  have hne0 : 0 ≤ (n : ℝ) * Real.exp (-(1 * L ^ 4)) := by positivity
  calc (8 * ((m : ℝ) + 1)) ^ sl * (2 * Real.exp 3) ^ 2 * ((n : ℝ) * Real.exp (-(1 * L ^ 4)))
      = (8 * ((m : ℝ) + 1)) ^ sl * (4 * Real.exp 6) * ((n : ℝ) * Real.exp (-(1 * L ^ 4))) := by
        rw [e2]
    _ ≤ Real.exp (2 * L ^ 2) * (4 * Real.exp 6) * (((n : ℝ) + 1) * Real.exp (-(L ^ 4))) := by
        gcongr
    _ = 4 * Real.exp 6 * Real.exp (2 * L ^ 2) * (((n : ℝ) + 1) * Real.exp (-(L ^ 4))) := by ring
    _ ≤ Real.exp (-(L ^ 2)) := hcut0

/-- The error arithmetic of the weighted core. -/
lemma werr_arith {cK C nu δ Φ n e4 εW Ccr : ℝ} (hcK : 1 ≤ cK) (hC : 1 ≤ C) (hnu : 0 ≤ nu)
    (hδ : 0 ≤ δ) (hΦ : 0 ≤ Φ) (hn : 0 ≤ n) (hεW : εW ≤ 3 * n * δ) (hcut : Ccr * (n * e4) ≤ δ) :
    cK * (3 * n * (C * nu) * εW) + cK * (C * nu) * δ * Φ * n + Φ * Ccr * nu * (n * e4) ≤
      cK * C * (9 + 2 * Φ) * (n + 2) ^ 2 * δ * nu := by
  have hcC : 1 ≤ cK * C := one_le_mul_of_one_le_of_one_le hcK hC
  have hcC0 : 0 ≤ cK * C := by linarith
  have h1 : 3 * n * (C * nu) * εW ≤ 3 * n * (C * nu) * (3 * n * δ) :=
    mul_le_mul_of_nonneg_left hεW (by positivity)
  have h2 : Φ * Ccr * nu * (n * e4) = Φ * nu * (Ccr * (n * e4)) := by ring
  have h3 : Φ * nu * (Ccr * (n * e4)) ≤ Φ * nu * δ :=
    mul_le_mul_of_nonneg_left hcut (by positivity)
  have h4 : Φ * nu * δ ≤ cK * C * (Φ * nu * δ) := le_mul_of_one_le_left (by positivity) hcC
  have h5 : cK * (3 * n * (C * nu) * εW) ≤ cK * (3 * n * (C * nu) * (3 * n * δ)) :=
    mul_le_mul_of_nonneg_left h1 (by linarith)
  have h6 : 9 * n ^ 2 + Φ * n + Φ ≤ (9 + 2 * Φ) * (n + 2) ^ 2 := by nlinarith
  have h7 : cK * C * nu * δ * (9 * n ^ 2 + Φ * n + Φ) ≤
      cK * C * nu * δ * ((9 + 2 * Φ) * (n + 2) ^ 2) :=
    mul_le_mul_of_nonneg_left h6 (by positivity)
  have e : cK * (3 * n * (C * nu) * (3 * n * δ)) + cK * (C * nu) * δ * Φ * n +
      cK * C * (Φ * nu * δ) = cK * C * nu * δ * (9 * n ^ 2 + Φ * n + Φ) := by ring
  have e2 : cK * C * nu * δ * ((9 + 2 * Φ) * (n + 2) ^ 2) =
      cK * C * (9 + 2 * Φ) * (n + 2) ^ 2 * δ * nu := by ring
  linarith

/-- **The weighted core join property.** -/
def JWProp (d : ℕ) (L₈ C : ℝ) (Cβ K : ℕ) : Prop :=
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
  ∀ (u0 : Asg (Supp ρ) → ℂ) (Act : Pref d → Prop) (r : Pref d → ℝ) (Φ : ℝ)
    (φ : List V → ℝ), (∀ p, 0 ≤ r p) → (∀ p, r p ≤ Φ) → (∀ ω, 0 ≤ φ ω) → (∀ ω, φ ω ≤ 3) →
    (∀ p ∈ prefTree P st, Act p →
      ∀ π ∈ Join.pathsIn G (Join.resSet P st D₀ p) (Join.vx P st p) y,
        r p ≤ φ (Join.joinW P st p π)) →
    ∑ p ∈ prefTree P st, Hist.mu P st p.1 p.2 * (if Act p then r p *
      nrm2 (rhoS ρ) sl (lift (rhoS ρ) α sl sg (nodeW G d κ₀ b (pEnd P st p)
        (fun a => (pSet P st p \ D₀) \ Asg.U (sysOf P Sst ℓ σw qw ρ).Dw a) (some y)) u0)
      else 0) ≤
      calK b * C * L ^ K * nrm2 (rhoS ρ) sl u0 *
        ∑ ω ∈ Join.pathsIn G univ st.x y, HardCore.Geometry.wt d ω * φ ω +
      calK b * C * (9 + 2 * Φ) * ((Fintype.card V : ℝ) + 2) ^ 2 * Real.exp (-(L ^ 2)) *
        nrm2 (rhoS ρ) sl u0

/-- **The weighted core join** (constants from L15's `lemma81_poly`). -/
theorem exists_wcore {d : ℕ} (hd : 2 ≤ d) :
    ∃ (L₈ C : ℝ) (Cβ K : ℕ), 1 ≤ L₈ ∧ 1 ≤ C ∧ JWProp d L₈ C Cβ K := by
  obtain ⟨L₈', C', Cβ, K, hL₈', h81⟩ := Concrete8.lemma81_poly hd
  have he6 : 0 ≤ 4 * Real.exp 6 := by positivity
  refine ⟨max L₈' (4 * Real.exp 6 + 16), max C' 1, Cβ, K,
    le_trans (by linarith) (le_max_right _ _), le_max_right _ _, ?_⟩
  intro V _ _ G _ P hinj Sst m ℓ σw qw ρ α S Vb β sl hα hα1 hT hS st u₀ hdir D₀ hu₀D hqD hD₀
    y ι u hyu huD sbar hs0 hcov hsmall B hB hαB L hL hthr hloc hβ0 hβ hsl hm sg κ₀ b hκ hκ1 hb
    hβb u0 Act r Φ φ hr0 hrΦ hφ0 hφ3 hdom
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
  have hL4 : 4 ≤ L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hn : (n : ℝ) + 2 ≤ Real.exp L := by
    have := Real.exp_le_exp.mpr (show Real.log ((n : ℝ) + 2) ≤ L by linarith)
    rwa [Real.exp_log (by positivity)] at this
  have hLlog : 2 + Real.log ((n : ℝ) + 2) ≤ L := by linarith
  set C := max C' 1 with hCdef
  have hC1 : (1 : ℝ) ≤ C := le_max_right _ _
  have hK1 : (1 : ℝ) ≤ calK b := one_le_calK hb
  have hLK : (1 : ℝ) ≤ L ^ K := one_le_pow₀ hL1
  have hstS : st.S ⊆ Sst := by rw [hdir.2.2]; exact erase_subset _ _
  have hΦ0 : 0 ≤ Φ := (hr0 ⟨0, Fin.elim0⟩).trans (hrΦ _)
  have hφs0 : 0 ≤ ∑ ω ∈ Join.pathsIn G univ st.x y, HardCore.Geometry.wt d ω * φ ω :=
    sum_nonneg fun ω _ => mul_nonneg (HardCore.Geometry.wt_nonneg d ω) (hφ0 ω)
  have hE0 : 0 ≤ Real.exp (-(L ^ 2)) := (Real.exp_pos _).le
  have hRHS0 : 0 ≤ calK b * C * L ^ K * nrm2 (rhoS ρ) sl u0 *
        ∑ ω ∈ Join.pathsIn G univ st.x y, HardCore.Geometry.wt d ω * φ ω +
      calK b * C * (9 + 2 * Φ) * ((n : ℝ) + 2) ^ 2 * Real.exp (-(L ^ 2)) *
        nrm2 (rhoS ρ) sl u0 := by
    have : 0 ≤ calK b := calK_nonneg b
    have : 0 ≤ L ^ K := by positivity
    positivity
  set f : Pref d → ℝ := fun p => nrm2 (rhoS ρ) sl (lift (rhoS ρ) α sl sg (nodeW G d κ₀ b
    (pEnd P st p) (fun a => (pSet P st p \ D₀) \ Asg.U Dw a) (some y)) u0) with hf
  have hf0 : ∀ p, 0 ≤ f p := fun p => nrm2_nonneg hρ sl _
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
    refine sum_eq_zero fun p _ => ?_
    have h0 := hzero p
    simp only [hf] at h0
    rw [h0, mul_zero, ite_self, mul_zero]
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
    refine (accLe_compl (Sst := Sst) h1).mono (fun z => indS_mono (fun w hw => ?_) z)
      (by linarith)
    simp only [mem_union, mem_sdiff, mem_univ, true_and] at hw ⊢
    rcases hw with hw | hw
    · exact fun h => h.2 hw
    · intro h
      apply hw
      rw [hdir.2.2]
      exact mem_erase.2 ⟨fun e => h.2 (e ▸ hu₀D), h.1⟩
  have hB0 : 0 ≤ B := (sum_nonneg fun z _ => mul_nonneg (green_nonneg _ _) (hs0 z)).trans
    (hB st.x (hstS hdir.1.1))
  obtain ⟨ε0, hε0, hε1, hH⟩ := h81 V G P hinj Sst m ℓ σw qw ρ α S Vb β sl hα hT hS
    ⟨Sst.erase u, y, ι⟩ u hqry (D₀ ∪ (univ \ st.S)) (mem_union_left _ huD) hq' hcost' sbar hs0
    hcov hsmall B hB0 hB hαB L hL' hthr (hloc y) hβ0 hβ sg u0
  clear h81
  set Uf : Finset V → V → ℝ := Concrete8.UfC P Dw ⟨Sst.erase u, y, ι⟩ (rhoS ρ) α sl sg u0
    with hUf
  have hU0 : ∀ D z, 0 ≤ Uf D z := fun D z => nrm2_nonneg hρ sl _
  set δ := Real.exp (-(L ^ 2)) with hδdef
  have hδ : 0 < δ := Real.exp_pos _
  have hεδ : ((n : ℝ) + 1) * Real.exp (-(1 * L ^ 4)) ≤ δ := by
    rw [one_mul]; exact Concrete8.epsw_le_delta (by linarith) hn
  set CI := C * nrm2 (rhoS ρ) sl u0 with hCIdef
  have hCI0 : 0 ≤ CI := by positivity
  have hLK0 : 0 ≤ L ^ K := by positivity
  have hH' := Concrete8.lemma81Hyp_mono hH (by positivity)
    (mul_le_mul_of_nonneg_right (le_max_left C' 1) hnu)
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left C' 1) hLK0) hnu)
  have hbadW := Concrete8.badW_le hd (degree_le_of_portNumbering P) (Sst := Sst) st.x y
    (Sp := S) hε0 hε1 (by have := Geom.cmax_nonneg d; linarith) hLlog zero_le_one
  have hJW := Join.join_weighted hinj hH' hδ hεδ hCI0 hbadW φ hφ0 hφ3
  clear hH
  set GI : Pref d → Prop := fun p => Concrete8.GoodIC G d Sst S (Join.vlist P st p.1 p.2).reverse
    with hGI
  set A : Pref d → ℝ := fun p => Uf (univ \ Join.resSet P st D₀ p) (Join.vx P st p) /
    (Join.resG G d (Join.resSet P st D₀ p) (Join.vx P st p) y + δ) with hA
  set Spi : Pref d → ℝ := fun p => ∑ π ∈ Join.pathsIn G (Join.resSet P st D₀ p)
    (Join.vx P st p) y, HardCore.Geometry.wt d π * φ (Join.joinW P st p π) with hSpi
  have hresG : ∀ p, 0 ≤ Join.resG G d (Join.resSet P st D₀ p) (Join.vx P st p) y :=
    fun p => Join.resG_nonneg _ _ _
  have hA0 : ∀ p, 0 ≤ A p := fun p => div_nonneg (hU0 _ _) (by linarith [hresG p])
  have hSpi0 : ∀ p, 0 ≤ Spi p := fun p => sum_nonneg fun π _ =>
    mul_nonneg (HardCore.Geometry.wt_nonneg d π) (hφ0 _)
  set Ccr : ℝ := (8 * ((m : ℝ) + 1)) ^ sl * (2 * Real.exp 3) ^ 2 with hCcr
  have hCcr0 : 0 ≤ Ccr := by positivity
  have hcrude : ∀ p, f p ≤ Ccr * nrm2 (rhoS ρ) sl u0 := by
    intro p
    have h := nrm2_nodeW_crude (G := G) hρ (Concrete8.sum_rhoS_le_one ρ) hα hα1 sl sg hd
      (b := b) hκ hκ1 (by linarith) (pEnd P st p) (fun a => (pSet P st p \ D₀) \ Asg.U Dw a)
      (some y) u0
    rw [Fintype.card_fin] at h
    exact h
  have hK0 := calK_nonneg b
  -- the pointwise split
  have hpt : ∀ p ∈ prefTree P st, Hist.mu P st p.1 p.2 * (if Act p then r p * f p else 0) ≤
      calK b * (Hist.mu P st p.1 p.2 * (if GI p then A p * Spi p else 0)) +
      calK b * CI * δ * Φ * Hist.mu P st p.1 p.2 +
      Φ * Ccr * nrm2 (rhoS ρ) sl u0 * (Hist.mu P st p.1 p.2 * (if GI p then 0 else 1)) := by
    intro p hp
    have hmu := Hist.mu_nonneg P st p.1 p.2
    have t2 : 0 ≤ calK b * CI * δ * Φ * Hist.mu P st p.1 p.2 := by positivity
    by_cases hg : GI p
    · rw [if_pos hg, if_pos hg, mul_zero, mul_zero, add_zero]
      have t1 : 0 ≤ calK b * (Hist.mu P st p.1 p.2 * (A p * Spi p)) :=
        mul_nonneg hK0 (mul_nonneg hmu (mul_nonneg (hA0 p) (hSpi0 p)))
      by_cases hAct : Act p
      swap
      · rw [if_neg hAct, mul_zero]; linarith
      rw [if_pos hAct]
      have hR := retS_of_goodIC P hdir hp hg
      have hfU := ret_node_le hd P hα hT hS hdir hqD hD₀ hyu huD hloc hβ0.le sg hκ hκ1 hb hβb u0
        hp hR
      have hpt' : p ∈ Join.tree P st := by rw [← Concrete8.prefTree_eq_tree P hdir.1]; exact hp
      have hAle : A p ≤ CI := Join.A_le_CI hinj hH' hδ hεδ hCI0 hpt' hg
      have hpos : 0 < Join.resG G d (Join.resSet P st D₀ p) (Join.vx P st p) y + δ := by
        linarith [hresG p]
      have hUeq : Uf (univ \ Join.resSet P st D₀ p) (Join.vx P st p) =
          A p * (Join.resG G d (Join.resSet P st D₀ p) (Join.vx P st p) y + δ) := by
        simp only [hA]; rw [div_mul_cancel₀ _ hpos.ne']
      have hrG : r p * Join.resG G d (Join.resSet P st D₀ p) (Join.vx P st p) y ≤ Spi p := by
        unfold Join.resG
        rw [mul_sum]
        exact sum_le_sum fun π hπ => by
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_left (hdom p hp hAct π hπ)
            (HardCore.Geometry.wt_nonneg d π)
      have key : r p * Uf (univ \ Join.resSet P st D₀ p) (Join.vx P st p) ≤
          A p * Spi p + CI * δ * Φ := by
        rw [hUeq]
        have h1 : r p * (A p * (Join.resG G d (Join.resSet P st D₀ p) (Join.vx P st p) y + δ)) =
            A p * (r p * Join.resG G d (Join.resSet P st D₀ p) (Join.vx P st p) y) +
              A p * δ * r p := by ring
        rw [h1]
        have h2 := mul_le_mul_of_nonneg_left hrG (hA0 p)
        have h3 : A p * δ * r p ≤ CI * δ * Φ :=
          mul_le_mul (mul_le_mul_of_nonneg_right hAle hδ.le) (hrΦ p) (hr0 p) (by positivity)
        linarith
      have h4 : r p * f p ≤ calK b * (A p * Spi p) + calK b * CI * δ * Φ := by
        calc r p * f p ≤ r p * (calK b * Uf (univ \ Join.resSet P st D₀ p) (Join.vx P st p)) :=
              mul_le_mul_of_nonneg_left hfU (hr0 p)
          _ = calK b * (r p * Uf (univ \ Join.resSet P st D₀ p) (Join.vx P st p)) := by ring
          _ ≤ calK b * (A p * Spi p + CI * δ * Φ) := mul_le_mul_of_nonneg_left key hK0
          _ = calK b * (A p * Spi p) + calK b * CI * δ * Φ := by ring
      calc Hist.mu P st p.1 p.2 * (r p * f p)
          ≤ Hist.mu P st p.1 p.2 * (calK b * (A p * Spi p) + calK b * CI * δ * Φ) :=
            mul_le_mul_of_nonneg_left h4 hmu
        _ = calK b * (Hist.mu P st p.1 p.2 * (A p * Spi p)) +
            calK b * CI * δ * Φ * Hist.mu P st p.1 p.2 := by ring
    · rw [if_neg hg, if_neg hg, mul_zero, mul_zero, zero_add, mul_one]
      by_cases hAct : Act p
      swap
      · rw [if_neg hAct, mul_zero]; positivity
      rw [if_pos hAct]
      have h4 : r p * f p ≤ Φ * (Ccr * nrm2 (rhoS ρ) sl u0) :=
        mul_le_mul (hrΦ p) (hcrude p) (hf0 p) hΦ0
      have h5 := mul_le_mul_of_nonneg_left h4 hmu
      have e : Hist.mu P st p.1 p.2 * (Φ * (Ccr * nrm2 (rhoS ρ) sl u0)) =
          Φ * Ccr * nrm2 (rhoS ρ) sl u0 * Hist.mu P st p.1 p.2 := by ring
      linarith
  have hsum := sum_le_sum hpt
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum] at hsum
  -- the good part: L9's weighted join
  have hT1 : ∑ p ∈ prefTree P st, Hist.mu P st p.1 p.2 * (if GI p then A p * Spi p else 0) ≤
      C * L ^ K * nrm2 (rhoS ρ) sl u0 *
        ∑ ω ∈ Join.pathsIn G univ st.x y, HardCore.Geometry.wt d ω * φ ω +
      3 * n * CI * (((d : ℝ) + 1) / d * ((n : ℝ) * (2 * Real.exp (-(1 * L ^ 4))))) := by
    rw [Concrete8.sum_prefTree_eq P hdir.1]
    refine le_trans (le_of_eq ?_) (hJW.trans (add_le_add (mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun ω _ _ =>
        mul_nonneg (HardCore.Geometry.wt_nonneg d ω) (hφ0 ω))) (by positivity)) le_rfl))
    rw [sum_filter]
    refine sum_congr rfl fun p _ => ?_
    simp only [hGI, hA, hSpi]
    split_ifs <;> ring
  have hT2 := sum_mu_prefTree_le P hdir.1
  have hT3 := bad_goodIC_mass hd P hinj hdir hthr hLlog (S := S)
  have hcut : Ccr * ((n : ℝ) * Real.exp (-(1 * L ^ 4))) ≤ δ := crude_cut hLbig hn hm hsl
  have he4 : Real.exp (-(1 * L ^ 4)) ≤ δ := by
    rw [hδdef]; apply Real.exp_le_exp.2
    have : L ^ 2 ≤ L ^ 4 := pow_le_pow_right₀ hL1 (by norm_num)
    linarith
  have hεW : ((d : ℝ) + 1) / d * ((n : ℝ) * (2 * Real.exp (-(1 * L ^ 4)))) ≤ 3 * n * δ := by
    have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
    have hdd : ((d : ℝ) + 1) / d ≤ 3 / 2 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    have h0 : 0 ≤ (n : ℝ) * (2 * Real.exp (-(1 * L ^ 4))) := by positivity
    calc ((d : ℝ) + 1) / d * ((n : ℝ) * (2 * Real.exp (-(1 * L ^ 4))))
        ≤ 3 / 2 * ((n : ℝ) * (2 * Real.exp (-(1 * L ^ 4)))) := mul_le_mul_of_nonneg_right hdd h0
      _ = 3 * n * Real.exp (-(1 * L ^ 4)) := by ring
      _ ≤ 3 * n * δ := mul_le_mul_of_nonneg_left he4 (by positivity)
  have harith := werr_arith (cK := calK b) (C := C) (nu := nrm2 (rhoS ρ) sl u0) (Φ := Φ)
    (n := (n : ℝ)) (Ccr := Ccr) hK1 hC1 hnu hδ.le hΦ0 (Nat.cast_nonneg _) hεW hcut
  have hT3' : ∑ p ∈ prefTree P st, Hist.mu P st p.1 p.2 * (if GI p then (0 : ℝ) else 1) ≤
      (n : ℝ) * Real.exp (-(1 * L ^ 4)) := by
    simp only [hGI]; exact hT3
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  calc _ ≤ _ := hsum
    _ ≤ calK b * (C * L ^ K * nrm2 (rhoS ρ) sl u0 *
          ∑ ω ∈ Join.pathsIn G univ st.x y, HardCore.Geometry.wt d ω * φ ω +
          3 * n * CI * (((d : ℝ) + 1) / d * ((n : ℝ) * (2 * Real.exp (-(1 * L ^ 4)))))) +
        calK b * CI * δ * Φ * n +
        Φ * Ccr * nrm2 (rhoS ρ) sl u0 * ((n : ℝ) * Real.exp (-(1 * L ^ 4))) := by
        gcongr
    _ = calK b * C * L ^ K * nrm2 (rhoS ρ) sl u0 *
          ∑ ω ∈ Join.pathsIn G univ st.x y, HardCore.Geometry.wt d ω * φ ω +
        (calK b * (3 * n * (C * nrm2 (rhoS ρ) sl u0) *
          (((d : ℝ) + 1) / d * ((n : ℝ) * (2 * Real.exp (-(1 * L ^ 4)))))) +
        calK b * (C * nrm2 (rhoS ρ) sl u0) * δ * Φ * n +
        Φ * Ccr * nrm2 (rhoS ρ) sl u0 * ((n : ℝ) * Real.exp (-(1 * L ^ 4)))) := by
        rw [hCIdef]; ring
    _ ≤ _ := add_le_add le_rfl harith

end CriticalCounting.Walks.Prop31.Final
