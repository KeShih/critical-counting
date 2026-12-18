import CriticalCounting.Walks.Prop31.Concrete8.JoinW
import CriticalCounting.Walks.Prop31.Concrete8.Const3

/-!
# Concrete8/Final: Lemma 8.1 and (eq:join) with polynomial constants (B3 S8.27, S8.29, §7)

Lane L15. Paper (§8, Lemma 8.1 and "Joining two paths"):

> There are inverse polynomials `ε₀, β₈, α₈` and a polynomial `P₈` such that … (eq:sharing) …
> `Σ_p d^{-|p|} ‖U_p u‖² ≤ P (G(x, y) + (n+2)δ) ‖u‖²`. (eq:join)

Blueprint B3 §7 (interfaces produced for §9): P-8.1 and P-join, under `L ≥ L₈`, `β ≤ β₈`,
`α ≤ α₈` (inverse polynomials), (eq:trial) on admissible priors, the H-range.

## Statements
* **`join_poly`**: there are `L₈, C` and exponents `C_β, K` (depending on `d` only) such that for
  every instance (L6's `sysOf`), every outer directed start `s₀`, every query directed start
  `⟨S_* ∖ {u}, y, ι⟩` and fixed prior `D₀ ∋ u` with `D₀ ∪ (V ∖ S(s₀))` admissible
  (`b ≤ V_b + 93S`, contains the word predecessors), under `Trial(s, V_b, β)`, the mask data with
  `2α√B ≤ β`, `0 < α ≤ 1`, `0 < β ≤ L^{-C_β}`, `s ≤ L`, `m ≤ 2(n+2)`, `L ≥ L₈ + log(n+2)`,
  `S ≥ 3·pathConst·L⁵ + cmax`, `b(N[y]) ≤ S`:
  `Σ_{p ∈ prefTree s₀} µ(p) ‖(Ỹ¹_p − Ỹ⁰_p) u‖² ≤ C L^K (G_{S_*}(x, y) + (n+2) e^{-L²}) ‖u‖²`
  (residual-set notation of `join_node`).

## Deviations
`δ = e^{-L²}`, `c₀ = 1` (exceptional masses `e^{-L⁴}`); Green function of the current graph.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset
open scoped Classical

namespace CriticalCounting.Walks.Prop31.Concrete8

open CriticalCounting CriticalCounting.Walks.HardCore CriticalCounting.Walks.Prop31.Scale
open CriticalCounting.Walks.Prop31.Glue CriticalCounting.Walks.Prop31.Lift Sec8
open CriticalCounting.HardCore.Walk CriticalCounting.HardCore.Geometry

variable {d : ℕ}

section Aux

/-- `(8(m+1))^s ≤ e^{2L²}` for `s ≤ L`, `m ≤ 2(n+2)`, `n + 2 ≤ e^L`, `L ≥ 4`. -/
lemma crude_pow_le {L : ℝ} (hL3 : 4 ≤ L) {n m sl : ℕ} (hn : (n : ℝ) + 2 ≤ Real.exp L)
    (hm : m ≤ 2 * (n + 2)) (hsl : (sl : ℝ) ≤ L) :
    (8 * ((m : ℝ) + 1)) ^ sl ≤ Real.exp (2 * L ^ 2) := by
  have hm' : (m : ℝ) ≤ 2 * ((n : ℝ) + 2) := by exact_mod_cast hm
  have hb1 : (1 : ℝ) ≤ 8 * ((m : ℝ) + 1) := by have : (0 : ℝ) ≤ m := Nat.cast_nonneg _; linarith
  have hb : 8 * ((m : ℝ) + 1) ≤ 24 * Real.exp L := by
    have := Real.add_one_le_exp L
    nlinarith
  have h20 : (24 : ℝ) ≤ Real.exp L := by
    have := Real.add_one_le_exp L
    have h2 : Real.exp 4 ≤ Real.exp L := Real.exp_le_exp.mpr hL3
    have h3 : (24 : ℝ) ≤ Real.exp 4 := by
      have := Real.exp_one_gt_d9
      have e3 : Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
      rw [e3]
      have h1 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith
      calc (24 : ℝ) ≤ 2.7 ^ 4 := by norm_num
        _ ≤ Real.exp 1 ^ 4 := by gcongr
    linarith
  have hpos : (0 : ℝ) ≤ 8 * ((m : ℝ) + 1) := by linarith
  calc (8 * ((m : ℝ) + 1)) ^ sl ≤ (Real.exp L * Real.exp L) ^ sl := by
        refine pow_le_pow_left₀ hpos ?_ sl
        nlinarith [Real.exp_pos L]
    _ = Real.exp (2 * L * sl) := by
        rw [← Real.exp_add, ← Real.exp_nat_mul]; ring_nf
    _ ≤ Real.exp (2 * L ^ 2) := by
        apply Real.exp_le_exp.mpr
        have : 0 ≤ L := by linarith
        nlinarith

/-- The error terms of `join_concrete` (with `c₀ = 1`) are `≤ (1 + 80 C'_ch)(n+2)δ`. -/
lemma err_le {n m sl : ℕ} {L β Cp : ℝ} (hd : 2 ≤ d) (hCp : 0 ≤ Cp) (hL4 : 4 ≤ L)
    (hn : (n : ℝ) + 2 ≤ Real.exp L) (hm : m ≤ 2 * (n + 2)) (hsl : (sl : ℝ) ≤ L) (hβ0 : 0 ≤ β)
    (hβ1 : β ≤ 1)
    (hεδ : ((n : ℝ) + 1) * Real.exp (-(1 * L ^ 4)) ≤ Real.exp (-(L ^ 2)))
    (hc : 16 * Real.exp (2 * L ^ 2) * (((n : ℝ) + 1) * Real.exp (-(L ^ 4))) ≤
      Real.exp (-(L ^ 2))) :
    16 * (8 * ((m : ℝ) + 1)) ^ sl * ((n : ℝ) * Real.exp (-(1 * L ^ 4))) +
        (n : ℝ) * (Cp * (2 + 2 * β) ^ 2) *
          (((d : ℝ) + 1) / d * ((n : ℝ) * (2 * Real.exp (-(1 * L ^ 4)))) + Real.exp (-(L ^ 2))) ≤
      (1 + 80 * Cp) * (((n : ℝ) + 2) * Real.exp (-(L ^ 2))) := by
  set δ := Real.exp (-(L ^ 2))
  set e4 := Real.exp (-(1 * L ^ 4))
  have hδ0 : 0 < δ := Real.exp_pos _
  have he40 : 0 ≤ e4 := (Real.exp_pos _).le
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have he4' : e4 = Real.exp (-(L ^ 4)) := by simp only [e4, one_mul]
  have hne : (n : ℝ) * e4 ≤ δ := by nlinarith
  have hE1 : 16 * (8 * ((m : ℝ) + 1)) ^ sl * ((n : ℝ) * e4) ≤ δ := by
    have hpow := crude_pow_le hL4 hn hm hsl
    have h1 : (n : ℝ) * e4 ≤ ((n : ℝ) + 1) * Real.exp (-(L ^ 4)) := by
      rw [he4']; nlinarith [Real.exp_pos (-(L ^ 4))]
    have h2 : 0 ≤ (n : ℝ) * e4 := mul_nonneg hn0 he40
    have h3 : 16 * (8 * ((m : ℝ) + 1)) ^ sl ≤ 16 * Real.exp (2 * L ^ 2) := by linarith
    have h4 : 0 ≤ 16 * (8 * ((m : ℝ) + 1)) ^ sl := by positivity
    calc 16 * (8 * ((m : ℝ) + 1)) ^ sl * ((n : ℝ) * e4)
        ≤ 16 * Real.exp (2 * L ^ 2) * (((n : ℝ) + 1) * Real.exp (-(L ^ 4))) :=
          mul_le_mul h3 h1 h2 (by positivity)
      _ ≤ δ := hc
  have hbr : (2 + 2 * β) ^ 2 ≤ 16 := by nlinarith
  have hdd : ((d : ℝ) + 1) / d ≤ 2 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    rw [div_le_iff₀ (by linarith)]; linarith
  have h1 : ((d : ℝ) + 1) / d * ((n : ℝ) * (2 * e4)) ≤ 4 * δ := by
    have h0 : 0 ≤ (n : ℝ) * (2 * e4) := by positivity
    have := mul_le_mul_of_nonneg_right hdd h0
    nlinarith
  have h2 : Cp * (2 + 2 * β) ^ 2 ≤ 16 * Cp := by
    have := mul_le_mul_of_nonneg_left hbr hCp; linarith
  have h5 : 0 ≤ ((d : ℝ) + 1) / d * ((n : ℝ) * (2 * e4)) := by positivity
  have h6 : (n : ℝ) * (Cp * (2 + 2 * β) ^ 2) ≤ (n : ℝ) * (16 * Cp) :=
    mul_le_mul_of_nonneg_left h2 hn0
  have hE2 : (n : ℝ) * (Cp * (2 + 2 * β) ^ 2) *
      (((d : ℝ) + 1) / d * ((n : ℝ) * (2 * e4)) + δ) ≤ (n : ℝ) * (16 * Cp) * (5 * δ) :=
    mul_le_mul h6 (by linarith) (by positivity) (by positivity)
  have h7 : (n : ℝ) * (16 * Cp) * (5 * δ) ≤ 80 * Cp * (((n : ℝ) + 2) * δ) := by
    have : (n : ℝ) * δ ≤ ((n : ℝ) + 2) * δ := by nlinarith
    have := mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ 80 * Cp)
    nlinarith
  have h8 : δ ≤ ((n : ℝ) + 2) * δ := by nlinarith
  nlinarith

end Aux

/-- **(eq:join) with polynomial constants** (B3 S8.29, P-join): see the module docstring. -/
theorem join_poly (hd : 2 ≤ d) : ∃ (L₈ C : ℝ) (Cβ K : ℕ), 0 ≤ L₈ ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (P : PortNumbering G d), PortInj P →
    ∀ (Sst : Finset V) (m : ℕ) (ℓ : Fin m → ℕ) (σw : Fin m → Dart V d) (qw : Fin m → V)
      (ρ : Anova.PW (fun j => Word d (ℓ j))) (α Sp Vb β : ℝ) (sl : ℕ),
      0 < α → α ≤ 1 → (sysOf P Sst ℓ σw qw ρ).Trial α Sp sl Vb β → 0 ≤ Sp →
    ∀ (s₀ : HState V d) (q₀ : V), DirStart P Sst s₀ q₀ →
    ∀ (u y : V) (ι : Fin (d + 1)), DirStart P Sst ⟨Sst.erase u, y, ι⟩ u →
    ∀ (D₀ : Finset V), u ∈ D₀ → (∀ j, qw j ∈ D₀ ∪ (univ \ s₀.S)) →
      AccLe G d Sst (indS (D₀ ∪ (univ \ s₀.S))) (Vb + 93 * Sp) →
    ∀ (sbar : V → ℝ), (∀ z, 0 ≤ sbar z) →
      (∀ z ∈ Sst, ∑ j, ∑ ω, rhoS ρ j ω *
        (if z ∈ (sysOf P Sst ℓ σw qw ρ).Dw j ω then 1 else 0) ≤ sbar z) →
      (∀ z ∈ Sst, α * √(sbar z) ≤ 1) →
    ∀ (B : ℝ), (∀ x ∈ Sst, ∑ z, green (Geom.onSet G Sst) d x z * sbar z ≤ B) →
      2 * α * √B ≤ β →
    ∀ (L : ℝ), L₈ + Real.log ((Fintype.card V : ℝ) + 2) ≤ L →
      Geom.pathConst d * (1 + 2) * L ^ 5 + Geom.cmax d ≤ Sp →
      AccLe G d Sst (Geom.nbW G [y]) Sp →
      0 < β → β ≤ (L ^ Cβ)⁻¹ → (sl : ℝ) ≤ L → m ≤ 2 * (Fintype.card V + 2) →
    ∀ (σ : Sgn) (u0 : Lift.Asg (Supp ρ) → ℂ),
    ∑ p ∈ prefTree P s₀, Hist.mu P s₀ p.1 p.2 *
        nrm2 (rhoS ρ) sl (fun a =>
          lift (rhoS ρ) α sl σ (fun a' => (hcAngle G (lamC d)
            (((Join.resSet P s₀ D₀ p) \ Lift.Asg.U (sysOf P Sst ℓ σw qw ρ).Dw a').erase
              (Join.vx P s₀ p)) y : ℂ)) u0 a -
          lift (rhoS ρ) α sl σ (fun a' => (hcAngle G (lamC d)
            ((Join.resSet P s₀ D₀ p) \ Lift.Asg.U (sysOf P Sst ℓ σw qw ρ).Dw a') y : ℂ)) u0 a) ≤
      C * L ^ K * (gr G d Sst s₀.x y + ((Fintype.card V : ℝ) + 2) * Real.exp (-(L ^ 2))) *
        nrm2 (rhoS ρ) sl u0 := by
  obtain ⟨L₀, C8, Cβ, K8, hL₀1, hsm⟩ := small81_of_L hd
  have hCp : 0 ≤ CprCh d (Holo.Cch d hd) := CprCh_nonneg' hd
  set L₈ : ℝ := max (max L₀ 4) 16
  set C : ℝ := max C8 (1 + 80 * CprCh d (Holo.Cch d hd))
  refine ⟨L₈, C, Cβ, K8, by positivity, ?_⟩
  intro V _ _ G _ P hinj Sst m ℓ σw qw ρ α Sp Vb β sl hα hα1 hT hSp s₀ q₀ hs₀ u y ι hdir D₀ huD hq
    hDc sbar hs0 hcov hsmall B hB hαB L hL hthr hloc hβ0 hβ hsl hm σ u0
  set n := Fintype.card V with hn_def
  have hlog0 : 0 ≤ Real.log ((n : ℝ) + 2) := Real.log_nonneg (by
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg _; linarith)
  have hL8p : (16 : ℝ) ≤ L₈ := le_max_right _ _
  have hL8 : L₈ ≤ L := by linarith
  have hL0 : L₀ ≤ L := ((le_max_left _ _).trans (le_max_left _ _)).trans hL8
  have hL4 : 4 ≤ L := ((le_max_right _ _).trans (le_max_left _ _)).trans hL8
  have hL16 : 16 ≤ L := (le_max_right _ _).trans hL8
  have hL1 : 1 ≤ L := by linarith
  have hn : (n : ℝ) + 2 ≤ Real.exp L := by
    have := Real.exp_le_exp.mpr (show Real.log ((n : ℝ) + 2) ≤ L by linarith)
    rwa [Real.exp_log (by positivity)] at this
  have hLlog : 2 + Real.log ((n : ℝ) + 2) ≤ L := by linarith
  -- the mask parameter
  have hB0 : 0 ≤ B := by
    have hx : s₀.x ∈ Sst := by
      have := hs₀.1.1; rw [hs₀.2.2] at this; exact mem_of_mem_erase this
    exact (sum_nonneg fun z _ => mul_nonneg (green_nonneg _ _) (hs0 z)).trans (hB _ hx)
  set γJ := 2 * α * √B with hγJdef
  have hγJ0 : 0 ≤ γJ := by positivity
  have hγJ : 4 * α ^ 2 * B ≤ γJ ^ 2 := by
    rw [hγJdef, mul_pow, mul_pow, Real.sq_sqrt hB0]; nlinarith
  obtain ⟨a, ε0, γ, γ1, γ2, σ1, hε0, hε1, hS81, hP8⟩ :=
    hsm L hL0 n hn β γJ hβ0 hβ hγJ0 hαB
  have hεδ : ((n : ℝ) + 1) * Real.exp (-(1 * L ^ 4)) ≤ Real.exp (-(L ^ 2)) := by
    rw [one_mul]; exact epsw_le_delta (by linarith) hn
  have h := join_node P hd hinj hα hα1 sl hT hSp hs₀ hdir huD hq hDc sbar hs0 hcov hsmall hB hγJ
    hthr hloc hLlog zero_le_one hε0 hε1 hS81 hεδ σ u0
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (nrm2_nonneg (rhoS_pos ρ) sl u0))
  have hβ1 : β ≤ 1 := hβ.trans (inv_le_one_of_one_le₀ (one_le_pow₀ hL1))
  have herr := err_le hd hCp hL4 hn hm hsl hβ0.le hβ1 hεδ
    (exp_cut_le (C := 16) (by norm_num) (by linarith) (by linarith) hn)
  have hgr : 0 ≤ gr G d Sst s₀.x y := gr_nonneg G d Sst s₀.x y
  have hLK : 1 ≤ L ^ K8 := one_le_pow₀ hL1
  have hC8 : C8 ≤ C := le_max_left _ _
  have hC2 : 1 + 80 * CprCh d (Holo.Cch d hd) ≤ C := le_max_right _ _
  have hδn : 0 ≤ ((n : ℝ) + 2) * Real.exp (-(L ^ 2)) := by positivity
  have hA : P8C d hd β a (Real.exp (-(L ^ 2))) σ1 (Geom.b0 L)
      (1 + Geom.partCoeff d * Geom.Ppart d 1 L * L ^ 4 * (ε0⁻¹) ^ 3) * gr G d Sst s₀.x y ≤
      C * L ^ K8 * gr G d Sst s₀.x y :=
    mul_le_mul_of_nonneg_right (hP8.trans (mul_le_mul_of_nonneg_right hC8 (by positivity))) hgr
  have hB' : (1 + 80 * CprCh d (Holo.Cch d hd)) * (((n : ℝ) + 2) * Real.exp (-(L ^ 2))) ≤
      C * L ^ K8 * (((n : ℝ) + 2) * Real.exp (-(L ^ 2))) := by
    have h1 := mul_le_mul_of_nonneg_right hC2 hδn
    have hC0 : 0 ≤ C := le_trans (by positivity) hC2
    have h2 : C * (((n : ℝ) + 2) * Real.exp (-(L ^ 2))) ≤
        C * L ^ K8 * (((n : ℝ) + 2) * Real.exp (-(L ^ 2))) := by
      calc C * (((n : ℝ) + 2) * Real.exp (-(L ^ 2)))
          ≤ C * (L ^ K8 * (((n : ℝ) + 2) * Real.exp (-(L ^ 2)))) :=
            mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hδn hLK) hC0
        _ = C * L ^ K8 * (((n : ℝ) + 2) * Real.exp (-(L ^ 2))) := by ring
    linarith
  calc _ ≤ C * L ^ K8 * gr G d Sst s₀.x y +
        (1 + 80 * CprCh d (Holo.Cch d hd)) * (((n : ℝ) + 2) * Real.exp (-(L ^ 2))) := by
        exact add_le_add hA herr
    _ ≤ C * L ^ K8 * gr G d Sst s₀.x y + C * L ^ K8 * (((n : ℝ) + 2) * Real.exp (-(L ^ 2))) :=
        add_le_add le_rfl hB'
    _ = C * L ^ K8 * (gr G d Sst s₀.x y + ((n : ℝ) + 2) * Real.exp (-(L ^ 2))) := by ring

section Mono

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- `Lemma81Hyp` is monotone in its constants `CI`, `M`. -/
lemma lemma81Hyp_mono {Uf : Finset V → V → ℝ} {GoodI GoodW : List V → Prop} {Dc : Finset V}
    {y : V} {δ ε CI CI' M M' : ℝ} (h : Join.Lemma81Hyp G d Uf GoodI GoodW Dc y δ ε CI M)
    (hε : 0 ≤ ε) (hCI : CI ≤ CI') (hM : M ≤ M') :
    Join.Lemma81Hyp G d Uf GoodI GoodW Dc y δ ε CI' M' where
  individual X h1 h2 h3 E X' z hE j hj := by
    refine (h.individual X h1 h2 h3 E X' z hE j hj).trans ?_
    have := Join.resG_nonneg (G := G) (d := d) (univ \ Join.prior Dc E X' j) y (z j)
    exact mul_le_mul_of_nonneg_right hCI (by linarith)
  sharing X h1 h2 h3 E X' z hE J hJ := (h.sharing X h1 h2 h3 E X' z hE J hJ).trans hM

end Mono

/-- **Lemma 8.1 with polynomial constants** (B3 S8.11/S8.27, P-8.1): L9's `Lemma81Hyp` for the
concrete `Uf`, with `δ = e^{-L²}`, `ε = (n+1)e^{-L⁴}`, `C_I = C‖u‖²`, `M = C L^K ‖u‖²`, good words
with L3's partition at an inverse-polynomial `ε₀` (window `b₀(L)`). -/
theorem lemma81_poly (hd : 2 ≤ d) : ∃ (L₈ C : ℝ) (Cβ K : ℕ), 0 ≤ L₈ ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (P : PortNumbering G d), PortInj P →
    ∀ (Sst : Finset V) (m : ℕ) (ℓ : Fin m → ℕ) (σw : Fin m → Dart V d) (qw : Fin m → V)
      (ρ : Anova.PW (fun j => Word d (ℓ j))) (α Sp Vb β : ℝ) (sl : ℕ),
      0 < α → (sysOf P Sst ℓ σw qw ρ).Trial α Sp sl Vb β → 0 ≤ Sp →
    ∀ (st : HState V d) (u₀ : V), DirStart P Sst st u₀ →
    ∀ (Dc : Finset V), u₀ ∈ Dc → (∀ j, qw j ∈ Dc) → AccLe G d Sst (indS Dc) (Vb + 93 * Sp) →
    ∀ (sbar : V → ℝ), (∀ z, 0 ≤ sbar z) →
      (∀ z ∈ Sst, ∑ j, ∑ ω, rhoS ρ j ω *
        (if z ∈ (sysOf P Sst ℓ σw qw ρ).Dw j ω then 1 else 0) ≤ sbar z) →
      (∀ z ∈ Sst, α * √(sbar z) ≤ 1) →
    ∀ (B : ℝ), 0 ≤ B → (∀ x ∈ Sst, ∑ z, green (Geom.onSet G Sst) d x z * sbar z ≤ B) →
      2 * α * √B ≤ β →
    ∀ (L : ℝ), L₈ + Real.log ((Fintype.card V : ℝ) + 2) ≤ L →
      Geom.pathConst d * (1 + 2) * L ^ 5 + Geom.cmax d ≤ Sp →
      AccLe G d Sst (Geom.nbW G [st.x]) Sp → 0 < β → β ≤ (L ^ Cβ)⁻¹ →
    ∀ (σ : Sgn) (u : Lift.Asg (Supp ρ) → ℂ), ∃ ε0 : ℝ, 0 < ε0 ∧ ε0 ≤ 1 ∧
      Join.Lemma81Hyp G d (UfC P (sysOf P Sst ℓ σw qw ρ).Dw st (rhoS ρ) α sl σ u)
        (GoodIC G d Sst Sp)
        (GoodWC G d Sst Sp (Geom.b0 L)
          (1 + Geom.partCoeff d * Geom.Ppart d 1 L * L ^ 4 * (ε0⁻¹) ^ 3) ε0)
        Dc st.x (Real.exp (-(L ^ 2))) (((Fintype.card V : ℝ) + 1) * Real.exp (-(1 * L ^ 4)))
        (C * nrm2 (rhoS ρ) sl u) (C * L ^ K * nrm2 (rhoS ρ) sl u) := by
  obtain ⟨L₀, C8, Cβ, K8, hL₀1, hsm⟩ := small81_of_L hd
  have hCp : 0 ≤ CprCh d (Holo.Cch d hd) := CprCh_nonneg' hd
  set L₈ : ℝ := max L₀ 4
  set C : ℝ := max C8 (16 * CprCh d (Holo.Cch d hd))
  refine ⟨L₈, C, Cβ, K8, by positivity, ?_⟩
  intro V _ _ G _ P hinj Sst m ℓ σw qw ρ α Sp Vb β sl hα hT hSp st u₀ hdir Dc hu₀ hq hDc sbar hs0
    hcov hsmall B hB0 hB hαB L hL hthr hloc hβ0 hβ σ u
  set n := Fintype.card V
  have hlog0 : 0 ≤ Real.log ((n : ℝ) + 2) := Real.log_nonneg (by
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg _; linarith)
  have hL8p : (4 : ℝ) ≤ L₈ := le_max_right _ _
  have hL8 : L₈ ≤ L := by linarith
  have hL0 : L₀ ≤ L := (le_max_left _ _).trans hL8
  have hL4 : 4 ≤ L := (le_max_right _ _).trans hL8
  have hL1 : 1 ≤ L := by linarith
  have hn : (n : ℝ) + 2 ≤ Real.exp L := by
    have := Real.exp_le_exp.mpr (show Real.log ((n : ℝ) + 2) ≤ L by linarith)
    rwa [Real.exp_log (by positivity)] at this
  have hLlog : 2 + Real.log ((n : ℝ) + 2) ≤ L := by linarith
  set γJ := 2 * α * √B with hγJdef
  have hγJ0 : 0 ≤ γJ := by positivity
  have hγJ : 4 * α ^ 2 * B ≤ γJ ^ 2 := by
    rw [hγJdef, mul_pow, mul_pow, Real.sq_sqrt hB0]; nlinarith
  obtain ⟨a, ε0, γ, γ1, γ2, σ1, hε0, hε1, hS81, hP8⟩ := hsm L hL0 n hn β γJ hβ0 hβ hγJ0 hαB
  refine ⟨ε0, hε0, hε1, ?_⟩
  have hH := lemma81_concrete P hd hinj hα sl hT hSp hdir hu₀ hq hDc sbar hs0 hcov hsmall hB hγJ
    hthr hloc hLlog zero_le_one (b := Geom.b0 L)
    (K₀ := 1 + Geom.partCoeff d * Geom.Ppart d 1 L * L ^ 4 * (ε0⁻¹) ^ 3) hS81 σ u
  have hnu := nrm2_nonneg (rhoS_pos ρ) sl u
  have hβ1 : β ≤ 1 := hβ.trans (inv_le_one_of_one_le₀ (one_le_pow₀ hL1))
  refine lemma81Hyp_mono hH (by positivity) ?_ ?_
  · have hbr : (2 + 2 * β) ^ 2 ≤ 16 := by nlinarith
    have : CprCh d (Holo.Cch d hd) * (2 + 2 * β) ^ 2 ≤ C := by
      calc CprCh d (Holo.Cch d hd) * (2 + 2 * β) ^ 2 ≤ 16 * CprCh d (Holo.Cch d hd) := by
            nlinarith
        _ ≤ C := le_max_right _ _
    exact mul_le_mul_of_nonneg_right this hnu
  · have hLK : 1 ≤ L ^ K8 := one_le_pow₀ hL1
    have : C8 * L ^ K8 ≤ C * L ^ K8 :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    exact mul_le_mul_of_nonneg_right (hP8.trans this) hnu

end CriticalCounting.Walks.Prop31.Concrete8
