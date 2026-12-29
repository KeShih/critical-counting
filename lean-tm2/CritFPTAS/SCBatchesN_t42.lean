import CritFPTAS.SCBatchesStmts
import CritFPTAS.SCTransportFinal
import CritFPTAS.SCAngSSM

/-!
# SC-BATCHES node [T42] `t42`: proof (the frozen type `T42Stmt`)

Source: `proof/batches.md:118-124` (§4.2).
Inputs: [P4-CHARGE], (Q6) both cases, [J2], [J8], [J9]; root `SCTransportFinal`, `SCAngSSM`,
`SCPositiveBasic`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Finset

namespace CritFPTAS.SCBatches.N

open CritFPTAS.SCBatches

/-! ## Section 1: Log-MGF calculus, `zBat` / `sum_v`, and `sRow`/`Yrow` identities -/

section logE

variable {Ω : Type*} [Fintype Ω]

private lemma sum_mu_exp_pos' {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) (hμ1 : ∑ ω, μ ω = 1)
    (F : Ω → ℝ) : 0 < ∑ ω, μ ω * Real.exp (F ω) := by
  have h0 : ∀ ω ∈ (univ : Finset Ω), 0 ≤ μ ω * Real.exp (F ω) :=
    fun ω _ => mul_nonneg (hμ ω) (Real.exp_pos _).le
  rcases (Finset.sum_nonneg h0).lt_or_eq with h | h
  · exact h
  · exfalso
    have hz := (Finset.sum_eq_zero_iff_of_nonneg h0).1 h.symm
    have : ∑ ω, μ ω = 0 := Finset.sum_eq_zero fun ω hω => by
      rcases mul_eq_zero.1 (hz ω hω) with h' | h'
      · exact h'
      · exact absurd h' (Real.exp_pos _).ne'
    rw [hμ1] at this; exact one_ne_zero this

private lemma logMGF_mono_supp {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) (hμ1 : ∑ ω, μ ω = 1)
    {F F' : Ω → ℝ} (h : ∀ ω, 0 < μ ω → F ω ≤ F' ω) :
    Real.log (∑ ω, μ ω * Real.exp (F ω)) ≤ Real.log (∑ ω, μ ω * Real.exp (F' ω)) := by
  refine Real.log_le_log (sum_mu_exp_pos' hμ hμ1 F) (Finset.sum_le_sum fun ω _ => ?_)
  rcases (hμ ω).lt_or_eq with hp | hp
  · exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (h ω hp)) (hμ ω)
  · rw [← hp]; simp

private lemma logMGF_add_const {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) (hμ1 : ∑ ω, μ ω = 1) (a : ℝ)
    (F : Ω → ℝ) :
    Real.log (∑ ω, μ ω * Real.exp (a + F ω)) = a + Real.log (∑ ω, μ ω * Real.exp (F ω)) := by
  have e : ∑ ω, μ ω * Real.exp (a + F ω) = Real.exp a * ∑ ω, μ ω * Real.exp (F ω) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun ω _ => by rw [Real.exp_add]; ring
  rw [e, Real.log_mul (Real.exp_pos a).ne' (sum_mu_exp_pos' hμ hμ1 F).ne', Real.log_exp]

private lemma logMGF_add_half {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) (hμ1 : ∑ ω, μ ω = 1)
    (F F' : Ω → ℝ) :
    Real.log (∑ ω, μ ω * Real.exp (F ω + F' ω)) ≤
      (1 / 2) * Real.log (∑ ω, μ ω * Real.exp (2 * F ω)) +
        (1 / 2) * Real.log (∑ ω, μ ω * Real.exp (2 * F' ω)) := by
  have ha := sum_mu_exp_pos' hμ hμ1 (fun ω => 2 * F ω)
  have hb := sum_mu_exp_pos' hμ hμ1 (fun ω => 2 * F' ω)
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt univ (fun ω => Real.sqrt (μ ω) * Real.exp (F ω))
    (fun ω => Real.sqrt (μ ω) * Real.exp (F' ω))
  have e1 : ∀ ω, (Real.sqrt (μ ω) * Real.exp (F ω)) * (Real.sqrt (μ ω) * Real.exp (F' ω)) =
      μ ω * Real.exp (F ω + F' ω) := fun ω => by
    rw [Real.exp_add]
    have := Real.mul_self_sqrt (hμ ω)
    calc _ = (Real.sqrt (μ ω) * Real.sqrt (μ ω)) * (Real.exp (F ω) * Real.exp (F' ω)) := by ring
      _ = _ := by rw [this]
  have e2 : ∀ (G' : Ω → ℝ) (ω : Ω), (Real.sqrt (μ ω) * Real.exp (G' ω)) ^ 2 =
      μ ω * Real.exp (2 * G' ω) := fun G' ω => by
    rw [mul_pow, Real.sq_sqrt (hμ ω), ← Real.exp_nat_mul]; norm_num
  simp only [e1, e2] at hcs
  have hpos := sum_mu_exp_pos' hμ hμ1 (fun ω => F ω + F' ω)
  have hl := Real.log_le_log hpos hcs
  rw [Real.log_mul (Real.sqrt_pos.2 ha).ne' (Real.sqrt_pos.2 hb).ne', Real.log_sqrt ha.le,
    Real.log_sqrt hb.le] at hl
  linarith

private lemma logMGF_scale {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) (hμ1 : ∑ ω, μ ω = 1) {X : Ω → ℝ}
    (hX : ∀ ω, 0 ≤ X ω) {c c' : ℝ} (hcc : c ≤ c') :
    Real.log (∑ ω, μ ω * Real.exp (c * X ω)) ≤ Real.log (∑ ω, μ ω * Real.exp (c' * X ω)) :=
  logMGF_mono_supp hμ hμ1 fun ω _ => mul_le_mul_of_nonneg_right hcc (hX ω)

end logE

section basic_graph

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

private lemma sop_nonneg' (d : ℕ) {g : V → ℝ} (hg : ∀ y, 0 ≤ g y) (x : V) :
    0 ≤ SCTransport.Sop G d g x := by
  unfold SCTransport.Sop
  exact Finset.sum_nonneg fun l _ => mul_nonneg (by positivity)
    (Finset.sum_nonneg fun y _ => mul_nonneg (SCPos0.greenLen_nonneg G d l x y) (hg y))

private lemma V0cut_nonneg {d : ℕ} (hcut : ∀ y, 0 ≤ SCCutsPre.cutCharge G d y) (x : V) :
    0 ≤ SCTransport.V0 G d (SCCutsPre.cutCharge G d) x := by
  have hg : ∀ y, 0 ≤ SCPos0.posE G d y + (Fintype.card V : ℝ)⁻¹ + SCCutsPre.cutCharge G d y :=
    fun y => add_nonneg (add_nonneg (SCPos0.posE_nonneg G d y) (by positivity)) (hcut y)
  exact le_min zero_le_one (sop_nonneg' G d hg x)

private lemma Vc_nonneg' {d : ℕ} (hcut : ∀ y, 0 ≤ SCCutsPre.cutCharge G d y) {W : V → ℝ}
    (hW : ∀ z, 0 ≤ W z) (x : V) : 0 ≤ SCCutsPre.Vc G d W x := by
  unfold SCCutsPre.Vc SCTransport.Vfun
  exact le_min zero_le_one (add_nonneg (V0cut_nonneg G hcut x) (sop_nonneg' G d hW x))

private lemma thetaDy_antitone (d : ℕ) {K₁ K₂ : ℝ} (hK : K₁ ≤ K₂) (A : Finset V) :
    SCTransport.thetaDy G d K₂ A ≤ SCTransport.thetaDy G d K₁ A := by
  unfold SCTransport.thetaDy
  have hsum : ∀ K : ℝ, Summable (fun k : ℕ =>
      (1 / 2 : ℝ) ^ (k + 1) * ((SCTransport.Hset G d K ((1 / 2 : ℝ) ^ k) A).card : ℝ)) := by
    intro K
    refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_)
      ((summable_geometric_two.mul_left ((1 / 2 : ℝ) * (A.card : ℝ))))
    have hcard : ((SCTransport.Hset G d K ((1 / 2 : ℝ) ^ k) A).card : ℝ) ≤ A.card := by
      exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
    have : (1 / 2 : ℝ) ^ (k + 1) = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k := by ring
    rw [this]
    have hge : (1 / 2 : ℝ) * (A.card : ℝ) * (1 / 2 : ℝ) ^ k =
        (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k * (A.card : ℝ) := by ring
    rw [hge]
    exact mul_le_mul_of_nonneg_left hcard (by positivity)
  refine (hsum K₂).tsum_le_tsum (fun k => ?_) (hsum K₁)
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hsub : SCTransport.Hset G d K₂ ((1 / 2 : ℝ) ^ k) A ⊆
      SCTransport.Hset G d K₁ ((1 / 2 : ℝ) ^ k) A := by
    intro x hx
    rw [SCTransport.Hset, Finset.mem_filter] at hx ⊢
    exact ⟨hx.1, lt_of_le_of_lt hK hx.2⟩
  exact_mod_cast Finset.card_le_card hsub

private lemma zL_nonneg {d : ℕ} (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1)
    (hcut : ∀ y, 0 ≤ SCCutsPre.cutCharge G d y) (Kth : ℝ) (Pth : List V) :
    0 ≤ SCLarge.zL G d Kth (SCCutsPre.cutCharge G d) Pth := by
  obtain ⟨_, _, _, HN⟩ := SCPathCount.n1a hd
  have e1 := (HN V G hdeg).1 Pth
  have e2 : 0 ≤ SCTransport.thetaDy G d Kth (SCTransport.setA G Pth) :=
    tsum_nonneg fun k => by positivity
  have e3 : 0 ≤ ∑ z ∈ SCTransport.setA G Pth, SCTransport.V0 G d (SCCutsPre.cutCharge G d) z :=
    Finset.sum_nonneg fun z _ => V0cut_nonneg G hcut z
  unfold SCLarge.zL
  linarith

private lemma hFix_nonneg (d : ℕ) (c0 : ℝ) (Cj : ℕ) (h : V → ℝ) (v : V) :
    0 ≤ SCTransportB.hFix G d c0 Cj h v := by
  unfold SCTransportB.hFix
  exact Finset.sum_nonneg fun z _ => mul_nonneg
    (div_nonneg (SCPos0.posE_nonneg G d z) (by positivity))
    (Finset.sum_nonneg fun j _ => SCPos0.greenLen_nonneg G d j v z)

private lemma zTB1_le_zBat {d : ℕ} (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1)
    (hcut : ∀ y, 0 ≤ SCCutsPre.cutCharge G d y) (Kth c0 : ℝ) (Cj : ℕ) (Pth : List V) :
    SCTransportB.zTB1 G d (max 1 Kth) (SCCutsPre.cutCharge G d) Pth ≤
      zBat G d Kth c0 Cj Pth := by
  have hth := thetaDy_antitone G d (le_max_right 1 Kth) (SCTransport.setA G Pth)
  have hzL := zL_nonneg G hd hdeg hcut Kth Pth
  have hhf : 0 ≤ ∑ v ∈ SCTransport.setA G Pth,
      SCTransportB.hFix G d c0 Cj (SCCutsPre.cutCharge G d) v :=
    Finset.sum_nonneg fun v _ => hFix_nonneg G d c0 Cj _ v
  unfold zBat SCTransportB.zTB2 SCTransportB.zTB1
  linarith

private lemma zTB2_le_zBat {d : ℕ} (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1)
    (hcut : ∀ y, 0 ≤ SCCutsPre.cutCharge G d y) (Kth c0 : ℝ) (Cj : ℕ) (Pth : List V) :
    SCTransportB.zTB2 G d Kth c0 Cj (SCCutsPre.cutCharge G d) Pth ≤
      zBat G d Kth c0 Cj Pth := by
  unfold zBat
  linarith [zL_nonneg G hd hdeg hcut Kth Pth]

private lemma zBat_nonneg {d : ℕ} (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1)
    (hcut : ∀ y, 0 ≤ SCCutsPre.cutCharge G d y) (Kth c0 : ℝ) (Cj : ℕ) (Pth : List V) :
    0 ≤ zBat G d Kth c0 Cj Pth := by
  have h1 : 0 ≤ SCTransportB.zTB1 G d (max 1 Kth) (SCCutsPre.cutCharge G d) Pth := by
    unfold SCTransportB.zTB1
    have e2 : 0 ≤ SCTransport.thetaDy G d (max 1 Kth) (SCTransport.setA G Pth) :=
      tsum_nonneg fun k => by positivity
    have e3 : 0 ≤ ∑ z ∈ SCTransport.setA G Pth, SCTransport.V0 G d (SCCutsPre.cutCharge G d) z :=
      Finset.sum_nonneg fun z _ => V0cut_nonneg G hcut z
    linarith
  exact h1.trans (zTB1_le_zBat G hd hdeg hcut Kth c0 Cj Pth)

private lemma sum_Vc_le {d : ℕ} (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1)
    (hcut : ∀ y, 0 ≤ SCCutsPre.cutCharge G d y) {Cs : ℝ} (hCs : 0 ≤ Cs)
    (HS : ∀ W : V → ℝ, (∀ y, 0 ≤ W y) → ∑ x, SCTransport.Sop G d W x ≤ Cs * ∑ x, W x)
    (Pth : List V) (W : V → ℝ) (hW : ∀ z, 0 ≤ W z) (Kth c0 : ℝ) (Cj mult : ℕ)
    {ι : Type} [Fintype ι] [DecidableEq ι] (x : ι → V)
    (hxA : ∀ i, x i ∈ SCTransport.setA G Pth)
    (hmult : ∀ z, (univ.filter (fun i => x i = z)).card ≤ mult) :
    ∑ i, SCCutsPre.Vc G d W (x i) ≤
      (mult : ℝ) * (1 + Cs) * (zBat G d Kth c0 Cj Pth + ∑ z, W z) := by
  set A := SCTransport.setA G Pth with hA
  have hVnn := fun z => Vc_nonneg' G hcut hW z
  have h1 : ∑ i, SCCutsPre.Vc G d W (x i) ≤ (mult : ℝ) * ∑ z ∈ A, SCCutsPre.Vc G d W z := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := univ) (t := A) (g := x) (fun i _ => hxA i),
      Finset.mul_sum]
    refine Finset.sum_le_sum fun z _ => ?_
    have e : ∑ i ∈ univ.filter (fun i => x i = z), SCCutsPre.Vc G d W (x i) =
        ((univ.filter (fun i => x i = z)).card : ℝ) * SCCutsPre.Vc G d W z := by
      rw [Finset.sum_congr rfl (fun i hi => by rw [(Finset.mem_filter.1 hi).2])]
      simp
    rw [e]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hmult z) (hVnn z)
  have h2 : ∑ z ∈ A, SCCutsPre.Vc G d W z ≤
      ∑ z ∈ A, SCTransport.V0 G d (SCCutsPre.cutCharge G d) z + Cs * ∑ z, W z := by
    have hle : ∀ z, SCCutsPre.Vc G d W z ≤
        SCTransport.V0 G d (SCCutsPre.cutCharge G d) z + SCTransport.Sop G d W z := fun z => by
      unfold SCCutsPre.Vc SCTransport.Vfun; exact min_le_right _ _
    have hsop : ∑ z ∈ A, SCTransport.Sop G d W z ≤ ∑ z, SCTransport.Sop G d W z :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun z _ _ => sop_nonneg' G d hW z)
    have hS := HS W hW
    calc ∑ z ∈ A, SCCutsPre.Vc G d W z
        ≤ ∑ z ∈ A, (SCTransport.V0 G d (SCCutsPre.cutCharge G d) z + SCTransport.Sop G d W z) :=
          Finset.sum_le_sum fun z _ => hle z
      _ = ∑ z ∈ A, SCTransport.V0 G d (SCCutsPre.cutCharge G d) z +
            ∑ z ∈ A, SCTransport.Sop G d W z := Finset.sum_add_distrib
      _ ≤ _ := by linarith
  have h3 : ∑ z ∈ A, SCTransport.V0 G d (SCCutsPre.cutCharge G d) z ≤ zBat G d Kth c0 Cj Pth := by
    have h1' : ∑ z ∈ A, SCTransport.V0 G d (SCCutsPre.cutCharge G d) z ≤
        SCTransportB.zTB1 G d (max 1 Kth) (SCCutsPre.cutCharge G d) Pth := by
      unfold SCTransportB.zTB1
      have e2 : 0 ≤ SCTransport.thetaDy G d (max 1 Kth) (SCTransport.setA G Pth) :=
        tsum_nonneg fun k => by positivity
      rw [← hA]; linarith
    exact h1'.trans (zTB1_le_zBat G hd hdeg hcut Kth c0 Cj Pth)
  have hW0 : 0 ≤ ∑ z, W z := Finset.sum_nonneg fun z _ => hW z
  have hZ0 := zBat_nonneg G hd hdeg hcut Kth c0 Cj Pth
  have hm : (0 : ℝ) ≤ mult := Nat.cast_nonneg _
  calc ∑ i, SCCutsPre.Vc G d W (x i) ≤ (mult : ℝ) * ∑ z ∈ A, SCCutsPre.Vc G d W z := h1
    _ ≤ (mult : ℝ) * (zBat G d Kth c0 Cj Pth + Cs * ∑ z, W z) :=
        mul_le_mul_of_nonneg_left (by linarith) hm
    _ ≤ (mult : ℝ) * (1 + Cs) * (zBat G d Kth c0 Cj Pth + ∑ z, W z) := by
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ hm
        nlinarith

private lemma greenLen_eq_sum_pl (d k : ℕ) (x y : V) :
    Walks.greenLen G d k x y =
      ∑ _γ ∈ (Walks.pl G x y).filter (fun γ => γ.length = k + 1), ((d : ℝ)⁻¹) ^ k := by
  unfold Walks.greenLen
  rw [Finset.sum_filter,
    Walks.sum_path_eq_sum_live G (fun n => if n = k then ((d : ℝ)⁻¹) ^ n else 0) x y]
  change ∑ γ ∈ Walks.pl G x y, (if γ.length - 1 = k then ((d : ℝ)⁻¹) ^ (γ.length - 1) else 0) = _
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun γ hγ => ?_
  have hne : γ ≠ [] := Walks.ne_nil_of_head (Walks.mem_pl.1 hγ).1
  have hpos : 1 ≤ γ.length := List.length_pos_iff.2 hne
  by_cases hk : γ.length = k + 1
  · rw [if_pos (by omega), if_pos hk, show γ.length - 1 = k by omega]
  · rw [if_neg (by omega), if_neg hk]

private lemma hcMean_lt_one {lam : V → ℝ} (hlam : ∀ v, 0 ≤ lam v) (a : V) :
    SCPositive.hcMean G lam a < 1 := by
  let σ0 : V → Bool := fun _ => false
  have hocc0 : SCProb.occSet σ0 = ∅ := by
    ext v; simp [SCProb.occSet, σ0]
  have hw0 : SCProb.hcWeight G lam σ0 = 1 := by
    unfold SCProb.hcWeight
    rw [hocc0, if_pos (by intro u hu; simp at hu)]
    simp
  have hwnn : ∀ σ, 0 ≤ SCProb.hcWeight G lam σ := fun σ => by
    unfold SCProb.hcWeight
    split_ifs
    · exact Finset.prod_nonneg fun v _ => hlam v
    · exact le_rfl
  have hZpos : 0 < ∑ σ, SCProb.hcWeight G lam σ := by
    calc (0 : ℝ) < 1 := zero_lt_one
      _ = SCProb.hcWeight G lam σ0 := hw0.symm
      _ ≤ ∑ σ, SCProb.hcWeight G lam σ :=
        Finset.single_le_sum (fun σ _ => hwnn σ) (Finset.mem_univ σ0)
  have hmu0 : 0 < SCProb.hcMu G lam σ0 := by
    unfold SCProb.hcMu
    rw [hw0]
    exact div_pos one_pos hZpos
  have hmu_nn := SCPositive.hcMu_nonneg G hlam
  have hmu_sum := SCPositive.hcMu_sum_one G hlam
  unfold SCPositive.hcMean SCPositive.expect
  have hlt : ∑ σ, SCProb.hcMu G lam σ * SCPositive.spinR σ a <
      ∑ σ, SCProb.hcMu G lam σ * 1 := by
    refine Finset.sum_lt_sum (fun σ _ => mul_le_mul_of_nonneg_left
      (SCPositive.spinR_le_one σ a) (hmu_nn σ)) ?_
    refine ⟨σ0, Finset.mem_univ _, ?_⟩
    simp [SCPositive.spinR, σ0, hmu0]
  simpa [hmu_sum] using hlt

private lemma sRow_bounds {lam : V → ℝ} (hlam : ∀ v, 0 ≤ lam v) {a z : V} (hadj : G.Adj a z) :
    0 ≤ SCCutsPre.sRow (SCProb.hcMu G lam) a z ∧ SCCutsPre.sRow (SCProb.hcMu G lam) a z ≤ 1 := by
  have hlt := hcMean_lt_one G hlam a
  have hden : 0 < 1 - SCPositive.hcMean G lam a := by linarith
  have hnum0 : 0 ≤ SCPositive.hcMean G lam z := SCPositive.hcMean_nonneg G hlam z
  have hmu_nn := SCPositive.hcMu_nonneg G hlam
  have hmu_sum := SCPositive.hcMu_sum_one G hlam
  have hsum_le : SCPositive.hcMean G lam a + SCPositive.hcMean G lam z ≤ 1 := by
    unfold SCPositive.hcMean SCPositive.expect
    rw [← Finset.sum_add_distrib]
    calc ∑ σ, (SCProb.hcMu G lam σ * SCPositive.spinR σ a +
            SCProb.hcMu G lam σ * SCPositive.spinR σ z)
        ≤ ∑ σ, SCProb.hcMu G lam σ * 1 := by
          refine Finset.sum_le_sum fun σ _ => ?_
          by_cases hpos : 0 < SCProb.hcMu G lam σ
          · have hind : IsIndep G (SCProb.occSet σ) := by
              by_contra hni
              unfold SCProb.hcMu SCProb.hcWeight at hpos
              rw [if_neg hni, zero_div] at hpos
              exact lt_irrefl 0 hpos
            have hnotboth : ¬ (σ a = true ∧ σ z = true) := by
              rintro ⟨ha, hz⟩
              have ha' : a ∈ SCProb.occSet σ := by simp [SCProb.occSet, ha]
              have hz' : z ∈ SCProb.occSet σ := by simp [SCProb.occSet, hz]
              exact hind a ha' z hz' hadj
            have hle1 : SCPositive.spinR σ a + SCPositive.spinR σ z ≤ 1 := by
              unfold SCPositive.spinR
              cases h1 : σ a <;> cases h2 : σ z
              · norm_num
              · norm_num
              · norm_num
              · exact absurd ⟨h1, h2⟩ hnotboth
            nlinarith [hmu_nn σ]
          · have h0 : SCProb.hcMu G lam σ = 0 := le_antisymm (not_lt.1 hpos) (hmu_nn σ)
            simp [h0]
      _ = 1 := by simp [hmu_sum]
  change 0 ≤ SCPositive.hcMean G lam z / (1 - SCPositive.hcMean G lam a) ∧
    SCPositive.hcMean G lam z / (1 - SCPositive.hcMean G lam a) ≤ 1
  exact ⟨div_nonneg hnum0 hden.le, (div_le_one hden).2 (by linarith)⟩

private lemma abs_Yrow_le_one {lam : V → ℝ} (hlam : ∀ v, 0 ≤ lam v) {a z : V} (hadj : G.Adj a z)
    (σ : V → Bool) : |SCCutsPre.Yrow (SCProb.hcMu G lam) a z σ| ≤ 1 := by
  obtain ⟨hs0, hs1⟩ := sRow_bounds G hlam hadj
  have ha0 : 0 ≤ SCCutsPre.occB a σ := SCPositive.spinR_nonneg σ a
  have ha1 : SCCutsPre.occB a σ ≤ 1 := SCPositive.spinR_le_one σ a
  have hz0 : 0 ≤ SCCutsPre.occB z σ := SCPositive.spinR_nonneg σ z
  have hz1 : SCCutsPre.occB z σ ≤ 1 := SCPositive.spinR_le_one σ z
  unfold SCCutsPre.Yrow
  rw [abs_le]
  constructor <;> nlinarith

private lemma Yrow_eq_centSpin {lam : V → ℝ} (hlam : ∀ v, 0 ≤ lam v) (a z : V) (σ : V → Bool) :
    SCCutsPre.Yrow (SCProb.hcMu G lam) a z σ =
      -SCPositive.centSpin G lam σ z -
        SCCutsPre.sRow (SCProb.hcMu G lam) a z * SCPositive.centSpin G lam σ a := by
  have hden : 1 - SCPositive.hcMean G lam a ≠ 0 := by linarith [hcMean_lt_one G hlam a]
  unfold SCCutsPre.Yrow SCCutsPre.sRow SCPositive.centSpin
  change SCPositive.hcMean G lam z / (1 - SCPositive.hcMean G lam a) * (1 - SCPositive.spinR σ a) -
      SCPositive.spinR σ z =
    -(SCPositive.spinR σ z - SCPositive.hcMean G lam z) -
      SCPositive.hcMean G lam z / (1 - SCPositive.hcMean G lam a) *
        (SCPositive.spinR σ a - SCPositive.hcMean G lam a)
  field_simp [hden]
  ring

end basic_graph

/-! ## Section 2: `lenSet`, `parSet`, `blkStart`, `kStart`, `batches`, `batAt`, `batOf` -/

private lemma lenSet_mem_props {c0 : ℝ} {R M : ℕ} (hc0 : 0 < c0) (hc0h : c0 ≤ 1 / 2)
    (hR : 2 ≤ R) (hM : M ∈ lenSet c0 R) :
    Even M ∧ 5 * (R : ℝ) / c0 ≤ (M : ℝ) ∧ (M : ℝ) ≤ 10 * (R : ℝ) / c0 ∧
      2 ≤ M ∧ 1 ≤ nbIn R M ∧ nbIn R M < nbMax c0 := by
  rw [lenSet, Finset.mem_filter, Finset.mem_Icc] at hM
  obtain ⟨⟨hlo, hhi⟩, heven⟩ := hM
  have hRpos : (0 : ℝ) < R := by exact_mod_cast (by omega : 0 < R)
  have hloR : 5 * (R : ℝ) / c0 ≤ (M : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hlo)
  have hhiR : (M : ℝ) ≤ 10 * (R : ℝ) / c0 :=
    (by exact_mod_cast hhi : (M : ℝ) ≤ ⌊10 * (R : ℝ) / c0⌋₊).trans
      (Nat.floor_le (by positivity))
  have hM20 : (20 : ℝ) ≤ (M : ℝ) := by
    have hR2 : (2 : ℝ) ≤ R := by exact_mod_cast hR
    have : 20 * c0 ≤ 5 * (R : ℝ) := by nlinarith
    have : (20 : ℝ) ≤ 5 * (R : ℝ) / c0 := (le_div_iff₀ hc0).2 this
    linarith
  have hM2 : 2 ≤ M := by
    have : (2 : ℝ) ≤ (M : ℝ) := by linarith
    exact_mod_cast this
  have hnb1 : 1 ≤ nbIn R M := by
    unfold nbIn
    exact (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
  have hnb_lt : nbIn R M < nbMax c0 := by
    unfold nbIn nbMax
    have h1 : (M : ℝ) ≤ (⌈10 / c0⌉₊ : ℝ) * (R : ℝ) := by
      have hceil : 10 / c0 ≤ (⌈10 / c0⌉₊ : ℝ) := Nat.le_ceil _
      calc (M : ℝ) ≤ 10 * (R : ℝ) / c0 := hhiR
        _ = (10 / c0) * (R : ℝ) := by ring
        _ ≤ (⌈10 / c0⌉₊ : ℝ) * (R : ℝ) := mul_le_mul_of_nonneg_right hceil hRpos.le
    have hMle : M ≤ ⌈10 / c0⌉₊ * R := by exact_mod_cast h1
    have hmul : (⌈10 / c0⌉₊ + 1) * R = ⌈10 / c0⌉₊ * R + R := by ring
    exact (Nat.div_lt_iff_lt_mul (by omega)).2 (by omega)
  exact ⟨heven, hloR, hhiR, hM2, hnb1, hnb_lt⟩

private lemma lenSet_card_ge {c0 : ℝ} {R : ℕ} (hc0 : 0 < c0) (hc0h : c0 ≤ 1 / 2) (hR : 2 ≤ R) :
    2 * (R : ℝ) / c0 ≤ ((lenSet c0 R).card : ℝ) := by
  set a := ⌈5 * (R : ℝ) / c0⌉₊
  set b := ⌊10 * (R : ℝ) / c0⌋₊
  have hR2 : (2 : ℝ) ≤ R := by exact_mod_cast hR
  have hRc : (4 : ℝ) ≤ (R : ℝ) / c0 := (le_div_iff₀ hc0).2 (by nlinarith)
  have ha_lt : (a : ℝ) < 5 * (R : ℝ) / c0 + 1 := Nat.ceil_lt_add_one (by positivity)
  have hb_gt : 10 * (R : ℝ) / c0 - 1 < (b : ℝ) := by
    have := Nat.lt_floor_add_one (10 * (R : ℝ) / c0)
    linarith
  have hsub : (Icc ((a + 1) / 2) (b / 2)).image (fun m => 2 * m) ⊆ lenSet c0 R := by
    intro n hn
    rw [Finset.mem_image] at hn
    obtain ⟨m, hm, rfl⟩ := hn
    rw [Finset.mem_Icc] at hm
    rw [lenSet, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨by omega, by omega⟩, ⟨m, by omega⟩⟩
  have hcard_img : ((Icc ((a + 1) / 2) (b / 2)).image (fun m => 2 * m)).card =
      (Icc ((a + 1) / 2) (b / 2)).card :=
    Finset.card_image_of_injective _ (fun x y h => by omega)
  have hle : (Icc ((a + 1) / 2) (b / 2)).card ≤ (lenSet c0 R).card := by
    rw [← hcard_img]; exact Finset.card_le_card hsub
  rw [Nat.card_Icc] at hle
  have h5 : 5 * (R : ℝ) / c0 = 5 * ((R : ℝ) / c0) := by ring
  have h10 : 10 * (R : ℝ) / c0 = 10 * ((R : ℝ) / c0) := by ring
  have h2R : 2 * (R : ℝ) / c0 = 2 * ((R : ℝ) / c0) := by ring
  have hab : (a + 1) / 2 ≤ b / 2 + 1 := by
    have : (a : ℝ) < (b : ℝ) := by linarith
    have : a < b := by exact_mod_cast this
    omega
  have hcard_real : ((b / 2 + 1 - (a + 1) / 2 : ℕ) : ℝ) ≤ ((lenSet c0 R).card : ℝ) := by
    exact_mod_cast hle
  have h2a : (2 : ℝ) * (((a + 1) / 2 : ℕ) : ℝ) ≤ (a : ℝ) + 1 := by
    have : 2 * ((a + 1) / 2) ≤ a + 1 := by omega
    exact_mod_cast this
  have h2b : (b : ℝ) - 1 ≤ (2 : ℝ) * ((b / 2 : ℕ) : ℝ) := by
    have : b ≤ 2 * (b / 2) + 1 := by omega
    have h' : (b : ℝ) ≤ (2 : ℝ) * ((b / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast this
    linarith
  have hcast : ((b / 2 + 1 - (a + 1) / 2 : ℕ) : ℝ) =
      ((b / 2 : ℕ) : ℝ) + 1 - (((a + 1) / 2 : ℕ) : ℝ) := by
    rw [Nat.cast_sub hab, Nat.cast_add, Nat.cast_one]
  rw [hcast] at hcard_real
  linarith

private lemma lenSet_nonempty {c0 : ℝ} {R : ℕ} (hc0 : 0 < c0) (hc0h : c0 ≤ 1 / 2) (hR : 2 ≤ R) :
    (lenSet c0 R).Nonempty := by
  have h := lenSet_card_ge hc0 hc0h hR
  have hpos : (0 : ℝ) < ((lenSet c0 R).card : ℝ) := lt_of_lt_of_le (by positivity) h
  have : 0 < (lenSet c0 R).card := by exact_mod_cast hpos
  exact Finset.card_pos.1 this

private lemma depSet_nonempty (R : ℕ) : (depSet R).Nonempty :=
  ⟨2 * R, Finset.mem_Icc.2 ⟨le_rfl, by omega⟩⟩

private lemma parSet_nonempty {c0 : ℝ} {K R : ℕ} (hc0 : 0 < c0) (hc0h : c0 ≤ 1 / 2) (hR : 2 ≤ R) :
    (parSet c0 K R).Nonempty := by
  unfold parSet
  refine Finset.Nonempty.product ?_ ?_
  · exact Fintype.piFinset_nonempty.2 fun _ => lenSet_nonempty hc0 hc0h hR
  · exact Fintype.piFinset_nonempty.2 fun _ =>
      Fintype.piFinset_nonempty.2 fun _ => depSet_nonempty R

/-- First batch index of block `h` (number of batches in blocks `< h`). -/
private def kStart {K NB : ℕ} (R : ℕ) (θ : RPar K NB) (h : ℕ) : ℕ :=
  ∑ h' : Fin K, if (h' : ℕ) < h then nbIn R (θ.1 h') else 0

private lemma kStart_zero {K NB : ℕ} (R : ℕ) (θ : RPar K NB) : kStart R θ 0 = 0 := by
  unfold kStart; simp

private lemma kStart_succ {K NB : ℕ} (R : ℕ) (θ : RPar K NB) (h : Fin K) :
    kStart R θ (h.1 + 1) = kStart R θ h.1 + nbIn R (θ.1 h) := by
  unfold kStart
  have h1 : ∀ h' : Fin K,
      (if h'.1 < h.1 + 1 then nbIn R (θ.1 h') else 0) =
        (if h'.1 < h.1 then nbIn R (θ.1 h') else 0) + (if h' = h then nbIn R (θ.1 h') else 0) := by
    intro h'
    by_cases heq : h' = h
    · subst heq; simp
    · have hne : h'.1 ≠ h.1 := fun hc => heq (Fin.ext hc)
      by_cases hlt : h'.1 < h.1
      · simp [hlt, show h'.1 < h.1 + 1 by omega, heq]
      · simp [hlt, show ¬ h'.1 < h.1 + 1 by omega, heq]
  simp only [h1, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private lemma blkStart_zero {K NB : ℕ} (θ : RPar K NB) : blkStart θ 0 = 0 := by
  unfold blkStart; simp

private lemma blkStart_succ {K NB : ℕ} (θ : RPar K NB) (h : Fin K) :
    blkStart θ (h.1 + 1) = blkStart θ h.1 + θ.1 h := by
  unfold blkStart
  have h1 : ∀ h' : Fin K,
      (if h'.1 < h.1 + 1 then θ.1 h' else 0) =
        (if h'.1 < h.1 then θ.1 h' else 0) + (if h' = h then θ.1 h' else 0) := by
    intro h'
    by_cases heq : h' = h
    · subst heq; simp
    · have hne : h'.1 ≠ h.1 := fun hc => heq (Fin.ext hc)
      by_cases hlt : h'.1 < h.1
      · simp [hlt, show h'.1 < h.1 + 1 by omega, heq]
      · simp [hlt, show ¬ h'.1 < h.1 + 1 by omega, heq]
  simp only [h1, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private lemma blkStart_mono {K NB : ℕ} (θ : RPar K NB) {h₁ h₂ : ℕ} (h : h₁ ≤ h₂) :
    blkStart θ h₁ ≤ blkStart θ h₂ := by
  unfold blkStart
  refine Finset.sum_le_sum fun h' _ => ?_
  split_ifs <;> omega

private lemma blkStart_le_Bc {c0 : ℝ} {K R : ℕ} (hc0 : 0 < c0) (hc0h : c0 ≤ 1 / 2)
    (hR : 2 ≤ R) {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R) (h : ℕ) :
    blkStart θ h ≤ Bc c0 K * R := by
  have hle : blkStart θ h ≤ ∑ h' : Fin K, θ.1 h' := by
    unfold blkStart
    exact Finset.sum_le_sum fun h' _ => by split_ifs <;> omega
  have hRpos : (0 : ℝ) ≤ R := Nat.cast_nonneg R
  have hsumR : (∑ h' : Fin K, (θ.1 h' : ℝ)) ≤ (Bc c0 K : ℝ) * (R : ℝ) := by
    calc ∑ h' : Fin K, (θ.1 h' : ℝ)
        ≤ ∑ _h' : Fin K, (10 * (R : ℝ) / c0) := by
          refine Finset.sum_le_sum fun h' _ => ?_
          have hmem : θ.1 h' ∈ lenSet c0 R :=
            (Fintype.mem_piFinset.1 (Finset.mem_product.1 hθ).1) h'
          exact (lenSet_mem_props hc0 hc0h hR hmem).2.2.1
      _ = (K : ℝ) * (10 * (R : ℝ) / c0) := by simp
      _ = (10 * (K : ℝ) / c0) * (R : ℝ) := by ring
      _ ≤ (11 * (K : ℝ) / c0) * (R : ℝ) := by
          refine mul_le_mul_of_nonneg_right ?_ hRpos
          have : (0 : ℝ) ≤ (K : ℝ) / c0 := by positivity
          rw [mul_div_assoc, mul_div_assoc]
          linarith
      _ ≤ (⌈11 * (K : ℝ) / c0⌉₊ : ℝ) * (R : ℝ) :=
          mul_le_mul_of_nonneg_right (Nat.le_ceil _) hRpos
      _ ≤ (Bc c0 K : ℝ) * (R : ℝ) := by
          unfold Bc
          push_cast
          nlinarith
  have hsum : ∑ h' : Fin K, θ.1 h' ≤ Bc c0 K * R := by
    have hsumR' : ((∑ h' : Fin K, θ.1 h' : ℕ) : ℝ) ≤ ((Bc c0 K * R : ℕ) : ℝ) := by
      push_cast; exact hsumR
    exact_mod_cast hsumR'
  exact hle.trans hsum

/-- Consecutive non-empty batches tiling `[a, b)`. -/
private def Contig (a b : ℕ) : List Bat → Prop
  | [] => a = b
  | B :: L => B.start = a ∧ 1 ≤ B.len ∧ Contig (B.start + B.len) b L

private lemma Contig.append {a b c : ℕ} {L₁ L₂ : List Bat}
    (h1 : Contig a b L₁) (h2 : Contig b c L₂) : Contig a c (L₁ ++ L₂) := by
  induction L₁ generalizing a with
  | nil => simp only [Contig] at h1; simpa [h1] using h2
  | cons B L ih => exact ⟨h1.1, h1.2.1, ih h1.2.2⟩

private lemma Contig.head_start {a b : ℕ} {L : List Bat} (h : Contig a b L) (hne : 0 < L.length) :
    L[0].start = a := by
  cases L with
  | nil => simp at hne
  | cons B L' => exact h.1

private lemma Contig.len_pos {a b : ℕ} {L : List Bat} (h : Contig a b L) :
    ∀ i (hi : i < L.length), 1 ≤ L[i].len := by
  induction L generalizing a with
  | nil => intro i hi; simp at hi
  | cons B L' ih =>
    intro i hi
    cases i with
    | zero => exact h.2.1
    | succ i' => exact ih h.2.2 i' (by simpa using hi)

private lemma Contig.step {a b : ℕ} {L : List Bat} (h : Contig a b L) :
    ∀ i (hi : i + 1 < L.length), L[i].start + L[i].len = L[i + 1].start := by
  induction L generalizing a with
  | nil => intro i hi; simp at hi
  | cons B L' ih =>
    intro i hi
    cases i with
    | zero =>
      have hne : 0 < L'.length := by simpa using hi
      simpa using (h.2.2.head_start hne).symm
    | succ i' => exact ih h.2.2 i' (by simpa using hi)

private lemma Contig.last_end {a b : ℕ} {L : List Bat} (h : Contig a b L) (hne : 0 < L.length) :
    L[L.length - 1].start + L[L.length - 1].len = b := by
  induction L generalizing a with
  | nil => simp at hne
  | cons B L' ih =>
    cases L' with
    | nil => simpa [Contig] using h.2.2
    | cons B' L'' => exact ih h.2.2 (by simp)

private lemma Contig.mono_start {a b : ℕ} {L : List Bat} (h : Contig a b L) :
    ∀ {i j : ℕ} (hi : i < L.length) (hj : j < L.length), i ≤ j → L[i].start ≤ L[j].start := by
  intro i j hi hj hij
  induction j with
  | zero =>
    have : i = 0 := by omega
    subst this; exact le_rfl
  | succ j' ih =>
    rcases hij.eq_or_lt with rfl | hlt
    · exact le_rfl
    · have hj' : j' < L.length := by omega
      have hstep := h.step j' hj
      have := ih hj' (by omega)
      omega

private lemma Contig.add_len_le_start {a b : ℕ} {L : List Bat} (h : Contig a b L)
    {i j : ℕ} (hi : i < L.length) (hj : j < L.length) (hlt : i < j) :
    L[i].start + L[i].len ≤ L[j].start := by
  have hi1 : i + 1 < L.length := by omega
  rw [h.step i hi1]
  exact h.mono_start hi1 hj (by omega)

private lemma blockBats_contig {K NB : ℕ} (R : ℕ) (hR : 1 ≤ R) (θ : RPar K NB)
    (h : Fin K) (hℓ : 1 ≤ θ.1 h) :
    Contig (blkStart θ h.1) (blkStart θ h.1 + θ.1 h)
      ((List.range (nbIn R (θ.1 h))).map (fun b =>
        ⟨h.1, blkStart θ h.1 + b * R, min R (θ.1 h - b * R), depAt θ R h b,
          decide (b + 1 = nbIn R (θ.1 h))⟩)) := by
  set ℓ := θ.1 h
  set m := nbIn R ℓ
  have hm_ge : ℓ ≤ m * R := by
    have hdiv : R * m + (ℓ + R - 1) % R = ℓ + R - 1 := Nat.div_add_mod (ℓ + R - 1) R
    have hmod : (ℓ + R - 1) % R < R := Nat.mod_lt _ (by omega)
    have hcomm : R * m = m * R := mul_comm _ _
    omega
  have hstep : ∀ r ≤ m,
      Contig (blkStart θ h.1) (blkStart θ h.1 + min (r * R) ℓ)
        ((List.range r).map (fun b =>
          ⟨h.1, blkStart θ h.1 + b * R, min R (ℓ - b * R), depAt θ R h b,
            decide (b + 1 = m)⟩)) := by
    intro r
    induction r with
    | zero => intro _; simp [Contig]
    | succ r ih =>
      intro hr
      have hrlt : r * R < ℓ := by
        have h1 : r + 1 ≤ (ℓ + R - 1) / R := hr
        have h2 : (r + 1) * R ≤ ℓ + R - 1 := (Nat.le_div_iff_mul_le (by omega)).1 h1
        have : (r + 1) * R = r * R + R := by ring
        omega
      rw [List.range_succ, List.map_append]
      have hih := ih (by omega)
      rw [min_eq_left (Nat.le_of_lt hrlt)] at hih
      refine hih.append ?_
      simp only [List.map_cons, List.map_nil, Contig, true_and]
      have : (r + 1) * R = r * R + R := by ring
      exact ⟨by omega, by omega⟩
  have hfin := hstep m le_rfl
  rwa [min_eq_right hm_ge] at hfin

private lemma batches_contig {c0 : ℝ} {K R : ℕ} (hc0 : 0 < c0) (hR : 1 ≤ R)
    {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R) :
    Contig 0 (totLen θ) (batches R θ) := by
  have hlen_pos : ∀ h : Fin K, 1 ≤ θ.1 h := by
    intro h
    have h2 : θ.1 h ∈ lenSet c0 R := (Fintype.mem_piFinset.1 (Finset.mem_product.1 hθ).1) h
    have h3 : ⌈5 * (R : ℝ) / c0⌉₊ ≤ θ.1 h := (Finset.mem_Icc.1 (Finset.mem_filter.1 h2).1).1
    have h5 : 0 < ⌈5 * (R : ℝ) / c0⌉₊ := Nat.ceil_pos.2 (by positivity)
    omega
  let f : Fin K → List Bat := fun h =>
    (List.range (nbIn R (θ.1 h))).map (fun b =>
      ⟨h.1, blkStart θ h.1 + b * R, min R (θ.1 h - b * R), depAt θ R h b,
        decide (b + 1 = nbIn R (θ.1 h))⟩)
  have hpref : ∀ n (hn : n ≤ K),
      Contig 0 (blkStart θ n) (((List.finRange K).take n).flatMap f) := by
    intro n
    induction n with
    | zero => intro _; simp [Contig, blkStart_zero]
    | succ n ih =>
      intro hn
      have hn' : n < K := by omega
      have htake : (List.finRange K).take (n + 1) =
          (List.finRange K).take n ++ [⟨n, hn'⟩] := by
        apply List.ext_getElem
        · simp [Nat.min_eq_left (by omega : n + 1 ≤ K), Nat.min_eq_left (by omega : n ≤ K)]
        · intro i h1 h2
          by_cases hin : i < n
          · rw [List.getElem_take, List.getElem_append_left (by simp; omega), List.getElem_take]
          · have hi : i = n := by simp at h1; omega
            rw [List.getElem_take, List.getElem_append_right (by simp; omega)]
            simp [hi, Nat.min_eq_left (by omega : n ≤ K)]
      rw [htake, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        blkStart_succ θ ⟨n, hn'⟩]
      exact (ih (by omega)).append (blockBats_contig R hR θ ⟨n, hn'⟩ (hlen_pos ⟨n, hn'⟩))
  have hK := hpref K le_rfl
  rwa [List.take_of_length_le (by simp)] at hK

private lemma batAt_eq_getElem {K NB : ℕ} (R : ℕ) (θ : RPar K NB) {k : ℕ} (hk : k < nBat R θ) :
    batAt R θ k = (batches R θ)[k] := by
  unfold batAt; exact List.getD_eq_getElem _ _ hk

private lemma batches_take_length {K NB : ℕ} (R : ℕ) (θ : RPar K NB) (n : ℕ) (hn : n ≤ K) :
    (((List.finRange K).take n).flatMap (fun h =>
      (List.range (nbIn R (θ.1 h))).map (fun b =>
        Bat.mk h.1 (blkStart θ h.1 + b * R) (min R (θ.1 h - b * R)) (depAt θ R h b)
          (decide (b + 1 = nbIn R (θ.1 h)))))).length = kStart R θ n := by
  induction n with
  | zero => simp [kStart_zero]
  | succ n ih =>
    have hn' : n < K := by omega
    have htake : (List.finRange K).take (n + 1) = (List.finRange K).take n ++ [⟨n, hn'⟩] := by
      apply List.ext_getElem
      · simp [Nat.min_eq_left (by omega : n + 1 ≤ K), Nat.min_eq_left (by omega : n ≤ K)]
      · intro i h1 h2
        by_cases hin : i < n
        · rw [List.getElem_take, List.getElem_append_left (by simp; omega), List.getElem_take]
        · have hi : i = n := by simp at h1; omega
          rw [List.getElem_take, List.getElem_append_right (by simp; omega)]
          simp [hi, Nat.min_eq_left (by omega : n ≤ K)]
    rw [htake, List.flatMap_append, List.length_append, ih (by omega),
      List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_map, List.length_range,
      kStart_succ R θ ⟨n, hn'⟩]

private lemma nBat_eq_kStart {K NB : ℕ} (R : ℕ) (θ : RPar K NB) :
    nBat R θ = kStart R θ K := by
  have h := batches_take_length R θ K le_rfl
  rwa [List.take_of_length_le (by simp)] at h

private lemma nBat_le {c0 : ℝ} {K R : ℕ} (hc0 : 0 < c0) (hc0h : c0 ≤ 1 / 2) (hR : 2 ≤ R)
    {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R) : nBat R θ ≤ K * nbMax c0 := by
  rw [nBat_eq_kStart]
  unfold kStart
  calc ∑ h' : Fin K, (if (h' : ℕ) < K then nbIn R (θ.1 h') else 0)
      ≤ ∑ _h' : Fin K, nbMax c0 := by
        refine Finset.sum_le_sum fun h' _ => ?_
        have hmem : θ.1 h' ∈ lenSet c0 R :=
          (Fintype.mem_piFinset.1 (Finset.mem_product.1 hθ).1) h'
        have := (lenSet_mem_props hc0 hc0h hR hmem).2.2.2.2.2
        split_ifs <;> omega
    _ = K * nbMax c0 := by simp

private lemma batAt_blk_range {K NB : ℕ} (R : ℕ) (θ : RPar K NB) (h : Fin K)
    {k : ℕ} (hk1 : kStart R θ h.1 ≤ k) (hk2 : k < kStart R θ (h.1 + 1)) :
    k < nBat R θ ∧ (batAt R θ k).blk = h.1 ∧
      (batAt R θ k).start = blkStart θ h.1 + (k - kStart R θ h.1) * R := by
  let f : Fin K → List Bat := fun h' =>
    (List.range (nbIn R (θ.1 h'))).map (fun b =>
      ⟨h'.1, blkStart θ h'.1 + b * R, min R (θ.1 h' - b * R), depAt θ R h' b,
        decide (b + 1 = nbIn R (θ.1 h'))⟩)
  have hsplit : batches R θ =
      ((List.finRange K).take h.1).flatMap f ++ f h ++
        ((List.finRange K).drop (h.1 + 1)).flatMap f := by
    unfold batches
    have hfr : List.finRange K =
        (List.finRange K).take h.1 ++ [h] ++ (List.finRange K).drop (h.1 + 1) := by
      have h1 : List.finRange K = (List.finRange K).take (h.1 + 1) ++
          (List.finRange K).drop (h.1 + 1) := (List.take_append_drop _ _).symm
      have h2 : (List.finRange K).take (h.1 + 1) = (List.finRange K).take h.1 ++ [h] := by
        apply List.ext_getElem
        · simp
        · intro i hi1 hi2
          by_cases hih : i < h.1
          · rw [List.getElem_take, List.getElem_append_left (by simp; omega), List.getElem_take]
          · have hi : i = h.1 := by simp at hi1; omega
            rw [List.getElem_take, List.getElem_append_right (by simp; omega)]
            simp [hi]
      calc List.finRange K = (List.finRange K).take (h.1 + 1) ++ (List.finRange K).drop (h.1 + 1) := h1
        _ = (List.finRange K).take h.1 ++ [h] ++ (List.finRange K).drop (h.1 + 1) := by rw [h2]
    conv_lhs => rw [hfr]
    simp [List.flatMap_append, f]
  have hlen1 : (((List.finRange K).take h.1).flatMap f).length = kStart R θ h.1 :=
    batches_take_length R θ h.1 (by omega)
  have hlenf : (f h).length = nbIn R (θ.1 h) := by simp [f]
  have hks := kStart_succ R θ h
  have hkn : k < nBat R θ := by
    unfold nBat
    rw [hsplit, List.length_append, List.length_append, hlen1, hlenf]
    omega
  refine ⟨hkn, ?_⟩
  rw [batAt_eq_getElem R θ hkn]
  have hget : (batches R θ)[k]'hkn = (f h)[k - kStart R θ h.1]'(by omega) := by
    have heq : ∀ (L₁ L₂ L₃ : List Bat) (i : ℕ) (h1 : L₁.length ≤ i) (h2 : i - L₁.length < L₂.length)
        (hi : i < (L₁ ++ L₂ ++ L₃).length),
        (L₁ ++ L₂ ++ L₃)[i]'hi = L₂[i - L₁.length]'h2 := by
      intro L₁ L₂ L₃ i h1 h2 hi
      rw [List.getElem_append_left (by simp; omega), List.getElem_append_right h1]
    have hk_eq : k - (((List.finRange K).take h.1).flatMap f).length = k - kStart R θ h.1 := by
      rw [hlen1]
    simp only [hsplit]
    rw [heq _ _ _ k (by rw [hlen1]; omega) (by rw [hlen1, hlenf]; omega) _]
    simp only [hk_eq]
  rw [hget]
  simp [f]

private lemma batAt_kStart {c0 : ℝ} {K R : ℕ} (hc0 : 0 < c0) (hc0h : c0 ≤ 1 / 2) (hR : 2 ≤ R)
    {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R) (h : Fin K) :
    kStart R θ h.1 < nBat R θ ∧ (batAt R θ (kStart R θ h.1)).blk = h.1 ∧
      (batAt R θ (kStart R θ h.1)).start = blkStart θ h.1 := by
  have hmem : θ.1 h ∈ lenSet c0 R := (Fintype.mem_piFinset.1 (Finset.mem_product.1 hθ).1) h
  have hnb1 : 1 ≤ nbIn R (θ.1 h) := (lenSet_mem_props hc0 hc0h hR hmem).2.2.2.2.1
  have hlt : kStart R θ h.1 < kStart R θ (h.1 + 1) := by rw [kStart_succ R θ h]; omega
  simpa using batAt_blk_range R θ h le_rfl hlt

private lemma batAt_blk_lt_iff {c0 : ℝ} {K R : ℕ} (hc0 : 0 < c0) (hc0h : c0 ≤ 1 / 2)
    (hR : 2 ≤ R) {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R)
    {k : ℕ} (hk : k < nBat R θ) (h : ℕ) (hh : h ≤ K) :
    (batAt R θ k).blk < h ↔ k < kStart R θ h := by
  have hex : ∃ h' : Fin K, kStart R θ h'.1 ≤ k ∧ k < kStart R θ (h'.1 + 1) := by
    have hkK : k < kStart R θ K := by rwa [← nBat_eq_kStart]
    have haux : ∀ n (hn : n ≤ K), k < kStart R θ n →
        ∃ h' : Fin K, h'.1 < n ∧ kStart R θ h'.1 ≤ k ∧ k < kStart R θ (h'.1 + 1) := by
      intro n
      induction n with
      | zero => intro _ hc; rw [kStart_zero] at hc; omega
      | succ n ih =>
        intro hn hkn
        by_cases hlt : k < kStart R θ n
        · obtain ⟨h', hh'1, hh'2, hh'3⟩ := ih (by omega) hlt
          exact ⟨h', by omega, hh'2, hh'3⟩
        · exact ⟨⟨n, by omega⟩, by simp, by simp; omega, by simpa using hkn⟩
    obtain ⟨h', _, h1, h2⟩ := haux K le_rfl hkK
    exact ⟨h', h1, h2⟩
  obtain ⟨h', hh'1, hh'2⟩ := hex
  have hblk := (batAt_blk_range R θ h' hh'1 hh'2).2.1
  rw [hblk]
  have hmono : ∀ a b, a ≤ b → kStart R θ a ≤ kStart R θ b := fun a b hab => by
    unfold kStart; exact Finset.sum_le_sum fun i _ => by split_ifs <;> omega
  constructor
  · intro hlt
    exact lt_of_lt_of_le hh'2 (hmono (h'.1 + 1) h (by omega))
  · intro hlt
    by_contra hge
    have : kStart R θ h ≤ kStart R θ h'.1 := hmono h h'.1 (by omega)
    omega

private lemma batAt_bounds {c0 : ℝ} {K R : ℕ} (hc0 : 0 < c0) (hR : 1 ≤ R)
    {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R) {k : ℕ} (hk : k < nBat R θ) :
    1 ≤ (batAt R θ k).len ∧ (batAt R θ k).len ≤ R ∧
      2 * R ≤ (batAt R θ k).dep ∧ (batAt R θ k).dep ≤ 3 * R := by
  have hmem : batAt R θ k ∈ batches R θ := by
    rw [batAt_eq_getElem R θ hk]; exact List.getElem_mem hk
  have hlen1 : 1 ≤ (batAt R θ k).len := by
    rw [batAt_eq_getElem R θ hk]
    exact (batches_contig hc0 hR hθ).len_pos k hk
  unfold batches at hmem
  rw [List.mem_flatMap] at hmem
  obtain ⟨h, _, hbmem⟩ := hmem
  rw [List.mem_map] at hbmem
  obtain ⟨b, _, hBeq⟩ := hbmem
  rw [← hBeq] at hlen1 ⊢
  refine ⟨hlen1, Nat.min_le_left _ _, ?_⟩
  unfold depAt
  split_ifs with hb
  · have h2 := (Finset.mem_product.1 hθ).2
    have h3 := (Fintype.mem_piFinset.1 h2) h
    exact Finset.mem_Icc.1 ((Fintype.mem_piFinset.1 h3) ⟨b, hb⟩)
  · dsimp only; omega

private lemma batOf_eq {c0 : ℝ} {K R : ℕ} (hc0 : 0 < c0) (hR : 1 ≤ R)
    {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R) {k' s : ℕ} (hk' : k' < nBat R θ)
    (hs1 : (batAt R θ k').start ≤ s) (hs2 : s < (batAt R θ k').start + (batAt R θ k').len) :
    batOf R θ s = k' := by
  have hc := batches_contig hc0 hR hθ
  let L := batches R θ
  have hk'L : k' < L.length := hk'
  have hget : L[k']'hk'L = batAt R θ k' := (batAt_eq_getElem R θ hk').symm
  have hs1' : (L[k']'hk'L).start ≤ s := by rw [hget]; exact hs1
  have hs2' : s < (L[k']'hk'L).start + (L[k']'hk'L).len := by rw [hget]; exact hs2
  set p : Bat → Bool := fun B => decide (B.start ≤ s)
  have htake : ∀ B ∈ L.take (k' + 1), p B = true := by
    intro B hB
    rw [List.mem_iff_getElem] at hB
    obtain ⟨j, hj, rfl⟩ := hB
    rw [List.length_take] at hj
    have hjL : j < L.length := by omega
    rw [List.getElem_take]
    have hle : L[j].start ≤ L[k'].start := hc.mono_start hjL hk'L (by omega)
    simp only [p, decide_eq_true_eq]
    omega
  have hdrop : ∀ B ∈ L.drop (k' + 1), p B = false := by
    intro B hB
    rw [List.mem_iff_getElem] at hB
    obtain ⟨j, hj, rfl⟩ := hB
    rw [List.length_drop] at hj
    have hjL : k' + 1 + j < L.length := by omega
    rw [List.getElem_drop]
    have hlt : L[k'].start + L[k'].len ≤ L[k' + 1 + j].start :=
      hc.add_len_le_start hk'L hjL (by omega)
    simp only [p, decide_eq_false_iff_not]
    omega
  have hflt : L.filter p = L.take (k' + 1) := by
    conv_lhs => rw [← List.take_append_drop (k' + 1) L]
    rw [List.filter_append, List.filter_eq_self.2 htake,
      List.filter_eq_nil_iff.2 (fun B hB => by simp [hdrop B hB]), List.append_nil]
  unfold batOf
  change (L.filter p).length - 1 = k'
  rw [hflt, List.length_take, Nat.min_eq_left (by omega : k' + 1 ≤ L.length)]
  omega

private lemma exists_bat_covering {c0 : ℝ} {K R : ℕ} (hc0 : 0 < c0) (hR : 1 ≤ R)
    {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R) {k t : ℕ} (hk : k < nBat R θ)
    (ht : t < (batAt R θ k).start + (batAt R θ k).len) :
    ∃ k' ≤ k, (batAt R θ k').start ≤ t ∧ t < (batAt R θ k').start + (batAt R θ k').len := by
  have hc := batches_contig hc0 hR hθ
  induction k with
  | zero =>
    have h0 : (batAt R θ 0).start = 0 := by
      rw [batAt_eq_getElem R θ hk]; exact hc.head_start hk
    exact ⟨0, le_rfl, by omega, ht⟩
  | succ k ih =>
    by_cases hle : (batAt R θ (k + 1)).start ≤ t
    · exact ⟨k + 1, le_rfl, hle, ht⟩
    · have hk' : k < nBat R θ := by omega
      have hstep : (batAt R θ k).start + (batAt R θ k).len = (batAt R θ (k + 1)).start := by
        rw [batAt_eq_getElem R θ hk', batAt_eq_getElem R θ hk]
        exact hc.step k hk
      obtain ⟨j, hjk, hj1, hj2⟩ := ih hk' (by omega)
      exact ⟨j, by omega, hj1, hj2⟩

private lemma exists_bat_in_block {c0 : ℝ} {K R : ℕ} (hc0 : 0 < c0) (hc0h : c0 ≤ 1 / 2)
    (hR : 2 ≤ R) {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R) (h : Fin K)
    {t : ℕ} (ht1 : blkStart θ h.1 ≤ t) (ht2 : t < blkStart θ (h.1 + 1)) :
    ∃ k, kStart R θ h.1 ≤ k ∧ k < kStart R θ (h.1 + 1) ∧ k < nBat R θ ∧
      (batAt R θ k).start ≤ t ∧ t < (batAt R θ k).start + (batAt R θ k).len := by
  have hc := batches_contig hc0 (by omega) hθ
  have hmem : θ.1 h ∈ lenSet c0 R := (Fintype.mem_piFinset.1 (Finset.mem_product.1 hθ).1) h
  have hnb1 : 1 ≤ nbIn R (θ.1 h) := (lenSet_mem_props hc0 hc0h hR hmem).2.2.2.2.1
  have hks := kStart_succ R θ h
  have hk_last : kStart R θ (h.1 + 1) - 1 < nBat R θ := by
    have : kStart R θ (h.1 + 1) ≤ kStart R θ K := by
      unfold kStart; exact Finset.sum_le_sum fun i _ => by split_ifs <;> omega
    rw [nBat_eq_kStart]; omega
  have hend : (batAt R θ (kStart R θ (h.1 + 1) - 1)).start +
      (batAt R θ (kStart R θ (h.1 + 1) - 1)).len = blkStart θ (h.1 + 1) := by
    by_cases hlt : kStart R θ (h.1 + 1) < nBat R θ
    · have h1 : (batAt R θ (kStart R θ (h.1 + 1) - 1)).start +
          (batAt R θ (kStart R θ (h.1 + 1) - 1)).len =
          (batAt R θ (kStart R θ (h.1 + 1))).start := by
        rw [batAt_eq_getElem R θ hk_last, batAt_eq_getElem R θ hlt]
        have hltL : kStart R θ (h.1 + 1) < (batches R θ).length := hlt
        have hidx : kStart R θ (h.1 + 1) - 1 + 1 = kStart R θ (h.1 + 1) := by omega
        exact (hc.step (kStart R θ (h.1 + 1) - 1) (by omega)).trans (by simp only [hidx]; rfl)
      rw [h1]
      have hh1 : h.1 + 1 < K := by
        by_contra hge
        have : h.1 + 1 = K := by omega
        rw [this, ← nBat_eq_kStart] at hlt; omega
      exact (batAt_kStart hc0 hc0h hR hθ ⟨h.1 + 1, hh1⟩).2.2
    · have heq : kStart R θ (h.1 + 1) = nBat R θ := by
        have : kStart R θ (h.1 + 1) ≤ kStart R θ K := by
          unfold kStart; exact Finset.sum_le_sum fun i _ => by split_ifs <;> omega
        rw [nBat_eq_kStart] at hlt ⊢; omega
      have hK : h.1 + 1 = K := by
        by_contra hne
        have hh1 : h.1 + 1 < K := by omega
        have hlt1 := (batAt_kStart hc0 hc0h hR hθ ⟨h.1 + 1, hh1⟩).1
        dsimp only at hlt1
        omega
      have hneL : 0 < (batches R θ).length := by unfold nBat at heq; omega
      rw [heq, hK, batAt_eq_getElem R θ (by omega)]
      exact hc.last_end hneL
  obtain ⟨k, hk1, hk2, hk3⟩ := exists_bat_covering hc0 (by omega) hθ hk_last (t := t) (by omega)
  have hkn : k < nBat R θ := by omega
  have hge : kStart R θ h.1 ≤ k := by
    by_contra hlt'
    push Not at hlt'
    have hst := (batAt_kStart hc0 hc0h hR hθ h).2.2
    have hle : (batAt R θ k).start + (batAt R θ k).len ≤ (batAt R θ (kStart R θ h.1)).start := by
      rw [batAt_eq_getElem R θ hkn, batAt_eq_getElem R θ (batAt_kStart hc0 hc0h hR hθ h).1]
      exact hc.add_len_le_start hkn (batAt_kStart hc0 hc0h hR hθ h).1 hlt'
    omega
  exact ⟨k, hge, by omega, hkn, hk2, hk3⟩

/-! ## Section 3: Route prefixes, prefix-invariance, `fwdPath_extend`, `spine_mem_retInt` -/

section graph_routes

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

private lemma rtPre_props {a₀ x : V} {M : ℕ} {u : List V} (hu : u ∈ rtPre G a₀ x M) :
    u.head? = some x ∧ u.Nodup ∧ u.IsChain G.Adj ∧ u.length = M + 1 ∧ a₀ ∉ u := by
  rw [rtPre, Finset.mem_filter, Walks.mem_pfrom] at hu
  exact ⟨hu.1.1, hu.1.2.1, hu.1.2.2, hu.2.1, hu.2.2⟩

private lemma rtPre_zero {a₀ x : V} (hne : a₀ ≠ x) : rtPre G a₀ x 0 = {[x]} := by
  ext u
  rw [Finset.mem_singleton, rtPre, Finset.mem_filter, Walks.mem_pfrom]
  constructor
  · rintro ⟨⟨hh, _, _⟩, hlen, _⟩
    cases u with
    | nil => simp at hlen
    | cons v vs =>
      cases vs with
      | nil => simp only [List.head?_cons, Option.some.injEq] at hh; simp [hh]
      | cons _ _ => simp at hlen
  · rintro rfl
    exact ⟨⟨by simp, List.nodup_singleton x, List.isChain_singleton x⟩, by simp, by simp [hne]⟩

private lemma rtPre_take {a₀ x : V} {M t : ℕ} {u : List V} (hu : u ∈ rtPre G a₀ x M) (ht : t ≤ M) :
    u.take (t + 1) ∈ rtPre G a₀ x t := by
  obtain ⟨hh, hnd, hch, hlen, ha0⟩ := rtPre_props G hu
  rw [rtPre, Finset.mem_filter, Walks.mem_pfrom]
  refine ⟨⟨?_, hnd.take, hch.take _⟩, ?_, fun hm => ha0 (List.mem_of_mem_take hm)⟩
  · rw [List.head?_take, if_neg (by omega)]; exact hh
  · rw [List.length_take, Nat.min_eq_left (by omega)]

private lemma vtx_eq_getElem {x : V} {u : List V} {t : ℕ} (ht : t < u.length) :
    vtx x u t = u[t] := List.getD_eq_getElem u x ht

private lemma prd_eq_getElem {a₀ : V} {u : List V} {t : ℕ} (ht0 : 1 ≤ t) (ht : t - 1 < u.length) :
    prd a₀ u t = u[t - 1] := by
  unfold prd; rw [if_neg (by omega)]; exact List.getD_eq_getElem u a₀ ht

private lemma vtx_zero_eq {x : V} {u : List V} (hh : u.head? = some x) : vtx x u 0 = x := by
  cases u with
  | nil => simp at hh
  | cons v vs => simp only [List.head?_cons, Option.some.injEq] at hh; simp [vtx, hh]

private lemma rtPre_adj_prd_vtx {a₀ x : V} (hadj : G.Adj a₀ x) {M : ℕ} {u : List V}
    (hu : u ∈ rtPre G a₀ x M) {t : ℕ} (ht : t ≤ M) :
    G.Adj (prd a₀ u t) (vtx x u t) := by
  obtain ⟨hh, _, hch, hlen, _⟩ := rtPre_props G hu
  cases t with
  | zero => rw [vtx_zero_eq hh]; simpa [prd] using hadj
  | succ t' =>
    rw [prd_eq_getElem (by omega) (by omega), vtx_eq_getElem (by omega)]
    exact List.isChain_iff_getElem.1 hch t' (by omega)

private lemma rtPre_next_mem_kidsF {a₀ x : V} {M : ℕ} {u : List V}
    (hu : u ∈ rtPre G a₀ x M) {t : ℕ} (ht : t < M) :
    vtx x u (t + 1) ∈ kidsF G (prd a₀ u t) (vtx x u t) := by
  obtain ⟨_, hnd, hch, hlen, ha0⟩ := rtPre_props G hu
  unfold kidsF
  rw [Finset.mem_erase, SimpleGraph.mem_neighborFinset]
  refine ⟨?_, ?_⟩
  · cases t with
    | zero =>
      rw [vtx_eq_getElem (by omega)]
      simp only [prd, ↓reduceIte]
      intro heq; exact ha0 (heq ▸ List.getElem_mem (by omega))
    | succ t' =>
      rw [vtx_eq_getElem (by omega), prd_eq_getElem (by omega) (by omega)]
      intro heq
      have := (List.nodup_iff_injective_getElem.1 hnd) (a₁ := ⟨t' + 2, by omega⟩)
        (a₂ := ⟨t', by omega⟩) heq
      simp at this
  · rw [vtx_eq_getElem (by omega), vtx_eq_getElem (by omega)]
    exact List.isChain_iff_getElem.1 hch t (by omega)

private lemma getLastD_eq_getElem_of_length {α : Type*} {q : List α} {n : ℕ} (dflt : α)
    (h : q.length = n + 1) : q.getLastD dflt = q[n]'(by omega) := by
  rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?]
  have h1 : q.length - 1 = n := by omega
  rw [h1, List.getElem?_eq_getElem (by omega)]; rfl

private lemma vtx_eq_of_take_eq {x : V} {u₁ u₂ : List V} {T s : ℕ}
    (h1 : T < u₁.length) (h2 : T < u₂.length) (ht : u₁.take (T + 1) = u₂.take (T + 1))
    (hs : s ≤ T) : vtx x u₁ s = vtx x u₂ s := by
  rw [vtx_eq_getElem (by omega), vtx_eq_getElem (by omega)]
  have hget := congrArg (fun l => l[s]?) ht
  rw [List.getElem?_take_of_lt (by omega), List.getElem?_take_of_lt (by omega),
    List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at hget
  exact Option.some.inj hget

private lemma prd_eq_of_take_eq {a₀ : V} {u₁ u₂ : List V} {T s : ℕ}
    (h1 : T < u₁.length) (h2 : T < u₂.length) (ht : u₁.take (T + 1) = u₂.take (T + 1))
    (hs : s ≤ T) : prd a₀ u₁ s = prd a₀ u₂ s := by
  cases s with
  | zero => simp [prd]
  | succ s' =>
    rw [prd_eq_getElem (by omega) (by omega), prd_eq_getElem (by omega) (by omega)]
    have hget := congrArg (fun l => l[s']?) ht
    rw [List.getElem?_take_of_lt (by omega), List.getElem?_take_of_lt (by omega),
      List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at hget
    exact Option.some.inj hget

private lemma retInt_eq_of_take_eq {c0 : ℝ} {K R : ℕ} (hc0 : 0 < c0) (hR : 1 ≤ R)
    {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R) {a₀ x : V} {u₁ u₂ : List V} {T k : ℕ}
    (h1 : T < u₁.length) (h2 : T < u₂.length) (ht : u₁.take (T + 1) = u₂.take (T + 1))
    (hk : k < nBat R θ) (hkT : (batAt R θ k).start ≤ T) :
    retInt G R θ a₀ x u₁ k = retInt G R θ a₀ x u₂ k := by
  have hc := batches_contig hc0 hR hθ
  unfold retInt
  refine Finset.biUnion_congr rfl fun k' hk' => ?_
  rw [Finset.mem_range] at hk'
  have hk'n : k' < nBat R θ := by omega
  have hle : (batAt R θ k').start + (batAt R θ k').len ≤ (batAt R θ k).start := by
    rw [batAt_eq_getElem R θ hk'n, batAt_eq_getElem R θ hk]
    exact hc.add_len_le_start hk'n hk hk'
  rw [prd_eq_of_take_eq h1 h2 ht (by omega), vtx_eq_of_take_eq h1 h2 ht (by omega),
    prd_eq_of_take_eq h1 h2 ht (by omega), vtx_eq_of_take_eq h1 h2 ht (by omega)]

private lemma bInt_eq_of_take_eq {c0 : ℝ} {K R : ℕ} (hc0 : 0 < c0) (hR : 1 ≤ R)
    {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R) {a₀ x : V} {u₁ u₂ : List V} {T k : ℕ}
    (h1 : T < u₁.length) (h2 : T < u₂.length) (ht : u₁.take (T + 1) = u₂.take (T + 1))
    (hk : k < nBat R θ) (hkT : (batAt R θ k).start ≤ T) :
    bInt G R θ a₀ x u₁ k = bInt G R θ a₀ x u₂ k := by
  unfold bInt
  rw [retInt_eq_of_take_eq G hc0 hR hθ h1 h2 ht hk hkT,
    prd_eq_of_take_eq h1 h2 ht hkT, vtx_eq_of_take_eq h1 h2 ht hkT]

private lemma chkAt_iff_of_take_eq {d : ℕ} {c0 : ℝ} {K R : ℕ} (hc0 : 0 < c0) (hR : 1 ≤ R)
    {W : V → ℝ} {O : Finset V} {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R)
    {a₀ x : V} {u₁ u₂ : List V} {T k : ℕ}
    (h1 : T < u₁.length) (h2 : T < u₂.length) (ht : u₁.take (T + 1) = u₂.take (T + 1))
    (hk : k < nBat R θ) (hkT : (batAt R θ k).start ≤ T) :
    chkAt G d c0 W O R θ a₀ x u₁ k ↔ chkAt G d c0 W O R θ a₀ x u₂ k := by
  unfold chkAt chkPre
  have htake_sub : u₁.take ((batAt R θ k).start + 1) = u₂.take ((batAt R θ k).start + 1) := by
    have e1 : u₁.take ((batAt R θ k).start + 1) =
        (u₁.take (T + 1)).take ((batAt R θ k).start + 1) := by
      rw [List.take_take, Nat.min_eq_left (by omega)]
    have e2 : u₂.take ((batAt R θ k).start + 1) =
        (u₂.take (T + 1)).take ((batAt R θ k).start + 1) := by
      rw [List.take_take, Nat.min_eq_left (by omega)]
    rw [e1, e2, ht]
  rw [htake_sub, prd_eq_of_take_eq h1 h2 ht hkT, vtx_eq_of_take_eq h1 h2 ht hkT,
    retInt_eq_of_take_eq G hc0 hR hθ h1 h2 ht hk hkT]

private lemma liveAt_iff_of_take_eq {d : ℕ} {c0 : ℝ} {K R : ℕ} (hc0 : 0 < c0) (hR : 1 ≤ R)
    {W : V → ℝ} {O : Finset V} {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R)
    {a₀ x : V} {u₁ u₂ : List V} {T k : ℕ}
    (h1 : T < u₁.length) (h2 : T < u₂.length) (ht : u₁.take (T + 1) = u₂.take (T + 1))
    (hk : k < nBat R θ) (hkT : (batAt R θ k).start ≤ T) :
    liveAt G d c0 W O R θ a₀ x u₁ k ↔ liveAt G d c0 W O R θ a₀ x u₂ k := by
  have hc := batches_contig hc0 hR hθ
  unfold liveAt
  refine forall₂_congr fun k' hk' => ?_
  have hk'n : k' < nBat R θ := by omega
  have hle : (batAt R θ k').start ≤ (batAt R θ k).start := by
    rw [batAt_eq_getElem R θ hk'n, batAt_eq_getElem R θ hk]
    exact hc.mono_start hk'n hk hk'
  exact chkAt_iff_of_take_eq G hc0 hR hθ h1 h2 ht hk'n (by omega)

private lemma okBef_iff_of_take_eq {d : ℕ} {c0 : ℝ} {K R : ℕ} (hc0 : 0 < c0) (hR : 1 ≤ R)
    {W : V → ℝ} {O : Finset V} {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R)
    {a₀ x : V} {u₁ u₂ : List V} {T k : ℕ}
    (h1 : T < u₁.length) (h2 : T < u₂.length) (ht : u₁.take (T + 1) = u₂.take (T + 1))
    (hk : k < nBat R θ) (hkT : (batAt R θ k).start ≤ T) :
    okBef G d c0 W O R θ a₀ x u₁ k ↔ okBef G d c0 W O R θ a₀ x u₂ k := by
  have hc := batches_contig hc0 hR hθ
  unfold okBef
  refine forall₂_congr fun k' hk' => ?_
  have hk'n : k' < nBat R θ := by omega
  have hle : (batAt R θ k').start ≤ (batAt R θ k).start := by
    rw [batAt_eq_getElem R θ hk'n, batAt_eq_getElem R θ hk]
    exact hc.mono_start hk'n hk (by omega)
  exact chkAt_iff_of_take_eq G hc0 hR hθ h1 h2 ht hk'n (by omega)

private lemma stepF_eq_of_take_eq {d : ℕ} {c0 : ℝ} {K R : ℕ} (hc0 : 0 < c0) (hR : 1 ≤ R)
    {lam : V → ℝ} {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R)
    {a₀ x : V} {u₁ u₂ : List V} {T s : ℕ} (σ : V → Bool)
    (h1 : T < u₁.length) (h2 : T < u₂.length) (ht : u₁.take (T + 1) = u₂.take (T + 1))
    (hsT : s + 1 ≤ T) (hs_tot : s < totLen θ) :
    stepF G d lam R θ a₀ x u₁ s σ = stepF G d lam R θ a₀ x u₂ s σ := by
  have hc := batches_contig hc0 hR hθ
  have hne : 0 < nBat R θ := by
    by_contra h0
    have hnil : batches R θ = [] := List.eq_nil_of_length_eq_zero (by unfold nBat at h0; omega)
    rw [hnil] at hc; simp [Contig] at hc; omega
  have hlast : (batAt R θ (nBat R θ - 1)).start + (batAt R θ (nBat R θ - 1)).len = totLen θ := by
    rw [batAt_eq_getElem R θ (by omega)]; exact hc.last_end hne
  obtain ⟨k, hk1, hk2, hk3⟩ := exists_bat_covering hc0 hR hθ (by omega : nBat R θ - 1 < nBat R θ)
    (t := s) (by omega)
  have hkn : k < nBat R θ := by omega
  have hbo : batOf R θ s = k := batOf_eq hc0 hR hθ hkn hk2 hk3
  unfold stepF
  rw [hbo, bInt_eq_of_take_eq G hc0 hR hθ h1 h2 ht hkn (by omega),
    prd_eq_of_take_eq h1 h2 ht (by omega), vtx_eq_of_take_eq h1 h2 ht (by omega),
    vtx_eq_of_take_eq h1 h2 ht hsT]

private lemma gRef_eq_of_take_eq {d : ℕ} {K NB : ℕ} {R : ℕ} {θ : RPar K NB}
    {x : V} {u₁ u₂ : List V} {T s : ℕ} (w : V) (σ : V → Bool)
    (h1 : T < u₁.length) (h2 : T < u₂.length) (ht : u₁.take (T + 1) = u₂.take (T + 1))
    (hsT : s ≤ T) :
    gRef d G R θ x u₁ s w σ = gRef d G R θ x u₂ s w σ := by
  unfold gRef; rw [vtx_eq_of_take_eq h1 h2 ht hsT]

private lemma aRef_eq_of_take_eq {d : ℕ} {K NB : ℕ} {R : ℕ} {θ : RPar K NB}
    {a₀ x : V} {u₁ u₂ : List V} {T s : ℕ} (σ : V → Bool)
    (h1 : T < u₁.length) (h2 : T < u₂.length) (ht : u₁.take (T + 1) = u₂.take (T + 1))
    (hsT : s ≤ T) :
    aRef d G R θ a₀ x u₁ σ s = aRef d G R θ a₀ x u₂ σ s := by
  induction s with
  | zero => rfl
  | succ s ih =>
    unfold aRef
    rw [ih (by omega), prd_eq_of_take_eq h1 h2 ht (by omega), vtx_eq_of_take_eq h1 h2 ht (by omega),
      vtx_eq_of_take_eq h1 h2 ht hsT]
    have hg : (fun w => gRef d G R θ x u₁ s w σ) = (fun w => gRef d G R θ x u₂ s w σ) := by
      funext w; exact gRef_eq_of_take_eq G w σ h1 h2 ht (by omega)
    rw [hg]

private lemma bRef_eq_of_take_eq {d : ℕ} {K NB : ℕ} {R : ℕ} {θ : RPar K NB}
    {a₀ x : V} {u₁ u₂ : List V} {T s : ℕ} (σ : V → Bool)
    (h1 : T < u₁.length) (h2 : T < u₂.length) (ht : u₁.take (T + 1) = u₂.take (T + 1))
    (hsT : s ≤ T) :
    bRef d G R θ a₀ x u₁ s σ = bRef d G R θ a₀ x u₂ s σ := by
  unfold bRef
  rw [prd_eq_of_take_eq h1 h2 ht hsT, vtx_eq_of_take_eq h1 h2 ht hsT]
  have hg : (fun w => gRef d G R θ x u₁ s w σ) = (fun w => gRef d G R θ x u₂ s w σ) := by
    funext w; exact gRef_eq_of_take_eq G w σ h1 h2 ht hsT
  rw [hg]

private lemma T0Ref_eq_of_take_eq {d : ℕ} {K NB : ℕ} {R : ℕ} {θ : RPar K NB}
    {a₀ x : V} {u₁ u₂ : List V} {T s : ℕ} (σ : V → Bool)
    (h1 : T < u₁.length) (h2 : T < u₂.length) (ht : u₁.take (T + 1) = u₂.take (T + 1))
    (hsT : s + 1 ≤ T) :
    T0Ref d G R θ a₀ x u₁ s σ = T0Ref d G R θ a₀ x u₂ s σ := by
  unfold T0Ref
  rw [aRef_eq_of_take_eq G σ h1 h2 ht (by omega), prd_eq_of_take_eq h1 h2 ht (by omega),
    vtx_eq_of_take_eq h1 h2 ht (by omega), vtx_eq_of_take_eq h1 h2 ht hsT]
  refine congrArg (fun z : ℝ => (1 + aRef d G R θ a₀ x u₂ σ s) * z) ?_
  refine intervalIntegral.integral_congr fun t _ => ?_
  refine Finset.prod_congr rfl fun w _ => ?_
  rw [gRef_eq_of_take_eq G w σ h1 h2 ht (by omega)]

private lemma Jm_eq_of_take_eq {d : ℕ} {c0 : ℝ} {K R : ℕ} (hc0 : 0 < c0) (hR : 1 ≤ R)
    {lam : V → ℝ} {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R)
    {a₀ x : V} {u₁ u₂ : List V} {T h : ℕ} (σ : V → Bool)
    (h1 : T < u₁.length) (h2 : T < u₂.length) (ht : u₁.take (T + 1) = u₂.take (T + 1))
    (hhK : h ≤ K) (hT : blkStart θ h ≤ T) :
    Jm G d lam R θ a₀ x u₁ h σ = Jm G d lam R θ a₀ x u₂ h σ := by
  unfold Jm blkW partP
  refine Finset.prod_congr rfl fun h' hh' => ?_
  rw [Finset.mem_range] at hh'
  have hle1 : blkStart θ (h' + 1) ≤ blkStart θ h := blkStart_mono θ (by omega)
  have hle2 : blkStart θ (h' + 1) ≤ totLen θ := blkStart_mono θ (by omega)
  refine congrArg (fun z : ℝ => z - 1) ?_
  refine Finset.prod_congr rfl fun s hs => ?_
  rw [Finset.mem_Ico] at hs
  exact stepF_eq_of_take_eq G hc0 hR hθ σ h1 h2 ht (by omega) (by omega)

/-- Subpath `[prd t₀, vtx t₀, …, vtx (t₀ + j)]` extracted from `u`. -/
private def routeSeg (a₀ : V) (u : List V) (t₀ j : ℕ) : List V :=
  if t₀ = 0 then a₀ :: u.take (j + 1) else (u.drop (t₀ - 1)).take (j + 2)

private lemma routeSeg_length {a₀ : V} {u : List V} {M t₀ j : ℕ} (hlen : u.length = M + 1)
    (h : t₀ + j ≤ M) : (routeSeg a₀ u t₀ j).length = j + 2 := by
  unfold routeSeg
  split_ifs with ht0
  · simp [Nat.min_eq_left (by omega : j + 1 ≤ u.length)]
  · simp [Nat.min_eq_left (by omega : j + 2 ≤ u.length - (t₀ - 1))]

private lemma routeSeg_getElem {a₀ x : V} {u : List V} {M t₀ j : ℕ} (hlen : u.length = M + 1)
    (h : t₀ + j ≤ M) {i : ℕ} (hi : i < (routeSeg a₀ u t₀ j).length) :
    (routeSeg a₀ u t₀ j)[i] = if i = 0 then prd a₀ u t₀ else vtx x u (t₀ + i - 1) := by
  have hi' : i < j + 2 := by rwa [routeSeg_length hlen h] at hi
  by_cases ht0 : t₀ = 0
  · subst ht0
    by_cases hi0 : i = 0
    · subst hi0; simp [routeSeg, prd]
    · cases i with
      | zero => contradiction
      | succ i' =>
        simp only [routeSeg, ↓reduceIte, List.getElem_cons_succ, List.getElem_take,
          Nat.succ_ne_zero]
        rw [vtx_eq_getElem (by omega)]; simp
  · by_cases hi0 : i = 0
    · subst hi0
      simp only [routeSeg, if_neg ht0, List.getElem_take, List.getElem_drop, add_zero, ↓reduceIte]
      rw [prd_eq_getElem (by omega) (by omega)]
    · simp only [routeSeg, if_neg ht0, if_neg hi0, List.getElem_take, List.getElem_drop]
      rw [vtx_eq_getElem (by omega)]
      congr 1; omega

private lemma routeSeg_mem_fwdPaths {a₀ x : V} (hadj : G.Adj a₀ x) {M : ℕ} {u : List V}
    (hu : u ∈ rtPre G a₀ x M) {t₀ j : ℕ} (h : t₀ + j ≤ M) :
    routeSeg a₀ u t₀ j ∈ SCLarge.fwdPaths G (prd a₀ u t₀) (vtx x u t₀) j := by
  obtain ⟨hh, hnd, hch, hlen, ha0⟩ := rtPre_props G hu
  have hqlen : (routeSeg a₀ u t₀ j).length = j + 2 := routeSeg_length hlen h
  unfold SCLarge.fwdPaths
  rw [Finset.mem_filter, Walks.mem_pfrom]
  refine ⟨⟨?_, ?_, ?_⟩, hqlen, ?_⟩
  · rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega : 0 < (routeSeg a₀ u t₀ j).length)]
    congr 1
    simpa using routeSeg_getElem (a₀ := a₀) (x := x) hlen h (i := 0) (by omega)
  · unfold routeSeg
    split_ifs with ht0
    · rw [List.nodup_cons]
      exact ⟨fun hm => ha0 (List.mem_of_mem_take hm), hnd.take⟩
    · exact hnd.drop.take
  · rw [List.isChain_iff_getElem]
    intro i hi
    have h1 := routeSeg_getElem (a₀ := a₀) (x := x) hlen h (i := i) (by omega)
    have h2 := routeSeg_getElem (a₀ := a₀) (x := x) hlen h (i := i + 1) hi
    rw [h1, h2]
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    by_cases hi0 : i = 0
    · subst hi0; simpa using rtPre_adj_prd_vtx G hadj hu (t := t₀) (by omega)
    · rw [if_neg hi0]
      have hsub : t₀ + (i + 1) - 1 = t₀ + i := by omega
      rw [hsub, vtx_eq_getElem (by omega), vtx_eq_getElem (by omega)]
      have hidx : t₀ + i - 1 + 1 = t₀ + i := by omega
      have := List.isChain_iff_getElem.1 hch (t₀ + i - 1) (by omega)
      simpa [hidx] using this
  · rw [List.getElem?_eq_getElem (by omega : 1 < (routeSeg a₀ u t₀ j).length)]
    congr 1
    simpa using routeSeg_getElem (a₀ := a₀) (x := x) hlen h (i := 1) (by omega)

private lemma routeSeg_getLastD {a₀ x : V} {u : List V} {M t₀ j : ℕ} (hlen : u.length = M + 1)
    (h : t₀ + j ≤ M) (dflt : V) :
    (routeSeg a₀ u t₀ j).getLastD dflt = vtx x u (t₀ + j) := by
  have hqlen := routeSeg_length (a₀ := a₀) hlen h
  rw [getLastD_eq_getElem_of_length dflt hqlen]
  simpa using routeSeg_getElem (x := x) hlen h (i := j + 1) (by omega)

private lemma routeSeg_prev {a₀ x : V} {u : List V} {M t₀ j : ℕ} (hlen : u.length = M + 1)
    (h : t₀ + j ≤ M) (dflt : V) :
    (routeSeg a₀ u t₀ j).getD j dflt = prd a₀ u (t₀ + j) := by
  have hqlen := routeSeg_length (a₀ := a₀) hlen h
  rw [List.getD_eq_getElem _ _ (by omega : j < (routeSeg a₀ u t₀ j).length)]
  rw [routeSeg_getElem (x := x) hlen h (i := j) (by omega)]
  split_ifs with hj0
  · subst hj0; simp
  · rw [vtx_eq_getElem (by omega), prd_eq_getElem (by omega) (by omega)]

private lemma fwdPath_extend {d D r : ℕ} {O Inc : Finset V} {p₀ v₀ z : V}
    (hchk : chkFwd G d O Inc p₀ v₀ D) (hp0 : p₀ ∈ Inc)
    {q : List V} (hq : q ∈ SCLarge.fwdPaths G p₀ v₀ r) (hr : r < D)
    (hz : z ∈ (G.neighborFinset (q.getLastD p₀)).erase (q.getD r p₀)) :
    q ++ [z] ∈ SCLarge.fwdPaths G p₀ v₀ (r + 1) := by
  have hq' := hq
  unfold SCLarge.fwdPaths at hq'
  rw [Finset.mem_filter, Walks.mem_pfrom] at hq'
  obtain ⟨⟨hqhead, hqnd, hqch⟩, hqlen, hq1⟩ := hq'
  set y := q.getLastD p₀ with hydef
  have hy_eq : q[r + 1]'(by omega) = y := (getLastD_eq_getElem_of_length p₀ hqlen).symm
  have hprev_eq : q.getD r p₀ = q[r]'(by omega) := List.getD_eq_getElem q p₀ (by omega)
  rw [Finset.mem_erase, SimpleGraph.mem_neighborFinset, hprev_eq] at hz
  obtain ⟨hzne, hadj_yz⟩ := hz
  have hz_not_mem : z ∉ q := by
    intro hzm
    rw [List.mem_iff_getElem] at hzm
    obtain ⟨i, hi, hqi⟩ := hzm
    by_cases hi_last : i = r + 1
    · subst hi_last; rw [hy_eq] at hqi; exact G.ne_of_adj hadj_yz hqi
    · by_cases hi_prev : i = r
      · subst hi_prev; exact hzne hqi.symm
      · by_cases hi0 : i = 0
        · subst hi0
          have hq0 : q[0]'(by omega) = p₀ := by
            have := List.head?_eq_getElem? (l := q)
            rw [hqhead, List.getElem?_eq_getElem (by omega : 0 < q.length)] at this
            exact Option.some.inj this.symm
          have hr1 : 1 ≤ r := by omega
          have hno := (hchk.2.2 r hr1 (by omega) q hq).2.2 p₀ hp0
          have hzp0 : z = p₀ := hqi.symm.trans hq0
          have hno' : ¬ G.Adj y p₀ := by simpa only [← hydef] using hno
          exact hno' (hzp0 ▸ hadj_yz)
        · let q2 : List V := q.take (i + 1) ++ [y]
          have hq2_len : q2.length = i + 2 := by
            simp [q2, Nat.min_eq_left (by omega : i + 1 ≤ q.length)]
          have hy_notin : y ∉ q.take (i + 1) := by
            intro hym
            rw [List.mem_iff_getElem] at hym
            obtain ⟨m, hm, hqm⟩ := hym
            rw [List.length_take] at hm
            rw [List.getElem_take] at hqm
            have hinj := (List.nodup_iff_injective_getElem.1 hqnd)
              (a₁ := ⟨m, by omega⟩) (a₂ := ⟨r + 1, by omega⟩) (hqm.trans hy_eq.symm)
            simp at hinj; omega
          have hq2_mem : q2 ∈ SCLarge.fwdPaths G p₀ v₀ i := by
            unfold SCLarge.fwdPaths
            rw [Finset.mem_filter, Walks.mem_pfrom]
            refine ⟨⟨?_, ?_, ?_⟩, hq2_len, ?_⟩
            · simp only [q2]
              have hne : q.take (i + 1) ≠ [] := by
                intro hnil
                have hlen0 := congrArg List.length hnil
                rw [List.length_take, Nat.min_eq_left (by omega : i + 1 ≤ q.length),
                  List.length_nil] at hlen0; omega
              rw [List.head?_append_of_ne_nil _ hne, List.head?_take, if_neg (by omega)]
              exact hqhead
            · simp only [q2]
              rw [List.nodup_append]
              exact ⟨hqnd.take, List.nodup_singleton y, fun a ha b hb => by
                rw [List.mem_singleton.1 hb]; rintro rfl; exact hy_notin ha⟩
            · simp only [q2]
              rw [List.isChain_append]
              refine ⟨hqch.take (i + 1), List.isChain_singleton y, fun a ha b hb => ?_⟩
              rw [List.head?_singleton, Option.mem_some_iff] at hb
              rw [List.getLast?_eq_getElem?, List.length_take,
                Nat.min_eq_left (by omega : i + 1 ≤ q.length),
                show i + 1 - 1 = i by omega,
                List.getElem?_eq_getElem (by rw [List.length_take]; omega),
                List.getElem_take, Option.mem_some_iff] at ha
              rw [← ha, ← hb, hqi]; exact hadj_yz.symm
            · simp only [q2]
              rw [List.getElem?_append_left (by rw [List.length_take]; omega),
                List.getElem?_take_of_lt (by omega)]
              exact hq1
          have heq := hchk.2.1 i (by omega) r (by omega) q2 hq2_mem q hq (by simp [q2, hydef])
          have hlen_eq : q2.length = q.length := congrArg List.length heq
          omega
  unfold SCLarge.fwdPaths
  rw [Finset.mem_filter, Walks.mem_pfrom]
  refine ⟨⟨?_, ?_, ?_⟩, by simp [hqlen], ?_⟩
  · rw [List.head?_append_of_ne_nil _ (by intro h; simp [h] at hqlen)]; exact hqhead
  · rw [List.nodup_append]
    exact ⟨hqnd, List.nodup_singleton z, fun a ha b hb => by
      rw [List.mem_singleton.1 hb]; rintro rfl; exact hz_not_mem ha⟩
  · rw [List.isChain_append]
    refine ⟨hqch, List.isChain_singleton z, fun a ha b hb => ?_⟩
    rw [List.head?_singleton, Option.mem_some_iff] at hb
    rw [List.getLast?_eq_getElem?, hqlen, show r + 2 - 1 = r + 1 by omega,
      List.getElem?_eq_getElem (by omega), hy_eq, Option.mem_some_iff] at ha
    rw [← ha, ← hb]; exact hadj_yz
  · rw [List.getElem?_append_left (by omega)]; exact hq1

private lemma fwdPath_kids_card {d D r : ℕ} {O Inc : Finset V} {p₀ v₀ : V}
    (hchk : chkFwd G d O Inc p₀ v₀ D) {q : List V} (hq : q ∈ SCLarge.fwdPaths G p₀ v₀ r)
    (hr : r < D) :
    ((G.neighborFinset (q.getLastD p₀)).erase (q.getD r p₀)).card = d := by
  have hdeg : G.degree (q.getLastD p₀) = d + 1 := hchk.1 r hr q hq
  unfold SCLarge.fwdPaths at hq
  rw [Finset.mem_filter, Walks.mem_pfrom] at hq
  obtain ⟨⟨_, _, hqch⟩, hqlen, _⟩ := hq
  have hy_eq : q[r + 1]'(by omega) = q.getLastD p₀ :=
    (getLastD_eq_getElem_of_length p₀ hqlen).symm
  have hprev_eq : q.getD r p₀ = q[r]'(by omega) := List.getD_eq_getElem q p₀ (by omega)
  have hadj : G.Adj (q.getLastD p₀) (q.getD r p₀) := by
    rw [← hy_eq, hprev_eq]
    exact (List.isChain_iff_getElem.1 hqch r (by omega)).symm
  rw [Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset G _ _).2 hadj),
    SimpleGraph.card_neighborFinset_eq_degree, hdeg]
  omega

/-- Every strictly earlier vertex on a live route lies in `retInt`, and `prd` lies in `Inc`. -/
private lemma spine_mem_retInt {d : ℕ} {c0 : ℝ} {K R : ℕ} (hc0 : 0 < c0) (hR : 1 ≤ R)
    {W : V → ℝ} {O : Finset V} {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R)
    {a₀ x : V} (hadj : G.Adj a₀ x) {M k : ℕ} (hk : k < nBat R θ)
    {u : List V} (hu : u ∈ rtPre G a₀ x M) (hM : (batAt R θ k).start ≤ M)
    (hok : okBef G d c0 W O R θ a₀ x u k) :
    (∀ r < (batAt R θ k).start, vtx x u r ∈ retInt G R θ a₀ x u k) ∧
      prd a₀ u (batAt R θ k).start ∈ insert a₀ (retInt G R θ a₀ x u k) := by
  have hc := batches_contig hc0 hR hθ
  obtain ⟨_, _, _, hlen, _⟩ := rtPre_props G hu
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    have hspine : ∀ r < (batAt R θ k).start, vtx x u r ∈ retInt G R θ a₀ x u k := by
      intro r hr
      cases k with
      | zero =>
        have h0 : (batAt R θ 0).start = 0 := by
          rw [batAt_eq_getElem R θ hk]; exact hc.head_start hk
        omega
      | succ k' =>
        have hk'n : k' < nBat R θ := by omega
        have hstep : (batAt R θ k').start + (batAt R θ k').len = (batAt R θ (k' + 1)).start := by
          rw [batAt_eq_getElem R θ hk'n, batAt_eq_getElem R θ hk]; exact hc.step k' hk
        obtain ⟨m, hmk', hm1, hm2⟩ := exists_bat_covering hc0 hR hθ hk'n (t := r) (by omega)
        have hmn : m < nBat R θ := by omega
        have hmk : m < k' + 1 := by omega
        have hm_le : (batAt R θ m).start + (batAt R θ m).len ≤ (batAt R θ (k' + 1)).start := by
          rw [batAt_eq_getElem R θ hmn, batAt_eq_getElem R θ hk]
          exact hc.add_len_le_start hmn hk hmk
        have hmbnd := batAt_bounds hc0 hR hθ hmn
        have hchk_m : chkAt G d c0 W O R θ a₀ x u m := hok m hmk
        have hp_m : prd a₀ u (batAt R θ m).start ∈ insert a₀ (retInt G R θ a₀ x u m) :=
          (ih m hmk hmn (by omega) (fun j hj => hok j (by omega))).2
        unfold retInt
        rw [Finset.mem_biUnion]
        refine ⟨m, Finset.mem_range.2 hmk, Finset.mem_sdiff.2 ⟨?_, ?_⟩⟩
        · unfold fwdSet
          rw [Finset.mem_biUnion]
          refine ⟨r - (batAt R θ m).start, Finset.mem_range.2 (by omega), Finset.mem_image.2 ?_⟩
          refine ⟨routeSeg a₀ u (batAt R θ m).start (r - (batAt R θ m).start),
            routeSeg_mem_fwdPaths G hadj hu (by omega), ?_⟩
          rw [routeSeg_getLastD (x := x) hlen (by omega)]
          congr 1; omega
        · intro hmem
          unfold fwdSet at hmem
          rw [Finset.mem_biUnion] at hmem
          obtain ⟨j, hj, hjmem⟩ := hmem
          rw [Finset.mem_range] at hj
          rw [Finset.mem_image] at hjmem
          obtain ⟨q, hq, hqlast⟩ := hjmem
          have hq' := hq
          unfold SCLarge.fwdPaths at hq'
          rw [Finset.mem_filter, Walks.mem_pfrom] at hq'
          obtain ⟨⟨hqhead, hqnd, hqch⟩, hqlen, hq1⟩ := hq'
          set tm := (batAt R θ m).start
          set lm := (batAt R θ m).len
          let q₁ := routeSeg a₀ u tm lm
          have hq₁ : q₁ ∈ SCLarge.fwdPaths G (prd a₀ u tm) (vtx x u tm) lm :=
            routeSeg_mem_fwdPaths G hadj hu (by omega)
          have hq₁_len : q₁.length = lm + 2 := routeSeg_length hlen (by omega)
          have hq_0 : q[0]'(by omega) = prd a₀ u (tm + lm) := by
            have := List.head?_eq_getElem? (l := q)
            rw [hqhead, List.getElem?_eq_getElem (by omega : 0 < q.length)] at this
            exact Option.some.inj this.symm
          have hq_1 : q[1]'(by omega) = vtx x u (tm + lm) := by
            rw [List.getElem?_eq_getElem (by omega : 1 < q.length)] at hq1
            exact Option.some.inj hq1
          have hcat : ∀ (i : ℕ) (hi : i ≤ j),
              q₁ ++ (q.drop 2).take i ∈ SCLarge.fwdPaths G (prd a₀ u tm) (vtx x u tm) (lm + i) ∧
              (q₁ ++ (q.drop 2).take i).getLastD (prd a₀ u tm) = q[i + 1]'(by omega) ∧
              (q₁ ++ (q.drop 2).take i).getD (lm + i) (prd a₀ u tm) = q[i]'(by omega) := by
            intro i
            induction i with
            | zero =>
              intro _
              simp only [List.take_zero, List.append_nil, add_zero]
              refine ⟨hq₁, ?_, ?_⟩
              · rw [routeSeg_getLastD (x := x) hlen (by omega), hq_1]
              · rw [routeSeg_prev (x := x) hlen (by omega), hq_0]
            | succ i ih' =>
              intro hi
              obtain ⟨hQi, hQi_last, hQi_prev⟩ := ih' (by omega)
              have htake_succ : (q.drop 2).take (i + 1) =
                  (q.drop 2).take i ++ [q[i + 2]'(by omega)] := by
                have hlt_drop : i < (q.drop 2).length := by simp [hqlen]; omega
                rw [List.take_succ_eq_append_getElem hlt_drop]
                simp [List.getElem_drop, add_comm]
              rw [htake_succ, ← List.append_assoc]
              have hz_mem : q[i + 2]'(by omega) ∈
                  (G.neighborFinset ((q₁ ++ (q.drop 2).take i).getLastD (prd a₀ u tm))).erase
                    ((q₁ ++ (q.drop 2).take i).getD (lm + i) (prd a₀ u tm)) := by
                rw [hQi_last, hQi_prev, Finset.mem_erase, SimpleGraph.mem_neighborFinset]
                refine ⟨?_, List.isChain_iff_getElem.1 hqch (i + 1) (by omega)⟩
                intro heq
                have := (List.nodup_iff_injective_getElem.1 hqnd)
                  (a₁ := ⟨i + 2, by omega⟩) (a₂ := ⟨i, by omega⟩) heq
                simp at this
              have hnext := fwdPath_extend G hchk_m.2.2 hp_m hQi (by omega) hz_mem
              refine ⟨by simpa [add_assoc] using hnext, by simp, ?_⟩
              have hQi_len : (q₁ ++ (q.drop 2).take i).length = lm + i + 2 :=
                (Finset.mem_filter.1 hQi).2.1
              rw [List.getD_eq_getElem _ _ (by simp; omega),
                List.getElem_append_left (by omega)]
              have := getLastD_eq_getElem_of_length (prd a₀ u tm) hQi_len
              rw [← hQi_last, this]; rfl
          obtain ⟨hQj, hQj_last, _⟩ := hcat j le_rfl
          have hQj_end : (q₁ ++ (q.drop 2).take j).getLastD (prd a₀ u tm) = vtx x u r := by
            rw [hQj_last, ← getLastD_eq_getElem_of_length (prd a₀ u (tm + lm)) hqlen, hqlast]
          have hq0 := routeSeg_mem_fwdPaths G hadj hu (t₀ := tm) (j := r - tm) (by omega)
          have hq0_end : (routeSeg a₀ u tm (r - tm)).getLastD (prd a₀ u tm) = vtx x u r := by
            rw [routeSeg_getLastD (x := x) hlen (by omega)]; congr 1; omega
          have heq := hchk_m.2.2.2.1 (lm + j) (by omega) (r - tm) (by omega)
            (q₁ ++ (q.drop 2).take j) hQj (routeSeg a₀ u tm (r - tm)) hq0
            (hQj_end.trans hq0_end.symm)
          have hlen_eq : (q₁ ++ (q.drop 2).take j).length = (routeSeg a₀ u tm (r - tm)).length :=
            congrArg List.length heq
          rw [(Finset.mem_filter.1 hQj).2.1, routeSeg_length hlen (by omega)] at hlen_eq
          omega
    refine ⟨hspine, ?_⟩
    by_cases h0 : (batAt R θ k).start = 0
    · rw [h0]; simp [prd]
    · apply Finset.mem_insert_of_mem
      have hprd : prd a₀ u (batAt R θ k).start = vtx x u ((batAt R θ k).start - 1) := by
        rw [prd_eq_getElem (by omega) (by omega), vtx_eq_getElem (by omega)]
      rw [hprd]
      exact hspine ((batAt R θ k).start - 1) (by omega)

end graph_routes

/-! ## Section 4: Local [J7] sandwich bounds and [J8]+[J9] second-moment / pointwise `J_h` bounds -/

section j7_j9

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

private def normMsg (d : ℕ) (x : ℝ) : ℝ := ((d : ℝ)⁻¹ - x) / (1 - (d : ℝ)⁻¹)

private lemma sandI_antitone' {d : ℕ} (hd : 2 ≤ d) {h h' : ℕ} (hh : 1 ≤ h) (hle : h ≤ h') :
    SCAng.sandI d h' ⊆ SCAng.sandI d h := by
  induction h' with
  | zero => omega
  | succ m ih =>
    rcases le_or_gt h m with hm | hm
    · exact (SCAng.sand_nested hd (by omega)).trans (ih hm)
    · have : h = m + 1 := by omega
      subst this; exact Set.Subset.rfl

private lemma sandI_mem_unit {d : ℕ} (hd : 2 ≤ d) {h : ℕ} {p : ℝ} (hp : p ∈ SCAng.sandI d h) :
    0 ≤ p ∧ p ≤ 1 := by
  have ha := SCAng.iter_mem hd h
  have hb := SCAng.iter_mem hd (h - 1)
  unfold SCAng.sandI Set.uIcc at hp
  exact ⟨le_trans (le_min ha.1 hb.1) hp.1, le_trans hp.2 (max_le ha.2 hb.2)⟩

private lemma abs_sub_le_of_mem_uIcc {a b x y : ℝ} (hx : x ∈ Set.uIcc a b)
    (hy : y ∈ Set.uIcc a b) : |x - y| ≤ |a - b| := by
  rw [Set.uIcc, Set.mem_Icc] at hx hy
  rw [abs_le]
  rcases le_total a b with hab | hab
  · rw [min_eq_left hab, max_eq_right hab] at hx hy
    rw [abs_of_nonpos (sub_nonpos.2 hab)]
    constructor <;> linarith
  · rw [min_eq_right hab, max_eq_left hab] at hx hy
    rw [abs_of_nonneg (sub_nonneg.2 hab)]
    constructor <;> linarith

private lemma abs_normMsg_le_of_mem_sandI {d : ℕ} (hd : 2 ≤ d) {Cs : ℝ}
    (hCs : ∀ h : ℕ, 1 ≤ h → |(SCAng.fwd d)^[h] 0 - (SCAng.fwd d)^[h - 1] 0| ≤ Cs / Real.sqrt h)
    {R : ℕ} (hR : 1 ≤ R) {p : ℝ} (hp : p ∈ SCAng.sandI d R) :
    |normMsg d p| ≤ (Cs / (1 - (d : ℝ)⁻¹)) / Real.sqrt R := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hqpos : 0 < 1 - (d : ℝ)⁻¹ := by
    have : (d : ℝ)⁻¹ ≤ 1 / 2 := by
      rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by positivity) hd'
    linarith
  have hfix : (d : ℝ)⁻¹ ∈ SCAng.sandI d R := by simpa [one_div] using SCAng.sand_fixed hd hR
  have hsub : |(d : ℝ)⁻¹ - p| ≤ Cs / Real.sqrt R :=
    (abs_sub_le_of_mem_uIcc hfix hp).trans (hCs R hR)
  unfold normMsg
  rw [abs_div, abs_of_pos hqpos, div_le_iff₀ hqpos]
  calc |(d : ℝ)⁻¹ - p| ≤ Cs / Real.sqrt R := hsub
    _ = Cs / (1 - (d : ℝ)⁻¹) / Real.sqrt R * (1 - (d : ℝ)⁻¹) := by
        rw [div_right_comm, div_mul_cancel₀ _ hqpos.ne']

private lemma fwdV_mem_sandI {d : ℕ} (hd : 2 ≤ d) {R : ℕ} (hR : 1 ≤ R) {p : Fin d → ℝ}
    (hp : ∀ i, p i ∈ SCAng.sandI d R) : SCAng.fwdV (lamc d) p ∈ SCAng.sandI d R := by
  have hmem := SCAng.fwdV_mem_uIcc hd (SCAng.iter_mem hd R) (SCAng.iter_mem hd (R - 1)) hp
  rw [SCAng.iter_succ' R, SCAng.iter_succ' (R - 1), Nat.sub_add_cancel hR] at hmem
  exact SCAng.sand_nested hd hR hmem

private lemma one_add_normMsg {d : ℕ} (hd : 2 ≤ d) (p : ℝ) :
    1 + normMsg d p = (1 - p) / qd d := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (d : ℝ) ≠ 0 := by linarith
  have hq : 1 - (d : ℝ)⁻¹ = qd d := by unfold qd; field_simp
  have hq0 : qd d ≠ 0 := (qd_pos hd).ne'
  unfold normMsg
  rw [hq]; field_simp [hq0]; unfold qd; field_simp [hd0]; ring

private lemma normMsg_fwdV {d : ℕ} (hd : 2 ≤ d) (p : Fin d → ℝ) (hp : ∀ i, p i ≤ 1) :
    (1 - ∏ i, (1 + normMsg d (p i))) / ((d : ℝ) - 1 + ∏ i, (1 + normMsg d (p i))) =
      normMsg d (SCAng.fwdV (lamc d) p) := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (d : ℝ) ≠ 0 := by linarith
  have hd1 : (d : ℝ) - 1 ≠ 0 := by linarith
  have hqpos : 0 < qd d := qd_pos hd
  have hq0 : qd d ≠ 0 := hqpos.ne'
  have hlpos : 0 < lamc d := lamc_pos hd
  have hkey : lamc d * qd d ^ d = 1 / ((d : ℝ) - 1) := lamc_mul_qd_pow hd
  set P : ℝ := ∏ i : Fin d, (1 - p i) with hPdef
  have hP0 : 0 ≤ P := Finset.prod_nonneg fun i _ => by linarith [hp i]
  have hprod : ∏ i : Fin d, (1 + normMsg d (p i)) = ((d : ℝ) - 1) * (lamc d * P) := by
    have h1 : ∏ i : Fin d, (1 + normMsg d (p i)) = P / qd d ^ d := by
      simp_rw [one_add_normMsg hd]
      rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [h1, div_eq_iff (pow_ne_zero d hq0)]
    calc P = ((d : ℝ) - 1) * (1 / ((d : ℝ) - 1)) * P := by field_simp [hd1]
      _ = ((d : ℝ) - 1) * (lamc d * qd d ^ d) * P := by rw [hkey]
      _ = ((d : ℝ) - 1) * (lamc d * P) * qd d ^ d := by ring
  set X : ℝ := lamc d * P with hXdef
  have hX0 : 0 ≤ X := mul_nonneg hlpos.le hP0
  have h1X : (1 + X) ≠ 0 := by linarith
  have hden : ((d : ℝ) - 1) + ((d : ℝ) - 1) * X ≠ 0 := by nlinarith
  have h1d : 1 - (d : ℝ)⁻¹ ≠ 0 := by
    have : (d : ℝ)⁻¹ ≤ 1 / 2 := by
      rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by positivity) hd'
    linarith
  rw [hprod]
  unfold normMsg SCAng.fwdV
  rw [← hPdef, ← hXdef]
  field_simp [hd0, h1d, h1X, hden]
  ring

private def stepFwdPath (d : ℕ) (p₀ : V) (q : List V) (i : Fin d) : List V :=
  let N := (G.neighborFinset (q.getLastD p₀)).erase (q.getD (q.length - 2) p₀)
  if hc : N.card = d then q ++ [((N.equivFinOfCardEq hc).symm i).1] else q

private lemma fwdOcc_mem_sandI {d D r₀ h : ℕ} (hd : 2 ≤ d) (hh : 1 ≤ h) (hrh : r₀ + h ≤ D)
    {O Inc : Finset V} {p₀ v₀ : V} (hchk : chkFwd G d O Inc p₀ v₀ D) (hp0 : p₀ ∈ Inc)
    {q₀ : List V} (hq₀ : q₀ ∈ SCLarge.fwdPaths G p₀ v₀ r₀) (σ : V → Bool) :
    SCLarge.fwdOcc G d σ h (q₀.getD r₀ p₀) (q₀.getLastD p₀) ∈ SCAng.sandI d h := by
  let walkP : List (Fin d) → List V := fun γ => γ.foldl (stepFwdPath G d p₀) q₀
  have hwalk_append : ∀ (γ : List (Fin d)) (i : Fin d),
      walkP (γ ++ [i]) = stepFwdPath G d p₀ (walkP γ) i := fun γ i => by simp [walkP]
  have hwalk_mem : ∀ γ : List (Fin d), γ.length ≤ h →
      walkP γ ∈ SCLarge.fwdPaths G p₀ v₀ (r₀ + γ.length) := by
    intro γ
    induction γ using List.reverseRecOn with
    | nil => intro _; simpa [walkP] using hq₀
    | append_singleton γ i ih =>
      intro hlen
      rw [List.length_append, List.length_singleton] at hlen ⊢
      have hq : walkP γ ∈ SCLarge.fwdPaths G p₀ v₀ (r₀ + γ.length) := ih (by omega)
      have hqlen : (walkP γ).length = r₀ + γ.length + 2 := (Finset.mem_filter.1 hq).2.1
      have hlt : r₀ + γ.length < D := by omega
      have hcard : ((G.neighborFinset ((walkP γ).getLastD p₀)).erase
          ((walkP γ).getD ((walkP γ).length - 2) p₀)).card = d := by
        rw [hqlen, show r₀ + γ.length + 2 - 2 = r₀ + γ.length by omega]
        exact fwdPath_kids_card G hchk hq hlt
      rw [hwalk_append]
      unfold stepFwdPath
      rw [dif_pos hcard]
      set z := (((G.neighborFinset ((walkP γ).getLastD p₀)).erase
        ((walkP γ).getD ((walkP γ).length - 2) p₀)).equivFinOfCardEq hcard).symm i
      have hz : z.1 ∈ (G.neighborFinset ((walkP γ).getLastD p₀)).erase
          ((walkP γ).getD (r₀ + γ.length) p₀) := by
        have hidx : (walkP γ).length - 2 = r₀ + γ.length := by omega
        simpa only [hidx] using z.2
      simpa [add_assoc] using fwdPath_extend G hchk hp0 hq hlt hz
  let occTree : List (Fin d) → ℝ := fun γ =>
    SCLarge.fwdOcc G d σ (h - γ.length)
      ((walkP γ).getD ((walkP γ).length - 2) p₀) ((walkP γ).getLastD p₀)
  have htree : SCAng.IsCritOccTree d h occTree := by
    refine ⟨?_, ?_, ?_⟩
    · intro γ hγ
      have hq := hwalk_mem γ (by omega)
      have hqlen : (walkP γ).length = r₀ + γ.length + 2 := (Finset.mem_filter.1 hq).2.1
      have hlt : r₀ + γ.length < D := by omega
      set N := (G.neighborFinset ((walkP γ).getLastD p₀)).erase
        ((walkP γ).getD ((walkP γ).length - 2) p₀) with hNdef
      have hcard : N.card = d := by
        rw [hNdef, hqlen, show r₀ + γ.length + 2 - 2 = r₀ + γ.length by omega]
        exact fwdPath_kids_card G hchk hq hlt
      have hsub : h - γ.length = (h - (γ.length + 1)) + 1 := by omega
      have hchild : ∀ i : Fin d,
          occTree (γ ++ [i]) =
            SCLarge.fwdOcc G d σ (h - (γ.length + 1)) ((walkP γ).getLastD p₀)
              ((N.equivFinOfCardEq hcard).symm i).1 := by
        intro i
        dsimp only [occTree]
        rw [List.length_append, List.length_singleton, hwalk_append]
        unfold stepFwdPath; rw [dif_pos hcard]
        set z := ((N.equivFinOfCardEq hcard).symm i).1
        have hlast : (walkP γ ++ [z]).getLastD p₀ = z := by simp
        have hprev : (walkP γ ++ [z]).getD ((walkP γ ++ [z]).length - 2) p₀ =
            (walkP γ).getLastD p₀ := by
          rw [List.length_append, List.length_singleton,
            show (walkP γ).length + 1 - 2 = (walkP γ).length - 1 by omega,
            List.getD_eq_getElem _ _ (by rw [List.length_append, List.length_singleton]; omega),
            List.getElem_append_left (by omega),
            List.getLastD_eq_getLast?, List.getLast?_eq_getElem?,
            List.getElem?_eq_getElem (by omega)]
          rfl
        rw [hlast, hprev]
      dsimp only [occTree]
      rw [hsub, SCLarge.fwdOcc, SCAng.fwdV]
      have hprod : ∏ w ∈ N, (1 - SCLarge.fwdOcc G d σ (h - (γ.length + 1))
            ((walkP γ).getLastD p₀) w) =
          ∏ i : Fin d, (1 - occTree (γ ++ [i])) := by
        simp_rw [hchild]
        rw [← Finset.prod_coe_sort N
          (fun w => 1 - SCLarge.fwdOcc G d σ (h - (γ.length + 1)) ((walkP γ).getLastD p₀) w)]
        exact (Equiv.prod_comp (N.equivFinOfCardEq hcard).symm
          (fun w : {w // w ∈ N} =>
            1 - SCLarge.fwdOcc G d σ (h - (γ.length + 1)) ((walkP γ).getLastD p₀) w.1)).symm
      rw [← hNdef, hprod]
    · intro γ hγ
      dsimp only [occTree]; rw [hγ, Nat.sub_self, SCLarge.fwdOcc]
      exact SCPositive.spinR_nonneg σ _
    · intro γ hγ
      dsimp only [occTree]; rw [hγ, Nat.sub_self, SCLarge.fwdOcc]
      exact SCPositive.spinR_le_one σ _
  have hroot := SCAng.sand_mem hd hh htree
  have hq0len : q₀.length = r₀ + 2 := (Finset.mem_filter.1 hq₀).2.1
  simpa [occTree, walkP, hq0len] using hroot

/-- Reference messages `gRef`, `bRef`, `aRef` are `normMsg` of points in `sandI d R`. -/
private lemma ref_mem_sandI {d : ℕ} (hd : 2 ≤ d) {c0 : ℝ} {K R : ℕ} (hc0 : 0 < c0) (hR : 1 ≤ R)
    {W : V → ℝ} {O : Finset V} {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R)
    {a₀ x : V} (hadj : G.Adj a₀ x) {k M : ℕ} (hk : k < nBat R θ)
    {u : List V} (hu : u ∈ rtPre G a₀ x M)
    (hM : (batAt R θ k).start ≤ M) (hM2 : M ≤ (batAt R θ k).start + (batAt R θ k).len)
    (hlive : liveAt G d c0 W O R θ a₀ x u k) (σ : V → Bool) :
    (∀ s < M,
      (kidsF G (prd a₀ u s) (vtx x u s)).card = d ∧
      (∀ w ∈ kidsF G (prd a₀ u s) (vtx x u s),
        ∃ p ∈ SCAng.sandI d R, gRef d G R θ x u s w σ = normMsg d p) ∧
      (∃ p ∈ SCAng.sandI d R, bRef d G R θ a₀ x u s σ = normMsg d p)) ∧
    (∀ s ≤ M, ∃ p ∈ SCAng.sandI d R, aRef d G R θ a₀ x u σ s = normMsg d p) := by
  have hc := batches_contig hc0 hR hθ
  obtain ⟨_, _, _, hlen, _⟩ := rtPre_props G hu
  have hstep_all : ∀ s < M,
      (kidsF G (prd a₀ u s) (vtx x u s)).card = d ∧
      (∀ w ∈ kidsF G (prd a₀ u s) (vtx x u s),
        ∃ p ∈ SCAng.sandI d R, gRef d G R θ x u s w σ = normMsg d p) ∧
      (∃ p ∈ SCAng.sandI d R, bRef d G R θ a₀ x u s σ = normMsg d p) := by
    intro s hs
    obtain ⟨m, hmk, hm1, hm2⟩ := exists_bat_covering hc0 hR hθ hk (t := s) (by omega)
    have hmn : m < nBat R θ := by omega
    have hbo : batOf R θ s = m := batOf_eq hc0 hR hθ hmn hm1 hm2
    have hmb := batAt_bounds hc0 hR hθ hmn
    have hchk_m : chkAt G d c0 W O R θ a₀ x u m := hlive m hmk
    have hm_le : (batAt R θ m).start ≤ M := by omega
    have hp_m : prd a₀ u (batAt R θ m).start ∈ insert a₀ (retInt G R θ a₀ x u m) :=
      (spine_mem_retInt G hc0 hR hθ hadj hmn hu hm_le (fun j hj => hlive j (by omega))).2
    set tm := (batAt R θ m).start
    set j := s - tm
    have hq : routeSeg a₀ u tm j ∈ SCLarge.fwdPaths G (prd a₀ u tm) (vtx x u tm) j :=
      routeSeg_mem_fwdPaths G hadj hu (by omega)
    have hq_last : (routeSeg a₀ u tm j).getLastD (prd a₀ u tm) = vtx x u s := by
      rw [routeSeg_getLastD (x := x) hlen (by omega)]; congr 1; omega
    have hq_prev : (routeSeg a₀ u tm j).getD j (prd a₀ u tm) = prd a₀ u s := by
      rw [routeSeg_prev (x := x) hlen (by omega)]; congr 1; omega
    have hcard : (kidsF G (prd a₀ u s) (vtx x u s)).card = d := by
      unfold kidsF
      rw [← hq_last, ← hq_prev]
      exact fwdPath_kids_card G hchk_m.2.2 hq (by omega)
    have hg : ∀ w ∈ kidsF G (prd a₀ u s) (vtx x u s),
        ∃ p ∈ SCAng.sandI d R, gRef d G R θ x u s w σ = normMsg d p := by
      intro w hw
      have hw' : w ∈ (G.neighborFinset ((routeSeg a₀ u tm j).getLastD (prd a₀ u tm))).erase
          ((routeSeg a₀ u tm j).getD j (prd a₀ u tm)) := by
        rwa [hq_last, hq_prev]
      have hqw := fwdPath_extend G hchk_m.2.2 hp_m hq (by omega) hw'
      set hdep := (batAt R θ m).dep - j - 1
      have hdep_ge : R ≤ hdep := by omega
      have hdep_le : (j + 1) + hdep ≤ 3 * R := by omega
      have hocc := fwdOcc_mem_sandI G hd (by omega : 1 ≤ hdep) hdep_le hchk_m.2.2 hp_m hqw σ
      have hqw_last : (routeSeg a₀ u tm j ++ [w]).getLastD (prd a₀ u tm) = w := by simp
      have hqw_prev : (routeSeg a₀ u tm j ++ [w]).getD (j + 1) (prd a₀ u tm) = vtx x u s := by
        have hqlen := routeSeg_length (a₀ := a₀) hlen (t₀ := tm) (j := j) (by omega)
        rw [List.getD_eq_getElem _ _ (by simp [hqlen]), List.getElem_append_left (by omega),
          ← getLastD_eq_getElem_of_length (prd a₀ u tm) hqlen, hq_last]
      rw [hqw_last, hqw_prev] at hocc
      refine ⟨SCLarge.fwdOcc G d σ hdep (vtx x u s) w,
        sandI_antitone' hd hR hdep_ge hocc, ?_⟩
      unfold gRef normMsg
      rw [hbo]
    refine ⟨hcard, hg, ?_⟩
    set S := kidsF G (prd a₀ u s) (vtx x u s)
    let e := (S.equivFinOfCardEq hcard).symm
    have hpf : ∀ i : Fin d, ∃ p ∈ SCAng.sandI d R, gRef d G R θ x u s (e i).1 σ = normMsg d p :=
      fun i => hg (e i).1 (e i).2
    choose pf hpf_mem hpf_eq using hpf
    refine ⟨SCAng.fwdV (lamc d) pf, fwdV_mem_sandI hd hR hpf_mem, ?_⟩
    unfold bRef prodOne
    have hprod : ∏ w ∈ S, (1 + gRef d G R θ x u s w σ) = ∏ i : Fin d, (1 + normMsg d (pf i)) := by
      rw [← Finset.prod_coe_sort S (fun w => 1 + gRef d G R θ x u s w σ)]
      rw [← Equiv.prod_comp e (fun w : {w // w ∈ S} => 1 + gRef d G R θ x u s w.1 σ)]
      exact Finset.prod_congr rfl fun i _ => by rw [hpf_eq i]
    rw [hprod]
    exact normMsg_fwdV hd pf fun i => (sandI_mem_unit hd (hpf_mem i)).2
  refine ⟨hstep_all, ?_⟩
  intro s hs
  induction s with
  | zero =>
    refine ⟨(d : ℝ)⁻¹, by simpa [one_div] using SCAng.sand_fixed hd hR, ?_⟩
    simp [aRef, normMsg]
  | succ s ih =>
    obtain ⟨pa, hpa_mem, hpa_eq⟩ := ih (by omega)
    obtain ⟨hcard, hg, _⟩ := hstep_all s (by omega)
    set S := kidsF G (prd a₀ u s) (vtx x u s)
    have hv_mem : vtx x u (s + 1) ∈ S := rtPre_next_mem_kidsF G hu (by omega)
    let e := (S.equivFinOfCardEq hcard).symm
    let i0 : Fin d := (S.equivFinOfCardEq hcard) ⟨vtx x u (s + 1), hv_mem⟩
    have hei0 : (e i0).1 = vtx x u (s + 1) := by simp [e, i0]
    have hpf : ∀ i : Fin d, ∃ p ∈ SCAng.sandI d R,
        (if i = i0 then aRef d G R θ a₀ x u σ s else gRef d G R θ x u s (e i).1 σ) =
          normMsg d p := fun i => by
      by_cases hi : i = i0
      · rw [if_pos hi]; exact ⟨pa, hpa_mem, hpa_eq⟩
      · rw [if_neg hi]; exact hg (e i).1 (e i).2
    choose pf hpf_mem hpf_eq using hpf
    refine ⟨SCAng.fwdV (lamc d) pf, fwdV_mem_sandI hd hR hpf_mem, ?_⟩
    unfold aRef prodOne
    have hprod : (1 + aRef d G R θ a₀ x u σ s) *
        ∏ w ∈ S.erase (vtx x u (s + 1)), (1 + gRef d G R θ x u s w σ) =
        ∏ i : Fin d, (1 + normMsg d (pf i)) := by
      have h1 : ∏ i : Fin d, (1 + normMsg d (pf i)) =
          (1 + normMsg d (pf i0)) * ∏ i ∈ univ.erase i0, (1 + normMsg d (pf i)) :=
        (Finset.mul_prod_erase univ (fun i => 1 + normMsg d (pf i)) (Finset.mem_univ i0)).symm
      rw [h1, ← hpf_eq i0, if_pos rfl]
      congr 1
      refine Finset.prod_bij (fun w hw => (S.equivFinOfCardEq hcard) ⟨w, (Finset.mem_erase.1 hw).2⟩)
        ?_ ?_ ?_ ?_
      · intro w hw
        rw [Finset.mem_erase]
        refine ⟨fun heq => ?_, Finset.mem_univ _⟩
        have := (S.equivFinOfCardEq hcard).injective heq
        exact (Finset.mem_erase.1 hw).1 (congrArg Subtype.val this)
      · intro w₁ hw₁ w₂ hw₂ heq
        exact congrArg Subtype.val ((S.equivFinOfCardEq hcard).injective heq)
      · intro i hi
        rw [Finset.mem_erase] at hi
        refine ⟨(e i).1, Finset.mem_erase.2 ⟨fun heq => hi.1 ?_, (e i).2⟩, by simp [e]⟩
        apply e.injective
        exact Subtype.ext (heq.trans hei0.symm)
      · intro w hw
        have hne : (S.equivFinOfCardEq hcard) ⟨w, (Finset.mem_erase.1 hw).2⟩ ≠ i0 := by
          intro heq
          exact (Finset.mem_erase.1 hw).1
            (congrArg Subtype.val ((S.equivFinOfCardEq hcard).injective heq))
        rw [← hpf_eq _, if_neg hne]
        simp [e]
    rw [hprod]
    exact normMsg_fwdV hd pf fun i => (sandI_mem_unit hd (hpf_mem i)).2

/-- Within a live batch, `bRef (s + 1) = gRef s (vtx (s + 1))`. -/
private lemma bRef_succ_eq_gRef {d : ℕ} (hd : 2 ≤ d) {c0 : ℝ} {K R : ℕ} (hc0 : 0 < c0)
    (hR : 1 ≤ R) {W : V → ℝ} {O : Finset V} {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R)
    {a₀ x : V} (hadj : G.Adj a₀ x) {k M s : ℕ} (hk : k < nBat R θ)
    {u : List V} (hu : u ∈ rtPre G a₀ x M) (hM : s + 1 ≤ M)
    (hs1 : (batAt R θ k).start ≤ s) (hs2 : s + 1 < (batAt R θ k).start + (batAt R θ k).len)
    (hlive : liveAt G d c0 W O R θ a₀ x u k) (σ : V → Bool) :
    bRef d G R θ a₀ x u (s + 1) σ = gRef d G R θ x u s (vtx x u (s + 1)) σ := by
  obtain ⟨_, _, _, hlen, _⟩ := rtPre_props G hu
  have hbo0 : batOf R θ s = k := batOf_eq hc0 hR hθ hk hs1 (by omega)
  have hbo1 : batOf R θ (s + 1) = k := batOf_eq hc0 hR hθ hk (by omega) hs2
  have hkb := batAt_bounds hc0 hR hθ hk
  have hchk := hlive k le_rfl
  set tk := (batAt R θ k).start
  set j := s - tk
  have hq : routeSeg a₀ u tk (j + 1) ∈ SCLarge.fwdPaths G (prd a₀ u tk) (vtx x u tk) (j + 1) :=
    routeSeg_mem_fwdPaths G hadj hu (by omega)
  have hq_last : (routeSeg a₀ u tk (j + 1)).getLastD (prd a₀ u tk) = vtx x u (s + 1) := by
    rw [routeSeg_getLastD (x := x) hlen (by omega)]; congr 1; omega
  have hq_prev : (routeSeg a₀ u tk (j + 1)).getD (j + 1) (prd a₀ u tk) = prd a₀ u (s + 1) := by
    rw [routeSeg_prev (x := x) hlen (by omega)]; congr 1; omega
  have hcard : (kidsF G (prd a₀ u (s + 1)) (vtx x u (s + 1))).card = d := by
    unfold kidsF; rw [← hq_last, ← hq_prev]
    exact fwdPath_kids_card G hchk.2.2 hq (by omega)
  have hprd_succ : prd a₀ u (s + 1) = vtx x u s := by
    rw [prd_eq_getElem (by omega) (by omega), vtx_eq_getElem (by omega)]; simp
  set S := kidsF G (prd a₀ u (s + 1)) (vtx x u (s + 1))
  let e := (S.equivFinOfCardEq hcard).symm
  set n := (batAt R θ k).dep - (s + 1 - tk) - 1
  have hn_succ : (batAt R θ k).dep - (s - tk) - 1 = n + 1 := by omega
  let pf : Fin d → ℝ := fun i => SCLarge.fwdOcc G d σ n (vtx x u (s + 1)) (e i).1
  have hpf_le : ∀ i, pf i ≤ 1 := fun i => by
    have hocc_le : ∀ (m : ℕ) (p v : V), SCLarge.fwdOcc G d σ m p v ≤ 1 := by
      intro m
      induction m with
      | zero => intro _ v; exact SCPositive.spinR_le_one σ v
      | succ m ih =>
        intro p v
        unfold SCLarge.fwdOcc
        have hl := lamc_pos hd
        have hp : 0 ≤ ∏ w ∈ (G.neighborFinset v).erase p, (1 - SCLarge.fwdOcc G d σ m v w) :=
          Finset.prod_nonneg fun w _ => by linarith [ih v w]
        exact (div_le_one (by positivity)).2 (by linarith [mul_nonneg hl.le hp])
    exact hocc_le n _ _
  have hg_eq : ∀ w ∈ S, gRef d G R θ x u (s + 1) w σ =
      normMsg d (SCLarge.fwdOcc G d σ n (vtx x u (s + 1)) w) := fun w _ => by
    unfold gRef normMsg; rw [hbo1]
  unfold bRef prodOne
  have hprod : ∏ w ∈ S, (1 + gRef d G R θ x u (s + 1) w σ) =
      ∏ i : Fin d, (1 + normMsg d (pf i)) := by
    rw [← Finset.prod_coe_sort S (fun w => 1 + gRef d G R θ x u (s + 1) w σ)]
    rw [← Equiv.prod_comp e (fun w : {w // w ∈ S} => 1 + gRef d G R θ x u (s + 1) w.1 σ)]
    exact Finset.prod_congr rfl fun i _ => by rw [hg_eq (e i).1 (e i).2]
  rw [hprod, normMsg_fwdV hd pf hpf_le]
  unfold gRef normMsg SCAng.fwdV
  rw [hbo0, hn_succ, SCLarge.fwdOcc]
  have hprod2 : ∏ i : Fin d, (1 - pf i) =
      ∏ w ∈ (G.neighborFinset (vtx x u (s + 1))).erase (vtx x u s),
        (1 - SCLarge.fwdOcc G d σ n (vtx x u (s + 1)) w) := by
    have hS : S = (G.neighborFinset (vtx x u (s + 1))).erase (vtx x u s) := by
      unfold S kidsF; rw [hprd_succ]
    rw [← hS, ← Finset.prod_coe_sort S
      (fun w => 1 - SCLarge.fwdOcc G d σ n (vtx x u (s + 1)) w)]
    exact (Equiv.prod_comp e
      (fun w : {w // w ∈ S} => 1 - SCLarge.fwdOcc G d σ n (vtx x u (s + 1)) w.1))
  rw [hprod2]

private lemma T0Ref_bounds {d : ℕ} {K NB : ℕ} {R : ℕ} {θ : RPar K NB}
    {a₀ x : V} {u : List V} {s : ℕ} (σ : V → Bool) {B : ℝ}
    (hB0 : 0 ≤ B) (hB1 : B ≤ 1 / 2)
    (hcard : (kidsF G (prd a₀ u s) (vtx x u s)).card = d)
    (hv : vtx x u (s + 1) ∈ kidsF G (prd a₀ u s) (vtx x u s))
    (ha : |aRef d G R θ a₀ x u σ s| ≤ B)
    (hg : ∀ w ∈ kidsF G (prd a₀ u s) (vtx x u s), |gRef d G R θ x u s w σ| ≤ B) :
    0 < T0Ref d G R θ a₀ x u s σ ∧
      T0Ref d G R θ a₀ x u s σ ≤ Real.exp ((d : ℝ) * B) := by
  unfold T0Ref
  have ha_lo : 1 / 2 ≤ 1 + aRef d G R θ a₀ x u σ s := by linarith [(abs_le.1 ha).1]
  have ha_hi : 1 + aRef d G R θ a₀ x u σ s ≤ 1 + B := by linarith [(abs_le.1 ha).2]
  have hprod_lo : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (1 / 2 : ℝ) ^ (d - 1) ≤ ∏ w ∈ (kidsF G (prd a₀ u s) (vtx x u s)).erase (vtx x u (s + 1)),
        (1 + t * gRef d G R θ x u s w σ) := by
    intro t ht
    have hce : ((kidsF G (prd a₀ u s) (vtx x u s)).erase (vtx x u (s + 1))).card = d - 1 := by
      rw [Finset.card_erase_of_mem hv, hcard]
    calc (1 / 2 : ℝ) ^ (d - 1)
        = ∏ _w ∈ (kidsF G (prd a₀ u s) (vtx x u s)).erase (vtx x u (s + 1)), (1 / 2 : ℝ) := by
          rw [Finset.prod_const, hce]
      _ ≤ _ := by
          refine Finset.prod_le_prod₀ (fun _ _ => by norm_num) fun w hw => ?_
          have hgw := hg w (Finset.mem_of_mem_erase hw)
          have h1 : -B ≤ gRef d G R θ x u s w σ := (abs_le.1 hgw).1
          nlinarith [ht.1, ht.2]
  have hprod_hi : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ∏ w ∈ (kidsF G (prd a₀ u s) (vtx x u s)).erase (vtx x u (s + 1)),
        (1 + t * gRef d G R θ x u s w σ) ≤ (1 + B) ^ (d - 1) := by
    intro t ht
    have hce : ((kidsF G (prd a₀ u s) (vtx x u s)).erase (vtx x u (s + 1))).card = d - 1 := by
      rw [Finset.card_erase_of_mem hv, hcard]
    calc ∏ w ∈ (kidsF G (prd a₀ u s) (vtx x u s)).erase (vtx x u (s + 1)),
            (1 + t * gRef d G R θ x u s w σ)
        ≤ ∏ _w ∈ (kidsF G (prd a₀ u s) (vtx x u s)).erase (vtx x u (s + 1)), (1 + B) := by
          refine Finset.prod_le_prod₀ (fun w hw => ?_) (fun w hw => ?_)
          · have hgw := hg w (Finset.mem_of_mem_erase hw)
            nlinarith [(abs_le.1 hgw).1, ht.1, ht.2]
          · have hgw := hg w (Finset.mem_of_mem_erase hw)
            nlinarith [(abs_le.1 hgw).2, ht.1, ht.2]
      _ = (1 + B) ^ (d - 1) := by rw [Finset.prod_const, hce]
  have hcont : Continuous (fun t : ℝ =>
      ∏ w ∈ (kidsF G (prd a₀ u s) (vtx x u s)).erase (vtx x u (s + 1)),
        (1 + t * gRef d G R θ x u s w σ)) :=
    continuous_finsetProd _ fun w _ => by fun_prop
  have hint : IntervalIntegrable (fun t : ℝ =>
      ∏ w ∈ (kidsF G (prd a₀ u s) (vtx x u s)).erase (vtx x u (s + 1)),
        (1 + t * gRef d G R θ x u s w σ)) MeasureTheory.volume 0 1 :=
    hcont.intervalIntegrable 0 1
  have hint_lo : (1 / 2 : ℝ) ^ (d - 1) ≤ ∫ t in (0 : ℝ)..1,
      ∏ w ∈ (kidsF G (prd a₀ u s) (vtx x u s)).erase (vtx x u (s + 1)),
        (1 + t * gRef d G R θ x u s w σ) := by
    have := intervalIntegral.integral_mono_on (a := (0 : ℝ)) (b := 1) zero_le_one
      intervalIntegrable_const hint hprod_lo
    simpa using this
  have hint_hi : ∫ t in (0 : ℝ)..1,
      ∏ w ∈ (kidsF G (prd a₀ u s) (vtx x u s)).erase (vtx x u (s + 1)),
        (1 + t * gRef d G R θ x u s w σ) ≤ (1 + B) ^ (d - 1) := by
    have := intervalIntegral.integral_mono_on (a := (0 : ℝ)) (b := 1) zero_le_one
      hint intervalIntegrable_const hprod_hi
    simpa using this
  refine ⟨mul_pos (by linarith) (lt_of_lt_of_le (by positivity) hint_lo), ?_⟩
  have h1 : (1 + aRef d G R θ a₀ x u σ s) * ∫ t in (0 : ℝ)..1,
      ∏ w ∈ (kidsF G (prd a₀ u s) (vtx x u s)).erase (vtx x u (s + 1)),
        (1 + t * gRef d G R θ x u s w σ) ≤ (1 + B) * (1 + B) ^ (d - 1) :=
    mul_le_mul ha_hi hint_hi (le_trans (by positivity) hint_lo) (by positivity)
  have hd_pos : 1 ≤ d := by
    by_contra h0
    have hd0 : d = 0 := by omega
    rw [hd0, Finset.card_eq_zero] at hcard
    rw [hcard] at hv; simp at hv
  have hpow : (1 + B) * (1 + B) ^ (d - 1) = (1 + B) ^ d := by
    conv_rhs => rw [show d = (d - 1) + 1 by omega, pow_succ, mul_comm]
  have hexp : (1 + B) ^ d ≤ Real.exp ((d : ℝ) * B) := by
    calc (1 + B) ^ d ≤ (Real.exp B) ^ d :=
          pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp B]) d
      _ = Real.exp ((d : ℝ) * B) := by rw [← Real.exp_nat_mul]
  linarith [hpow]

private lemma card_extSet_le {d : ℕ} (hdeg : ∀ v, G.degree v ≤ d + 1)
    {a₀ x : V} (hadj : G.Adj a₀ x) {t : ℕ} {u : List V} (hu : u ∈ rtPre G a₀ x t) (j : ℕ) :
    ((extSet G a₀ x u j).card : ℝ) ≤ (d : ℝ) ^ j := by
  have hnat : (extSet G a₀ x u j).card ≤ d ^ j := by
    induction j generalizing t u with
    | zero =>
      have hsub : extSet G a₀ x u 0 ⊆ {u} := by
        intro u' hu'
        rw [Finset.mem_singleton]
        rw [extSet, Finset.mem_filter] at hu'
        obtain ⟨hu'r, hpre⟩ := hu'
        have hl1 := (rtPre_props G hu).2.2.2.1
        have hl2 := (rtPre_props G hu'r).2.2.2.1
        obtain ⟨suf, hsuf⟩ := hpre
        have hsuf0 : suf = [] := List.eq_nil_of_length_eq_zero (by
          have := congrArg List.length hsuf
          simp only [List.length_append] at this
          omega)
        rw [hsuf0, List.append_nil] at hsuf; exact hsuf.symm
      exact (Finset.card_le_card hsub).trans (by simp)
    | succ j ih =>
      have hl_u := (rtPre_props G hu).2.2.2.1
      have hsub : extSet G a₀ x u (j + 1) ⊆
          (extSet G a₀ x u 1).biUnion (fun u₁ => extSet G a₀ x u₁ j) := by
        intro u' hu'
        rw [Finset.mem_biUnion]
        rw [extSet, Finset.mem_filter] at hu'
        obtain ⟨hu'r, hpre⟩ := hu'
        have hu'r' : u' ∈ rtPre G a₀ x (t + (j + 1)) := by simpa [hl_u] using hu'r
        have hu1 : u'.take (t + 2) ∈ extSet G a₀ x u 1 := by
          rw [extSet, Finset.mem_filter]
          refine ⟨by simpa [hl_u] using rtPre_take G hu'r' (t := t + 1) (by omega), ?_⟩
          obtain ⟨suf, rfl⟩ := hpre
          rw [List.take_append, List.take_of_length_le (by omega)]
          exact List.prefix_append _ _
        refine ⟨u'.take (t + 2), hu1, ?_⟩
        rw [extSet, Finset.mem_filter]
        have hu1r : u'.take (t + 2) ∈ rtPre G a₀ x (t + 1) := by
          simpa [hl_u] using (Finset.mem_filter.1 hu1).1
        have hl1 := (rtPre_props G hu1r).2.2.2.1
        refine ⟨by simpa [hl1, show t + 1 + j = t + (j + 1) by omega] using hu'r',
          List.take_prefix _ _⟩
      have h1 : (extSet G a₀ x u 1).card ≤ d := by
        have hinj : Set.InjOn (fun u₁ : List V => u₁.getLastD x) (extSet G a₀ x u 1 : Set (List V)) := by
          intro u₁ h1 u₂ h2 heq
          rw [Finset.mem_coe, extSet, Finset.mem_filter] at h1 h2
          obtain ⟨h1r, s₁, hs₁⟩ := h1
          obtain ⟨h2r, s₂, hs₂⟩ := h2
          have hl1 := (rtPre_props G h1r).2.2.2.1
          have hl2 := (rtPre_props G h2r).2.2.2.1
          have hs1l : s₁.length = 1 := by
            have := congrArg List.length hs₁
            simp only [List.length_append] at this
            omega
          have hs2l : s₂.length = 1 := by
            have := congrArg List.length hs₂
            simp only [List.length_append] at this
            omega
          obtain ⟨v₁, rfl⟩ := List.length_eq_one_iff.1 hs1l
          obtain ⟨v₂, rfl⟩ := List.length_eq_one_iff.1 hs2l
          rw [← hs₁, ← hs₂] at heq ⊢
          simp at heq; rw [heq]
        have hmap : (extSet G a₀ x u 1).image (fun u₁ => u₁.getLastD x) ⊆
            kidsF G (prd a₀ u t) (vtx x u t) := by
          intro v hv
          rw [Finset.mem_image] at hv
          obtain ⟨u₁, hu₁, rfl⟩ := hv
          rw [extSet, Finset.mem_filter] at hu₁
          obtain ⟨hu1r, hpre⟩ := hu₁
          have hu1r' : u₁ ∈ rtPre G a₀ x (t + 1) := by simpa [hl_u] using hu1r
          have hl1 := (rtPre_props G hu1r').2.2.2.1
          have htake : u₁.take (t + 1) = u := by
            obtain ⟨suf, rfl⟩ := hpre
            rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
          have htake' : u₁.take (t + 1) = u.take (t + 1) := by
            rw [htake, List.take_of_length_le (by omega)]
          have hlast : u₁.getLastD x = vtx x u₁ (t + 1) := by
            rw [getLastD_eq_getElem_of_length x hl1, vtx_eq_getElem (by omega)]
          rw [hlast,
            ← prd_eq_of_take_eq (T := t) (by omega) (by omega) htake' le_rfl,
            ← vtx_eq_of_take_eq (T := t) (by omega) (by omega) htake' le_rfl]
          exact rtPre_next_mem_kidsF G hu1r' (by omega)
        have hkc : (kidsF G (prd a₀ u t) (vtx x u t)).card ≤ d := by
          unfold kidsF
          have ha := rtPre_adj_prd_vtx G hadj hu le_rfl
          rw [Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset G _ _).2 ha.symm),
            SimpleGraph.card_neighborFinset_eq_degree]
          have := hdeg (vtx x u t); omega
        calc (extSet G a₀ x u 1).card
            = ((extSet G a₀ x u 1).image (fun u₁ => u₁.getLastD x)).card :=
              (Finset.card_image_of_injOn hinj).symm
          _ ≤ (kidsF G (prd a₀ u t) (vtx x u t)).card := Finset.card_le_card hmap
          _ ≤ d := hkc
      calc (extSet G a₀ x u (j + 1)).card
          ≤ ((extSet G a₀ x u 1).biUnion (fun u₁ => extSet G a₀ x u₁ j)).card :=
            Finset.card_le_card hsub
        _ ≤ ∑ u₁ ∈ extSet G a₀ x u 1, (extSet G a₀ x u₁ j).card := Finset.card_biUnion_le
        _ ≤ ∑ _u₁ ∈ extSet G a₀ x u 1, d ^ j := Finset.sum_le_sum fun u₁ hu₁ =>
            ih (by simpa [hl_u] using (Finset.mem_filter.1 hu₁).1)
        _ = (extSet G a₀ x u 1).card * d ^ j := by simp
        _ ≤ d * d ^ j := Nat.mul_le_mul_right _ h1
        _ = d ^ (j + 1) := by ring
  exact_mod_cast hnat

private lemma extSet_split {a₀ x : V} {t j₁ j₂ : ℕ} {u : List V} (hu : u ∈ rtPre G a₀ x t)
    (F : List V → ℝ) :
    ∑ u' ∈ extSet G a₀ x u (j₁ + j₂), F u' =
      ∑ u₁ ∈ extSet G a₀ x u j₁, ∑ u' ∈ extSet G a₀ x u₁ j₂, F u' := by
  have hl_u := (rtPre_props G hu).2.2.2.1
  rw [← Finset.sum_biUnion]
  · refine Finset.sum_congr ?_ fun _ _ => rfl
    ext u'
    rw [Finset.mem_biUnion, extSet, Finset.mem_filter]
    constructor
    · rintro ⟨hu'r, hpre⟩
      have hu'r' : u' ∈ rtPre G a₀ x (t + (j₁ + j₂)) := by simpa [hl_u] using hu'r
      have hu1 : u'.take (t + j₁ + 1) ∈ extSet G a₀ x u j₁ := by
        rw [extSet, Finset.mem_filter]
        refine ⟨by simpa [hl_u] using rtPre_take G hu'r' (t := t + j₁) (by omega), ?_⟩
        obtain ⟨suf, rfl⟩ := hpre
        rw [List.take_append, List.take_of_length_le (by omega)]
        exact List.prefix_append _ _
      refine ⟨u'.take (t + j₁ + 1), hu1, ?_⟩
      rw [extSet, Finset.mem_filter]
      have hu1r : u'.take (t + j₁ + 1) ∈ rtPre G a₀ x (t + j₁) := by
        simpa [hl_u] using (Finset.mem_filter.1 hu1).1
      have hl1 := (rtPre_props G hu1r).2.2.2.1
      exact ⟨by simpa [hl1, show t + j₁ + j₂ = t + (j₁ + j₂) by omega] using hu'r',
        List.take_prefix _ _⟩
    · rintro ⟨u₁, hu₁, hu'⟩
      rw [extSet, Finset.mem_filter] at hu₁ hu'
      have hu1r : u₁ ∈ rtPre G a₀ x (t + j₁) := by simpa [hl_u] using hu₁.1
      have hl1 := (rtPre_props G hu1r).2.2.2.1
      exact ⟨by simpa [hl1, hl_u, add_assoc] using hu'.1, hu₁.2.trans hu'.2⟩
  · intro u₁ h1 u₂ h2 hne
    show Disjoint _ _
    rw [Finset.disjoint_left]
    intro u' hu'1 hu'2
    dsimp only at hu'1 hu'2
    rw [Finset.mem_coe, extSet, Finset.mem_filter] at h1 h2
    rw [extSet, Finset.mem_filter] at hu'1 hu'2
    have hl1 := (rtPre_props G (by simpa [hl_u] using h1.1 : u₁ ∈ rtPre G a₀ x (t + j₁))).2.2.2.1
    have hl2 := (rtPre_props G (by simpa [hl_u] using h2.1 : u₂ ∈ rtPre G a₀ x (t + j₁))).2.2.2.1
    have e1 : u'.take (t + j₁ + 1) = u₁ := by
      obtain ⟨suf, rfl⟩ := hu'1.2
      rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
    have e2 : u'.take (t + j₁ + 1) = u₂ := by
      obtain ⟨suf, rfl⟩ := hu'2.2
      rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
    exact hne (e1.symm.trans e2)

/-- Forward-kid cardinality and `sandI` bounds for `gRef` and `bRef` at step `tk + j` of a live batch. -/
private lemma kidsF_gRef_bRef_sandI {d : ℕ} (hd : 2 ≤ d)
    {c0 : ℝ} {K R : ℕ} (hc0 : 0 < c0) (hR : 1 ≤ R)
    {W : V → ℝ} {O : Finset V} {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R)
    {a₀ x : V} (hadj : G.Adj a₀ x) {k j : ℕ} (hk : k < nBat R θ)
    (hj_lt : j < (batAt R θ k).len)
    {u_j : List V} (hu_j_r : u_j ∈ rtPre G a₀ x ((batAt R θ k).start + j))
    (hlive_uj : liveAt G d c0 W O R θ a₀ x u_j k) (σ : V → Bool) :
    (kidsF G (prd a₀ u_j ((batAt R θ k).start + j)) (vtx x u_j ((batAt R θ k).start + j))).card = d ∧
    (∀ w ∈ kidsF G (prd a₀ u_j ((batAt R θ k).start + j)) (vtx x u_j ((batAt R θ k).start + j)),
      ∃ p ∈ SCAng.sandI d R, gRef d G R θ x u_j ((batAt R θ k).start + j) w σ = normMsg d p) ∧
    (∃ p ∈ SCAng.sandI d R, bRef d G R θ a₀ x u_j ((batAt R θ k).start + j) σ = normMsg d p) := by
  set tk := (batAt R θ k).start
  have hkb := batAt_bounds hc0 hR hθ hk
  have hlj := (rtPre_props G hu_j_r).2.2.2.1
  have hchk_k := hlive_uj k le_rfl
  have hq_j : routeSeg a₀ u_j tk j ∈ SCLarge.fwdPaths G (prd a₀ u_j tk) (vtx x u_j tk) j :=
    routeSeg_mem_fwdPaths G hadj hu_j_r (by omega)
  have hqj_last : (routeSeg a₀ u_j tk j).getLastD (prd a₀ u_j tk) = vtx x u_j (tk + j) :=
    routeSeg_getLastD (x := x) hlj (by omega) _
  have hqj_prev : (routeSeg a₀ u_j tk j).getD j (prd a₀ u_j tk) = prd a₀ u_j (tk + j) :=
    routeSeg_prev (x := x) hlj (by omega) _
  have hcard_j : (kidsF G (prd a₀ u_j (tk + j)) (vtx x u_j (tk + j))).card = d := by
    unfold kidsF; rw [← hqj_last, ← hqj_prev]
    exact fwdPath_kids_card G hchk_k.2.2 hq_j (by omega)
  have hp_k : prd a₀ u_j tk ∈ insert a₀ (retInt G R θ a₀ x u_j k) :=
    (spine_mem_retInt G hc0 hR hθ hadj hk hu_j_r (by omega) (fun i hi => hlive_uj i (by omega))).2
  have hg_j : ∀ w ∈ kidsF G (prd a₀ u_j (tk + j)) (vtx x u_j (tk + j)),
      ∃ p ∈ SCAng.sandI d R, gRef d G R θ x u_j (tk + j) w σ = normMsg d p := by
    intro w hw
    have hw' : w ∈ (G.neighborFinset ((routeSeg a₀ u_j tk j).getLastD (prd a₀ u_j tk))).erase
        ((routeSeg a₀ u_j tk j).getD j (prd a₀ u_j tk)) := by rwa [hqj_last, hqj_prev]
    have hqw := fwdPath_extend G hchk_k.2.2 hp_k hq_j (by omega) hw'
    set hdep := (batAt R θ k).dep - j - 1
    have hocc := fwdOcc_mem_sandI G hd (by omega : 1 ≤ hdep) (by omega) hchk_k.2.2 hp_k hqw σ
    have hqw_last : (routeSeg a₀ u_j tk j ++ [w]).getLastD (prd a₀ u_j tk) = w := by simp
    have hqw_prev : (routeSeg a₀ u_j tk j ++ [w]).getD (j + 1) (prd a₀ u_j tk) =
        vtx x u_j (tk + j) := by
      have hqlen := routeSeg_length (a₀ := a₀) hlj (t₀ := tk) (j := j) (by omega)
      rw [List.getD_eq_getElem _ _ (by simp [hqlen]), List.getElem_append_left (by omega),
        ← getLastD_eq_getElem_of_length (prd a₀ u_j tk) hqlen, hqj_last]
    rw [hqw_last, hqw_prev] at hocc
    have hbo : batOf R θ (tk + j) = k := batOf_eq hc0 hR hθ hk (by omega) (by omega)
    refine ⟨SCLarge.fwdOcc G d σ hdep (vtx x u_j (tk + j)) w,
      sandI_antitone' hd hR (by omega) hocc, ?_⟩
    unfold gRef normMsg; rw [hbo, show tk + j - tk = j by omega]
  set S := kidsF G (prd a₀ u_j (tk + j)) (vtx x u_j (tk + j))
  let e := (S.equivFinOfCardEq hcard_j).symm
  have hpf : ∀ i : Fin d, ∃ p ∈ SCAng.sandI d R, gRef d G R θ x u_j (tk + j) (e i).1 σ = normMsg d p :=
    fun i => hg_j (e i).1 (e i).2
  choose pf hpf_m hpf_e using hpf
  refine ⟨hcard_j, hg_j, SCAng.fwdV (lamc d) pf, fwdV_mem_sandI hd hR hpf_m, ?_⟩
  unfold bRef prodOne
  have hprod : ∏ w ∈ S, (1 + gRef d G R θ x u_j (tk + j) w σ) =
      ∏ i : Fin d, (1 + normMsg d (pf i)) := by
    rw [← Finset.prod_coe_sort S (fun w => 1 + gRef d G R θ x u_j (tk + j) w σ)]
    rw [← Equiv.prod_comp e (fun w : {w // w ∈ S} => 1 + gRef d G R θ x u_j (tk + j) w.1 σ)]
    exact Finset.prod_congr rfl fun i _ => by rw [hpf_e i]
  rw [hprod]
  exact normMsg_fwdV hd pf fun i => (sandI_mem_unit hd (hpf_m i)).2

/-- Matches each one-step extension `u₁ ∈ extSet u_j 1` to `T0D` and `aNextD` via `equivFinOfCardEq`. -/
private lemma one_batch_match_T0D {d K NB R : ℕ} {θ : RPar K NB} {a₀ x : V} {t : ℕ}
    {u_j : List V} (hu_j_r : u_j ∈ rtPre G a₀ x t)
    (hcard_j : (kidsF G (prd a₀ u_j t) (vtx x u_j t)).card = d) (σ : V → Bool)
    {u₁ : List V} (hu₁ : u₁ ∈ extSet G a₀ x u_j 1) :
    let S := kidsF G (prd a₀ u_j t) (vtx x u_j t)
    let e := (S.equivFinOfCardEq hcard_j).symm
    let aVal := aRef d G R θ a₀ x u_j σ t
    let gFin : Fin d → ℝ := fun i => gRef d G R θ x u_j t (e i).1 σ
    ∃ i : Fin d, (e i).1 = vtx x u₁ (t + 1) ∧
      T0Ref d G R θ a₀ x u₁ t σ = T0D d aVal gFin i ∧
      aRef d G R θ a₀ x u₁ σ (t + 1) = aNextD d aVal gFin i := by
  intro S e aVal gFin
  have hlj := (rtPre_props G hu_j_r).2.2.2.1
  have hu1_r : u₁ ∈ rtPre G a₀ x (t + 1) := by simpa [hlj] using (Finset.mem_filter.1 hu₁).1
  have hl1 := (rtPre_props G hu1_r).2.2.2.1
  have htake_u1 : u₁.take (t + 1) = u_j.take (t + 1) := by
    obtain ⟨suf, hsuf⟩ := (Finset.mem_filter.1 hu₁).2
    rw [← hsuf, List.take_append_of_le_length (by omega)]
  have hv_mem : vtx x u₁ (t + 1) ∈ S := by
    have := rtPre_next_mem_kidsF G hu1_r (t := t) (by omega)
    rwa [prd_eq_of_take_eq (by omega) (by omega) htake_u1 le_rfl,
      vtx_eq_of_take_eq (by omega) (by omega) htake_u1 le_rfl] at this
  let i0 : Fin d := (S.equivFinOfCardEq hcard_j) ⟨vtx x u₁ (t + 1), hv_mem⟩
  have hei0 : (e i0).1 = vtx x u₁ (t + 1) := by simp [e, i0]
  refine ⟨i0, hei0, ?_, ?_⟩
  · unfold T0Ref T0D
    rw [aRef_eq_of_take_eq G σ (by omega) (by omega) htake_u1 le_rfl,
      prd_eq_of_take_eq (by omega) (by omega) htake_u1 le_rfl,
      vtx_eq_of_take_eq (by omega) (by omega) htake_u1 le_rfl]
    congr 1
    refine intervalIntegral.integral_congr fun s _ => ?_
    refine Finset.prod_bij (fun w hw => (S.equivFinOfCardEq hcard_j) ⟨w, (Finset.mem_erase.1 hw).2⟩)
      ?_ ?_ ?_ ?_
    · intro w hw
      rw [Finset.mem_erase]
      refine ⟨fun heq => (Finset.mem_erase.1 hw).1
        (congrArg Subtype.val ((S.equivFinOfCardEq hcard_j).injective heq)), Finset.mem_univ _⟩
    · intro w₁ hw₁ w₂ hw₂ heq
      exact congrArg Subtype.val ((S.equivFinOfCardEq hcard_j).injective heq)
    · intro i hi
      rw [Finset.mem_erase] at hi
      refine ⟨(e i).1, Finset.mem_erase.2 ⟨fun heq => hi.1 ?_, (e i).2⟩, by simp [e]⟩
      exact e.injective (Subtype.ext (heq.trans hei0.symm))
    · intro w hw
      simp only [gFin, e, Equiv.symm_apply_apply]
      rw [gRef_eq_of_take_eq G w σ (by omega) (by omega) htake_u1 le_rfl]
  · unfold aRef aNextD Fd prodOne
    rw [aRef_eq_of_take_eq G σ (by omega) (by omega) htake_u1 le_rfl,
      prd_eq_of_take_eq (by omega) (by omega) htake_u1 le_rfl,
      vtx_eq_of_take_eq (by omega) (by omega) htake_u1 le_rfl]
    have hprod : (1 + aVal) * ∏ w ∈ S.erase (vtx x u₁ (t + 1)),
        (1 + gRef d G R θ x u₁ t w σ) =
        ∏ i : Fin d, (1 + Function.update gFin i0 aVal i) := by
      rw [← Finset.mul_prod_erase univ (fun i => 1 + Function.update gFin i0 aVal i)
        (Finset.mem_univ i0)]
      simp only [Function.update_self]
      congr 1
      refine Finset.prod_bij (fun w hw => (S.equivFinOfCardEq hcard_j) ⟨w, (Finset.mem_erase.1 hw).2⟩)
        ?_ ?_ ?_ ?_
      · intro w hw
        rw [Finset.mem_erase]
        refine ⟨fun heq => (Finset.mem_erase.1 hw).1
          (congrArg Subtype.val ((S.equivFinOfCardEq hcard_j).injective heq)), Finset.mem_univ _⟩
      · intro w₁ hw₁ w₂ hw₂ heq
        exact congrArg Subtype.val ((S.equivFinOfCardEq hcard_j).injective heq)
      · intro i hi
        rw [Finset.mem_erase] at hi
        refine ⟨(e i).1, Finset.mem_erase.2 ⟨fun heq => hi.1 ?_, (e i).2⟩, by simp [e]⟩
        exact e.injective (Subtype.ext (heq.trans hei0.symm))
      · intro w hw
        have hne : (S.equivFinOfCardEq hcard_j) ⟨w, (Finset.mem_erase.1 hw).2⟩ ≠ i0 := by
          intro heq
          exact (Finset.mem_erase.1 hw).1
            (congrArg Subtype.val ((S.equivFinOfCardEq hcard_j).injective heq))
        rw [Function.update_of_ne hne]
        simp only [gFin, e, Equiv.symm_apply_apply]
        rw [gRef_eq_of_take_eq G w σ (by omega) (by omega) htake_u1 le_rfl]
    rw [hprod]

/-- Single-step second-moment contraction via [J9] at `m = 2`. -/
private lemma one_batch_sq_step {d : ℕ} (hd : 2 ≤ d)
    {δ₀ C9 Cs : ℝ} (hδ₀ : 0 < δ₀) (hC9 : 0 ≤ C9) (hCs0 : 0 ≤ Cs)
    (hCs : ∀ h : ℕ, 1 ≤ h → |(SCAng.fwd d)^[h] 0 - (SCAng.fwd d)^[h - 1] 0| ≤ Cs / Real.sqrt h)
    (hJ9_2 : ∀ (a : ℝ) (g : Fin d → ℝ), |a| ≤ δ₀ → (∀ w, |g w| ≤ δ₀) →
      |(d : ℝ)⁻¹ * ∑ v, T0D d a g v ^ (2 : ℝ) * Hm d 2 (aNextD d a g v) (g v) -
        Hm d 2 a (Fd d g)| ≤ C9 * (a ^ 2 + ∑ w, g w ^ 2))
    {c0 : ℝ} {K R : ℕ} (hc0 : 0 < c0) (hR : 1 ≤ R)
    (hR_small : (Cs / (1 - (d : ℝ)⁻¹)) / Real.sqrt R ≤ min δ₀ (1 / 2))
    (hR_H : 2 * (|alphaJ d| + |betaJ d|) * ((Cs / (1 - (d : ℝ)⁻¹)) / Real.sqrt R) ≤ 1 / 2)
    {W : V → ℝ} {O : Finset V} {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R)
    {a₀ x : V} (hadj : G.Adj a₀ x) {k j : ℕ} (hk : k < nBat R θ)
    (hj_lt : j < (batAt R θ k).len)
    {u_j : List V} (hu_j_r : u_j ∈ rtPre G a₀ x ((batAt R θ k).start + j))
    (hlive_uj : liveAt G d c0 W O R θ a₀ x u_j k) (σ : V → Bool) :
    ∑ u₁ ∈ extSet G a₀ x u_j 1,
      (d : ℝ)⁻¹ * T0Ref d G R θ a₀ x u₁ ((batAt R θ k).start + j) σ ^ 2 *
        Hm d 2 (aRef d G R θ a₀ x u₁ σ ((batAt R θ k).start + j + 1))
          (gRef d G R θ x u_j ((batAt R θ k).start + j)
            (vtx x u₁ ((batAt R θ k).start + j + 1)) σ) ≤
    (1 + 2 * C9 * ((d : ℝ) + 1) * (Cs / (1 - (d : ℝ)⁻¹)) ^ 2 / (R : ℝ)) *
      Hm d 2 (aRef d G R θ a₀ x u_j σ ((batAt R θ k).start + j))
        (bRef d G R θ a₀ x u_j ((batAt R θ k).start + j) σ) := by
  set tk := (batAt R θ k).start
  set C7 : ℝ := Cs / (1 - (d : ℝ)⁻¹) with hC7def
  set Cstep : ℝ := 2 * C9 * ((d : ℝ) + 1) * C7 ^ 2 with hCstepdef
  have hRpos : (0 : ℝ) < R := by exact_mod_cast (by omega : 0 < R)
  have hlj := (rtPre_props G hu_j_r).2.2.2.1
  have hHm_bounds : ∀ a b : ℝ, |a| ≤ C7 / Real.sqrt R → |b| ≤ C7 / Real.sqrt R →
      1 / 2 ≤ Hm d 2 a b ∧ Hm d 2 a b ≤ 3 / 2 := by
    intro a b ha hb
    unfold Hm
    have hdiff : |2 * (alphaJ d * a + betaJ d * b)| ≤ 1 / 2 := by
      calc |2 * (alphaJ d * a + betaJ d * b)|
          = 2 * |alphaJ d * a + betaJ d * b| := by rw [abs_mul, abs_of_pos two_pos]
        _ ≤ 2 * (|alphaJ d| * |a| + |betaJ d| * |b|) := by
            gcongr; exact (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
        _ ≤ 2 * (|alphaJ d| * (C7 / Real.sqrt R) + |betaJ d| * (C7 / Real.sqrt R)) := by
            gcongr
        _ = 2 * (|alphaJ d| + |betaJ d|) * (C7 / Real.sqrt R) := by ring
        _ ≤ 1 / 2 := hR_H
    have := abs_le.1 hdiff
    constructor <;> linarith
  obtain ⟨_, ha_j⟩ := ref_mem_sandI G hd hc0 hR hθ hadj hk hu_j_r (by omega) (by omega)
    hlive_uj σ
  obtain ⟨pa, hpa_mem, hpa_eq⟩ := ha_j (tk + j) le_rfl
  obtain ⟨hcard_j, hg_j, pb, hpb_mem, hpb_eq⟩ :=
    kidsF_gRef_bRef_sandI G hd hc0 hR hθ hadj hk hj_lt hu_j_r hlive_uj σ
  set S := kidsF G (prd a₀ u_j (tk + j)) (vtx x u_j (tk + j))
  let e := (S.equivFinOfCardEq hcard_j).symm
  set aVal : ℝ := aRef d G R θ a₀ x u_j σ (tk + j)
  let gFin : Fin d → ℝ := fun i => gRef d G R θ x u_j (tk + j) (e i).1 σ
  have ha_bd : |aVal| ≤ C7 / Real.sqrt R := by
    rw [show aVal = normMsg d pa from hpa_eq]
    exact abs_normMsg_le_of_mem_sandI hd hCs hR hpa_mem
  have hg_bd : ∀ i : Fin d, |gFin i| ≤ C7 / Real.sqrt R := fun i => by
    obtain ⟨pg, hpg_mem, hpg_eq⟩ := hg_j (e i).1 (e i).2
    rw [show gFin i = normMsg d pg from hpg_eq]
    exact abs_normMsg_le_of_mem_sandI hd hCs hR hpg_mem
  have hFd_eq : Fd d gFin = bRef d G R θ a₀ x u_j (tk + j) σ := by
    unfold Fd bRef prodOne
    have hp : ∏ i : Fin d, (1 + gFin i) =
        ∏ w ∈ S, (1 + gRef d G R θ x u_j (tk + j) w σ) := by
      rw [← Finset.prod_coe_sort S (fun w => 1 + gRef d G R θ x u_j (tk + j) w σ)]
      exact Equiv.prod_comp e (fun w : {w // w ∈ S} => 1 + gRef d G R θ x u_j (tk + j) w.1 σ)
    rw [hp]
  have hb_bd : |Fd d gFin| ≤ C7 / Real.sqrt R := by
    rw [hFd_eq, hpb_eq]
    exact abs_normMsg_le_of_mem_sandI hd hCs hR hpb_mem
  have hmatch : ∀ u₁ ∈ extSet G a₀ x u_j 1,
      ∃ i : Fin d, (e i).1 = vtx x u₁ (tk + j + 1) ∧
        T0Ref d G R θ a₀ x u₁ (tk + j) σ = T0D d aVal gFin i ∧
        aRef d G R θ a₀ x u₁ σ (tk + j + 1) = aNextD d aVal gFin i := fun u₁ hu₁ =>
    one_batch_match_T0D G hu_j_r hcard_j σ hu₁
  have hterm_nn : ∀ i : Fin d,
      0 ≤ T0D d aVal gFin i ^ 2 * Hm d 2 (aNextD d aVal gFin i) (gFin i) := fun i => by
    have hpf : ∀ r : Fin d, ∃ p ∈ SCAng.sandI d R, Function.update gFin i aVal r = normMsg d p := by
      intro r
      by_cases hr : r = i
      · subst hr; simp only [Function.update_self]; exact ⟨pa, hpa_mem, hpa_eq⟩
      · rw [Function.update_of_ne hr]; exact hg_j (e r).1 (e r).2
    choose pf hpf_mem hpf_eq using hpf
    have ha_next_bd : |aNextD d aVal gFin i| ≤ C7 / Real.sqrt R := by
      have : aNextD d aVal gFin i = normMsg d (SCAng.fwdV (lamc d) pf) := by
        unfold aNextD Fd; simp_rw [hpf_eq]
        exact normMsg_fwdV hd pf fun r => (sandI_mem_unit hd (hpf_mem r)).2
      rw [this]
      exact abs_normMsg_le_of_mem_sandI hd hCs hR (fwdV_mem_sandI hd hR hpf_mem)
    have hHm_lo := (hHm_bounds _ _ ha_next_bd (hg_bd i)).1
    exact mul_nonneg (sq_nonneg _) (by linarith)
  have hsum_le_fin : ∑ u₁ ∈ extSet G a₀ x u_j 1,
        (d : ℝ)⁻¹ * T0Ref d G R θ a₀ x u₁ (tk + j) σ ^ 2 *
          Hm d 2 (aRef d G R θ a₀ x u₁ σ (tk + j + 1))
            (gRef d G R θ x u_j (tk + j) (vtx x u₁ (tk + j + 1)) σ) ≤
      (d : ℝ)⁻¹ * ∑ i : Fin d,
        T0D d aVal gFin i ^ 2 * Hm d 2 (aNextD d aVal gFin i) (gFin i) := by
    rw [Finset.mul_sum]
    let f : List V → Fin d := fun u₁ =>
      if h : vtx x u₁ (tk + j + 1) ∈ S then (S.equivFinOfCardEq hcard_j) ⟨_, h⟩
      else ⟨0, by omega⟩
    have hf_inj : Set.InjOn f (extSet G a₀ x u_j 1 : Set (List V)) := by
      intro u₁ h1 u₂ h2 heq
      obtain ⟨i₁, hi₁, _, _⟩ := hmatch u₁ h1
      obtain ⟨i₂, hi₂, _, _⟩ := hmatch u₂ h2
      have hmem1 : vtx x u₁ (tk + j + 1) ∈ S := by rw [← hi₁]; exact (e i₁).2
      have hmem2 : vtx x u₂ (tk + j + 1) ∈ S := by rw [← hi₂]; exact (e i₂).2
      simp only [f, dif_pos hmem1, dif_pos hmem2] at heq
      have hv_eq : vtx x u₁ (tk + j + 1) = vtx x u₂ (tk + j + 1) :=
        congrArg Subtype.val ((S.equivFinOfCardEq hcard_j).injective heq)
      rw [Finset.mem_coe, extSet, Finset.mem_filter] at h1 h2
      obtain ⟨h1r, s₁, hs₁⟩ := h1
      obtain ⟨h2r, s₂, hs₂⟩ := h2
      have hl1 := (rtPre_props G h1r).2.2.2.1
      have hl2 := (rtPre_props G h2r).2.2.2.1
      have hs1l : s₁.length = 1 := by
        have := congrArg List.length hs₁
        simp only [List.length_append] at this
        omega
      have hs2l : s₂.length = 1 := by
        have := congrArg List.length hs₂
        simp only [List.length_append] at this
        omega
      obtain ⟨v₁, rfl⟩ := List.length_eq_one_iff.1 hs1l
      obtain ⟨v₂, rfl⟩ := List.length_eq_one_iff.1 hs2l
      rw [← hs₁, ← hs₂] at hv_eq ⊢
      have h1e : vtx x (u_j ++ [v₁]) (tk + j + 1) = v₁ := by
        rw [vtx_eq_getElem (by simp [hlj]),
          ← getLastD_eq_getElem_of_length x (by simp [hlj] : (u_j ++ [v₁]).length = tk + j + 1 + 1)]
        simp
      have h2e : vtx x (u_j ++ [v₂]) (tk + j + 1) = v₂ := by
        rw [vtx_eq_getElem (by simp [hlj]),
          ← getLastD_eq_getElem_of_length x (by simp [hlj] : (u_j ++ [v₂]).length = tk + j + 1 + 1)]
        simp
      rw [h1e, h2e] at hv_eq
      rw [hv_eq]
    let term : Fin d → ℝ := fun i =>
      (d : ℝ)⁻¹ * (T0D d aVal gFin i ^ 2 * Hm d 2 (aNextD d aVal gFin i) (gFin i))
    have hstep1 : ∑ u₁ ∈ extSet G a₀ x u_j 1,
          (d : ℝ)⁻¹ * T0Ref d G R θ a₀ x u₁ (tk + j) σ ^ 2 *
            Hm d 2 (aRef d G R θ a₀ x u₁ σ (tk + j + 1))
              (gRef d G R θ x u_j (tk + j) (vtx x u₁ (tk + j + 1)) σ) =
        ∑ u₁ ∈ extSet G a₀ x u_j 1, term (f u₁) := by
      refine Finset.sum_congr rfl fun u₁ hu₁ => ?_
      obtain ⟨i, hi, hT, hA⟩ := hmatch u₁ hu₁
      have hmem : vtx x u₁ (tk + j + 1) ∈ S := by rw [← hi]; exact (e i).2
      have hfi : f u₁ = i := by
        simp only [f, dif_pos hmem]
        exact ((S.equivFinOfCardEq hcard_j).eq_symm_apply).1 (Subtype.ext hi.symm)
      dsimp only [term]
      rw [hfi, hT, hA, ← hi]; ring
    have hstep2 : ∑ u₁ ∈ extSet G a₀ x u_j 1, term (f u₁) =
        ∑ i ∈ (extSet G a₀ x u_j 1).image f, term i :=
      (Finset.sum_image (f := term) (g := f) (fun a ha b hb h => hf_inj ha hb h)).symm
    have hstep3 : ∑ i ∈ (extSet G a₀ x u_j 1).image f, term i ≤ ∑ i : Fin d, term i :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ =>
        mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg d)) (hterm_nn i)
    exact (hstep1.trans hstep2).trans_le hstep3
  have hJ9_step := hJ9_2 aVal gFin (ha_bd.trans (hR_small.trans (min_le_left _ _)))
    (fun i => (hg_bd i).trans (hR_small.trans (min_le_left _ _)))
  have hrpow_eq : ∀ i : Fin d, T0D d aVal gFin i ^ (2 : ℝ) = T0D d aVal gFin i ^ (2 : ℕ) :=
    fun i => Real.rpow_two _
  simp only [hrpow_eq] at hJ9_step
  have hHm_lo : 1 / 2 ≤ Hm d 2 aVal (Fd d gFin) := (hHm_bounds _ _ ha_bd hb_bd).1
  have hquad : C9 * (aVal ^ 2 + ∑ i : Fin d, gFin i ^ 2) ≤
      (Cstep / (R : ℝ)) * Hm d 2 aVal (Fd d gFin) := by
    have ha2 : aVal ^ 2 ≤ C7 ^ 2 / (R : ℝ) := by
      have := pow_le_pow_left₀ (abs_nonneg _) ha_bd 2
      rwa [sq_abs, div_pow, Real.sq_sqrt hRpos.le] at this
    have hg2 : ∑ i : Fin d, gFin i ^ 2 ≤ (d : ℝ) * (C7 ^ 2 / (R : ℝ)) := by
      calc ∑ i : Fin d, gFin i ^ 2
          ≤ ∑ _i : Fin d, (C7 ^ 2 / (R : ℝ)) := Finset.sum_le_sum fun i _ => by
            have := pow_le_pow_left₀ (abs_nonneg _) (hg_bd i) 2
            rwa [sq_abs, div_pow, Real.sq_sqrt hRpos.le] at this
        _ = (d : ℝ) * (C7 ^ 2 / (R : ℝ)) := by simp
    have hsum_bd : aVal ^ 2 + ∑ i : Fin d, gFin i ^ 2 ≤ ((d : ℝ) + 1) * C7 ^ 2 / (R : ℝ) := by
      have : C7 ^ 2 / (R : ℝ) + (d : ℝ) * (C7 ^ 2 / (R : ℝ)) =
          ((d : ℝ) + 1) * C7 ^ 2 / (R : ℝ) := by ring
      linarith
    have h1 : C9 * (aVal ^ 2 + ∑ i : Fin d, gFin i ^ 2) ≤
        C9 * (((d : ℝ) + 1) * C7 ^ 2 / (R : ℝ)) :=
      mul_le_mul_of_nonneg_left hsum_bd hC9
    have h2 : C9 * (((d : ℝ) + 1) * C7 ^ 2 / (R : ℝ)) = (Cstep / (R : ℝ)) * (1 / 2) := by
      rw [hCstepdef]; ring
    have h3 : (Cstep / (R : ℝ)) * (1 / 2) ≤ (Cstep / (R : ℝ)) * Hm d 2 aVal (Fd d gFin) :=
      mul_le_mul_of_nonneg_left hHm_lo (by positivity)
    linarith
  have havg_le : (d : ℝ)⁻¹ * ∑ i : Fin d,
        T0D d aVal gFin i ^ 2 * Hm d 2 (aNextD d aVal gFin i) (gFin i) ≤
      (1 + Cstep / (R : ℝ)) * Hm d 2 aVal (Fd d gFin) := by
    have := (abs_le.1 hJ9_step).2
    linarith
  rw [← hFd_eq]
  exact hsum_le_fin.trans havg_le

/-- One-batch second-moment bound via [J9] at `m = 2`. -/
private lemma one_batch_sq_bound {d : ℕ} (hd : 2 ≤ d)
    {δ₀ C9 Cs : ℝ} (hδ₀ : 0 < δ₀) (hC9 : 0 ≤ C9) (hCs0 : 0 ≤ Cs)
    (hCs : ∀ h : ℕ, 1 ≤ h → |(SCAng.fwd d)^[h] 0 - (SCAng.fwd d)^[h - 1] 0| ≤ Cs / Real.sqrt h)
    (hJ9_2 : ∀ (a : ℝ) (g : Fin d → ℝ), |a| ≤ δ₀ → (∀ w, |g w| ≤ δ₀) →
      |(d : ℝ)⁻¹ * ∑ v, T0D d a g v ^ (2 : ℝ) * Hm d 2 (aNextD d a g v) (g v) -
        Hm d 2 a (Fd d g)| ≤ C9 * (a ^ 2 + ∑ w, g w ^ 2))
    {c0 : ℝ} {K R : ℕ} (hc0 : 0 < c0) (hR : 1 ≤ R)
    (hR_small : (Cs / (1 - (d : ℝ)⁻¹)) / Real.sqrt R ≤ min δ₀ (1 / 2))
    (hR_H : 2 * (|alphaJ d| + |betaJ d|) * ((Cs / (1 - (d : ℝ)⁻¹)) / Real.sqrt R) ≤ 1 / 2)
    {W : V → ℝ} {O : Finset V} {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R)
    {a₀ x : V} (hadj : G.Adj a₀ x) {k : ℕ} (hk : k < nBat R θ)
    {u : List V} (hu : u ∈ rtPre G a₀ x (batAt R θ k).start)
    (hlive : liveAt G d c0 W O R θ a₀ x u k) (σ : V → Bool) :
    ∑ u_end ∈ extSet G a₀ x u (batAt R θ k).len, ((d : ℝ)⁻¹) ^ (batAt R θ k).len *
        (∏ s ∈ Ico (batAt R θ k).start ((batAt R θ k).start + (batAt R θ k).len),
          T0Ref d G R θ a₀ x u_end s σ ^ 2) ≤
      4 * Real.exp (2 * C9 * ((d : ℝ) + 1) * (Cs / (1 - (d : ℝ)⁻¹)) ^ 2) := by
  set tk := (batAt R θ k).start
  set l := (batAt R θ k).len
  have hkb := batAt_bounds hc0 hR hθ hk
  set C7 : ℝ := Cs / (1 - (d : ℝ)⁻¹) with hC7def
  set Cstep : ℝ := 2 * C9 * ((d : ℝ) + 1) * C7 ^ 2 with hCstepdef
  have hC7_nn : 0 ≤ C7 := by
    have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
    have : (d : ℝ)⁻¹ ≤ 1 / 2 := by
      rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by positivity) hd'
    exact div_nonneg hCs0 (by linarith)
  have hCstep_nn : 0 ≤ Cstep := by positivity
  have hRpos : (0 : ℝ) < R := by exact_mod_cast (by omega : 0 < R)
  have hHm_bounds : ∀ a b : ℝ, |a| ≤ C7 / Real.sqrt R → |b| ≤ C7 / Real.sqrt R →
      1 / 2 ≤ Hm d 2 a b ∧ Hm d 2 a b ≤ 3 / 2 := by
    intro a b ha hb
    unfold Hm
    have hdiff : |2 * (alphaJ d * a + betaJ d * b)| ≤ 1 / 2 := by
      calc |2 * (alphaJ d * a + betaJ d * b)|
          = 2 * |alphaJ d * a + betaJ d * b| := by rw [abs_mul, abs_of_pos two_pos]
        _ ≤ 2 * (|alphaJ d| * |a| + |betaJ d| * |b|) := by
            gcongr; exact (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
        _ ≤ 2 * (|alphaJ d| * (C7 / Real.sqrt R) + |betaJ d| * (C7 / Real.sqrt R)) := by
            gcongr
        _ = 2 * (|alphaJ d| + |betaJ d|) * (C7 / Real.sqrt R) := by ring
        _ ≤ 1 / 2 := hR_H
    have := abs_le.1 hdiff
    constructor <;> linarith
  have hmain : ∀ m ≤ l, ∀ u_j ∈ extSet G a₀ x u (l - m),
      ∑ u_end ∈ extSet G a₀ x u_j m, ((d : ℝ)⁻¹) ^ m *
          (∏ s ∈ Ico (tk + (l - m)) (tk + l), T0Ref d G R θ a₀ x u_end s σ ^ 2) *
          Hm d 2 (aRef d G R θ a₀ x u_end σ (tk + l))
            (gRef d G R θ x u_end (tk + l - 1) (vtx x u_end (tk + l)) σ) ≤
        (1 + Cstep / (R : ℝ)) ^ m *
          Hm d 2 (aRef d G R θ a₀ x u_j σ (tk + (l - m)))
            (if m = 0 then gRef d G R θ x u_j (tk + l - 1) (vtx x u_j (tk + l)) σ
             else bRef d G R θ a₀ x u_j (tk + (l - m)) σ) := by
    intro m
    induction m with
    | zero =>
      intro _ u_j hu_j
      have hu_j_r : u_j ∈ rtPre G a₀ x (tk + l) := by
        have h := (Finset.mem_filter.1 hu_j).1
        have hlu := (rtPre_props G hu).2.2.2.1
        simpa [hlu, Nat.sub_zero] using h
      have hext0 : extSet G a₀ x u_j 0 = {u_j} := by
        ext u'
        rw [Finset.mem_singleton, extSet, Finset.mem_filter]
        have hlj := (rtPre_props G hu_j_r).2.2.2.1
        constructor
        · rintro ⟨hu'r, suf, hsuf⟩
          have hl' := (rtPre_props G hu'r).2.2.2.1
          have hs0 : suf = [] := List.eq_nil_of_length_eq_zero (by
            have := congrArg List.length hsuf
            simp only [List.length_append] at this
            omega)
          rw [hs0, List.append_nil] at hsuf; exact hsuf.symm
        · rintro rfl; exact ⟨by simpa [hlj] using hu_j_r, List.prefix_refl _⟩
      rw [hext0]; simp
    | succ m ih =>
      intro hm u_j hu_j
      set j := l - (m + 1)
      have hj_lt : j < l := by omega
      have hsub_eq : l - m = j + 1 := by omega
      have hlu := (rtPre_props G hu).2.2.2.1
      have hu_j_r : u_j ∈ rtPre G a₀ x (tk + j) := by
        simpa [hlu] using (Finset.mem_filter.1 hu_j).1
      have hlj := (rtPre_props G hu_j_r).2.2.2.1
      have htake_uj : u_j.take (tk + 1) = u.take (tk + 1) := by
        obtain ⟨suf, hsuf⟩ := (Finset.mem_filter.1 hu_j).2
        rw [← hsuf, List.take_append_of_le_length (by omega)]
      have hlive_uj : liveAt G d c0 W O R θ a₀ x u_j k :=
        (liveAt_iff_of_take_eq G hc0 hR hθ (by omega) (by omega) htake_uj hk le_rfl).2 hlive
      rw [show m + 1 = 1 + m by omega, extSet_split G hu_j_r]
      have hsplit_inner : ∀ u₁ ∈ extSet G a₀ x u_j 1,
          ∑ u_end ∈ extSet G a₀ x u₁ m, ((d : ℝ)⁻¹) ^ (1 + m) *
              (∏ s ∈ Ico (tk + j) (tk + l), T0Ref d G R θ a₀ x u_end s σ ^ 2) *
              Hm d 2 (aRef d G R θ a₀ x u_end σ (tk + l))
                (gRef d G R θ x u_end (tk + l - 1) (vtx x u_end (tk + l)) σ) ≤
            (1 + Cstep / (R : ℝ)) ^ m *
              ((d : ℝ)⁻¹ * T0Ref d G R θ a₀ x u₁ (tk + j) σ ^ 2 *
                Hm d 2 (aRef d G R θ a₀ x u₁ σ (tk + j + 1))
                  (gRef d G R θ x u_j (tk + j) (vtx x u₁ (tk + j + 1)) σ)) := by
        intro u₁ hu₁
        have hu1_r : u₁ ∈ rtPre G a₀ x (tk + j + 1) := by
          simpa [hlj] using (Finset.mem_filter.1 hu₁).1
        have hl1 := (rtPre_props G hu1_r).2.2.2.1
        have hu1_ext : u₁ ∈ extSet G a₀ x u (l - m) := by
          rw [extSet, Finset.mem_filter]
          exact ⟨by simpa [hlu, hsub_eq, add_assoc] using hu1_r,
            (Finset.mem_filter.1 hu_j).2.trans (Finset.mem_filter.1 hu₁).2⟩
        have htake_u1 : u₁.take (tk + 1) = u.take (tk + 1) := by
          obtain ⟨suf, hsuf⟩ := (Finset.mem_filter.1 hu1_ext).2
          rw [← hsuf, List.take_append_of_le_length (by omega)]
        have hlive_u1 : liveAt G d c0 W O R θ a₀ x u₁ k :=
          (liveAt_iff_of_take_eq G hc0 hR hθ (by omega) (by omega) htake_u1 hk le_rfl).2 hlive
        have htake_u1_j : u₁.take (tk + j + 1) = u_j.take (tk + j + 1) := by
          obtain ⟨suf, hsuf⟩ := (Finset.mem_filter.1 hu₁).2
          rw [← hsuf, List.take_append_of_le_length (by omega)]
        have hrew : ∑ u_end ∈ extSet G a₀ x u₁ m, ((d : ℝ)⁻¹) ^ (1 + m) *
              (∏ s ∈ Ico (tk + j) (tk + l), T0Ref d G R θ a₀ x u_end s σ ^ 2) *
              Hm d 2 (aRef d G R θ a₀ x u_end σ (tk + l))
                (gRef d G R θ x u_end (tk + l - 1) (vtx x u_end (tk + l)) σ) =
            (d : ℝ)⁻¹ * T0Ref d G R θ a₀ x u₁ (tk + j) σ ^ 2 *
              ∑ u_end ∈ extSet G a₀ x u₁ m, ((d : ℝ)⁻¹) ^ m *
                (∏ s ∈ Ico (tk + j + 1) (tk + l), T0Ref d G R θ a₀ x u_end s σ ^ 2) *
                Hm d 2 (aRef d G R θ a₀ x u_end σ (tk + l))
                  (gRef d G R θ x u_end (tk + l - 1) (vtx x u_end (tk + l)) σ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun u_end hu_end => ?_
          have hu_end_r : u_end ∈ rtPre G a₀ x (tk + l) := by
            have := (Finset.mem_filter.1 hu_end).1
            simpa [hl1, show tk + j + 1 + m = tk + l by omega] using this
          have hle := (rtPre_props G hu_end_r).2.2.2.1
          have htake_e : u_end.take (tk + j + 1 + 1) = u₁.take (tk + j + 1 + 1) := by
            obtain ⟨suf, hsuf⟩ := (Finset.mem_filter.1 hu_end).2
            rw [← hsuf, List.take_append_of_le_length (by omega)]
          have hT0 : T0Ref d G R θ a₀ x u_end (tk + j) σ = T0Ref d G R θ a₀ x u₁ (tk + j) σ :=
            T0Ref_eq_of_take_eq G σ (T := tk + j + 1) (by omega) (by omega) htake_e le_rfl
          have hprod_split : ∏ s ∈ Ico (tk + j) (tk + l), T0Ref d G R θ a₀ x u_end s σ ^ 2 =
              T0Ref d G R θ a₀ x u_end (tk + j) σ ^ 2 *
                ∏ s ∈ Ico (tk + j + 1) (tk + l), T0Ref d G R θ a₀ x u_end s σ ^ 2 := by
            rw [← Finset.prod_Ico_consecutive _ (by omega : tk + j ≤ tk + j + 1)
              (by omega : tk + j + 1 ≤ tk + l), Nat.Ico_succ_singleton, Finset.prod_singleton]
          rw [hprod_split, hT0, pow_add, pow_one]
          ring
        rw [hrew]
        have hih := ih (by omega) u₁ hu1_ext
        have harg : (if m = 0 then gRef d G R θ x u₁ (tk + l - 1) (vtx x u₁ (tk + l)) σ
            else bRef d G R θ a₀ x u₁ (tk + (l - m)) σ) =
            gRef d G R θ x u_j (tk + j) (vtx x u₁ (tk + j + 1)) σ := by
          split_ifs with hm0
          · subst hm0
            have h1 : tk + l - 1 = tk + j := by omega
            have h2 : tk + l = tk + j + 1 := by omega
            rw [h1, h2]
            exact gRef_eq_of_take_eq G _ σ (T := tk + j) (by omega) (by omega) htake_u1_j le_rfl
          · rw [hsub_eq, show tk + (j + 1) = (tk + j) + 1 by omega]
            have hb := bRef_succ_eq_gRef G hd hc0 hR hθ hadj hk hu1_r le_rfl (by omega)
              (by omega) hlive_u1 σ
            rw [hb]
            exact gRef_eq_of_take_eq G _ σ (T := tk + j) (by omega) (by omega) htake_u1_j le_rfl
        rw [harg, hsub_eq, show tk + (j + 1) = tk + j + 1 by omega] at hih
        calc (d : ℝ)⁻¹ * T0Ref d G R θ a₀ x u₁ (tk + j) σ ^ 2 * _
            ≤ (d : ℝ)⁻¹ * T0Ref d G R θ a₀ x u₁ (tk + j) σ ^ 2 *
                ((1 + Cstep / (R : ℝ)) ^ m *
                  Hm d 2 (aRef d G R θ a₀ x u₁ σ (tk + j + 1))
                    (gRef d G R θ x u_j (tk + j) (vtx x u₁ (tk + j + 1)) σ)) :=
              mul_le_mul_of_nonneg_left hih (by positivity)
          _ = _ := by ring
      have hstep := one_batch_sq_step G hd hδ₀ hC9 hCs0 hCs hJ9_2 hc0 hR hR_small hR_H hθ hadj
        hk hj_lt hu_j_r hlive_uj σ
      rw [if_neg (by omega : 1 + m ≠ 0)]
      calc ∑ u₁ ∈ extSet G a₀ x u_j 1, _
          ≤ ∑ u₁ ∈ extSet G a₀ x u_j 1, (1 + Cstep / (R : ℝ)) ^ m *
              ((d : ℝ)⁻¹ * T0Ref d G R θ a₀ x u₁ (tk + j) σ ^ 2 *
                Hm d 2 (aRef d G R θ a₀ x u₁ σ (tk + j + 1))
                  (gRef d G R θ x u_j (tk + j) (vtx x u₁ (tk + j + 1)) σ)) :=
            Finset.sum_le_sum hsplit_inner
        _ = (1 + Cstep / (R : ℝ)) ^ m * ∑ u₁ ∈ extSet G a₀ x u_j 1,
              (d : ℝ)⁻¹ * T0Ref d G R θ a₀ x u₁ (tk + j) σ ^ 2 *
                Hm d 2 (aRef d G R θ a₀ x u₁ σ (tk + j + 1))
                  (gRef d G R θ x u_j (tk + j) (vtx x u₁ (tk + j + 1)) σ) :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ (1 + Cstep / (R : ℝ)) ^ m * ((1 + Cstep / (R : ℝ)) *
              Hm d 2 (aRef d G R θ a₀ x u_j σ (tk + j))
                (bRef d G R θ a₀ x u_j (tk + j) σ)) :=
            mul_le_mul_of_nonneg_left hstep (by positivity)
        _ = (1 + Cstep / (R : ℝ)) ^ (1 + m) *
              Hm d 2 (aRef d G R θ a₀ x u_j σ (tk + j))
                (bRef d G R θ a₀ x u_j (tk + j) σ) := by
            rw [pow_add, pow_one]; ring
  have hu_ext0 : u ∈ extSet G a₀ x u (l - l) := by
    rw [Nat.sub_self, extSet, Finset.mem_filter]
    have hlu := (rtPre_props G hu).2.2.2.1
    exact ⟨by simpa [hlu] using hu, List.prefix_refl _⟩
  have htop := hmain l le_rfl u hu_ext0
  rw [Nat.sub_self, add_zero, if_neg (by omega : l ≠ 0)] at htop
  have hlu := (rtPre_props G hu).2.2.2.1
  have h_end_lo : ∀ u_end ∈ extSet G a₀ x u l,
      1 / 2 ≤ Hm d 2 (aRef d G R θ a₀ x u_end σ (tk + l))
        (gRef d G R θ x u_end (tk + l - 1) (vtx x u_end (tk + l)) σ) := by
    intro u_end hu_end
    have hu_end_r : u_end ∈ rtPre G a₀ x (tk + l) := by
      simpa [hlu] using (Finset.mem_filter.1 hu_end).1
    have hle := (rtPre_props G hu_end_r).2.2.2.1
    have htake_e : u_end.take (tk + 1) = u.take (tk + 1) := by
      obtain ⟨suf, hsuf⟩ := (Finset.mem_filter.1 hu_end).2
      rw [← hsuf, List.take_append_of_le_length (by omega)]
    have hlive_e : liveAt G d c0 W O R θ a₀ x u_end k :=
      (liveAt_iff_of_take_eq G hc0 hR hθ (by omega) (by omega) htake_e hk le_rfl).2 hlive
    obtain ⟨hstep_e, ha_e⟩ := ref_mem_sandI G hd hc0 hR hθ hadj hk hu_end_r (by omega) le_rfl
      hlive_e σ
    obtain ⟨pa, hpa_m, hpa_e⟩ := ha_e (tk + l) le_rfl
    have hv_e : vtx x u_end (tk + l) ∈ kidsF G (prd a₀ u_end (tk + l - 1))
        (vtx x u_end (tk + l - 1)) := by
      have := rtPre_next_mem_kidsF G hu_end_r (t := tk + l - 1) (by omega)
      simpa [show tk + l - 1 + 1 = tk + l by omega] using this
    obtain ⟨pg, hpg_m, hpg_e⟩ := (hstep_e (tk + l - 1) (by omega)).2.1 _ hv_e
    exact (hHm_bounds _ _
      (by rw [hpa_e]; exact abs_normMsg_le_of_mem_sandI hd hCs hR hpa_m)
      (by rw [hpg_e]; exact abs_normMsg_le_of_mem_sandI hd hCs hR hpg_m)).1
  have h_start_bd : 1 / 2 ≤ Hm d 2 (aRef d G R θ a₀ x u σ tk) (bRef d G R θ a₀ x u tk σ) ∧
      Hm d 2 (aRef d G R θ a₀ x u σ tk) (bRef d G R θ a₀ x u tk σ) ≤ 2 := by
    obtain ⟨_, ha_u⟩ := ref_mem_sandI G hd hc0 hR hθ hadj hk hu le_rfl (by omega) hlive σ
    obtain ⟨pa, hpa_m, hpa_e⟩ := ha_u tk le_rfl
    obtain ⟨_, _, pb, hpb_m, hpb_e⟩ :=
      kidsF_gRef_bRef_sandI G hd hc0 hR hθ hadj hk (j := 0) (by omega) (by simpa using hu) hlive σ
    rw [add_zero] at hpb_e
    have hbd := hHm_bounds (aRef d G R θ a₀ x u σ tk) (bRef d G R θ a₀ x u tk σ)
      (by rw [hpa_e]; exact abs_normMsg_le_of_mem_sandI hd hCs hR hpa_m)
      (by rw [hpb_e]; exact abs_normMsg_le_of_mem_sandI hd hCs hR hpb_m)
    exact ⟨hbd.1, by linarith [hbd.2]⟩
  have hexp_le : (1 + Cstep / (R : ℝ)) ^ l ≤ Real.exp Cstep := by
    calc (1 + Cstep / (R : ℝ)) ^ l
        ≤ (1 + Cstep / (R : ℝ)) ^ R :=
          pow_le_pow_right₀ (by linarith [div_nonneg hCstep_nn hRpos.le]) hkb.2.1
      _ ≤ (Real.exp (Cstep / (R : ℝ))) ^ R :=
          pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (Cstep / (R : ℝ))]) R
      _ = Real.exp ((R : ℝ) * (Cstep / (R : ℝ))) := by rw [← Real.exp_nat_mul]
      _ = Real.exp Cstep := by field_simp [hRpos.ne']
  have h1 : (1 / 2 : ℝ) * ∑ u_end ∈ extSet G a₀ x u l, ((d : ℝ)⁻¹) ^ l *
        (∏ s ∈ Ico tk (tk + l), T0Ref d G R θ a₀ x u_end s σ ^ 2) ≤
      ∑ u_end ∈ extSet G a₀ x u l, ((d : ℝ)⁻¹) ^ l *
        (∏ s ∈ Ico tk (tk + l), T0Ref d G R θ a₀ x u_end s σ ^ 2) *
        Hm d 2 (aRef d G R θ a₀ x u_end σ (tk + l))
          (gRef d G R θ x u_end (tk + l - 1) (vtx x u_end (tk + l)) σ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun u_end hu_end => ?_
    rw [mul_comm (1 / 2 : ℝ)]
    exact mul_le_mul_of_nonneg_left (h_end_lo u_end hu_end)
      (mul_nonneg (by positivity) (Finset.prod_nonneg fun _ _ => sq_nonneg _))
  have h2 : (1 + Cstep / (R : ℝ)) ^ l *
      Hm d 2 (aRef d G R θ a₀ x u σ tk) (bRef d G R θ a₀ x u tk σ) ≤ 2 * Real.exp Cstep := by
    calc _ ≤ Real.exp Cstep * 2 :=
          mul_le_mul hexp_le h_start_bd.2 (by linarith [h_start_bd.1]) (Real.exp_pos _).le
      _ = 2 * Real.exp Cstep := by ring
  linarith

end j7_j9

/-! ## Section 5: Multi-batch / block `Jm` bounds (pointwise and second moment) -/

section jm_bounds

open Classical

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

private lemma mul_exp_neg_le' {κ R : ℝ} (hκ : 0 < κ) (hR : 0 ≤ R) :
    R * Real.exp (-(κ * R)) ≤ 1 / κ := by
  have h1 : κ * R ≤ Real.exp (κ * R) := by linarith [Real.add_one_le_exp (κ * R)]
  rw [Real.exp_neg, le_div_iff₀ hκ]
  calc R * (Real.exp (κ * R))⁻¹ * κ = (κ * R) * (Real.exp (κ * R))⁻¹ := by ring
    _ ≤ Real.exp (κ * R) * (Real.exp (κ * R))⁻¹ :=
        mul_le_mul_of_nonneg_right h1 (inv_nonneg.2 (Real.exp_pos _).le)
    _ = 1 := mul_inv_cancel₀ (Real.exp_pos _).ne'

private lemma exp_sqrt_sub_lin_le' {α β R : ℝ} (hα : 0 < α) (hR : 0 ≤ R) :
    Real.exp (β * Real.sqrt R - α * R) ≤ Real.exp (β ^ 2 / (4 * α)) := by
  apply Real.exp_le_exp.2
  have hsq : 0 ≤ (Real.sqrt α * Real.sqrt R - β / (2 * Real.sqrt α)) ^ 2 := sq_nonneg _
  have h1 : Real.sqrt α ^ 2 = α := Real.sq_sqrt hα.le
  have h2 : Real.sqrt R ^ 2 = R := Real.sq_sqrt hR
  have hα0 : Real.sqrt α ≠ 0 := (Real.sqrt_pos.2 hα).ne'
  have hexp : (Real.sqrt α * Real.sqrt R - β / (2 * Real.sqrt α)) ^ 2 =
      α * R - β * Real.sqrt R + β ^ 2 / (4 * α) := by
    calc (Real.sqrt α * Real.sqrt R - β / (2 * Real.sqrt α)) ^ 2
        = Real.sqrt α ^ 2 * Real.sqrt R ^ 2 -
            2 * (Real.sqrt α * Real.sqrt R) * (β / (2 * Real.sqrt α)) +
            β ^ 2 / (4 * Real.sqrt α ^ 2) := by ring
      _ = α * R - β * Real.sqrt R + β ^ 2 / (4 * α) := by
          rw [h1, h2]
          have hmid : 2 * (Real.sqrt α * Real.sqrt R) * (β / (2 * Real.sqrt α)) =
              β * Real.sqrt R := by field_simp [hα0]
          rw [hmid]
  linarith

private def batEnd {K NB : ℕ} (R : ℕ) (θ : RPar K NB) (k : ℕ) : ℕ :=
  if k < nBat R θ then (batAt R θ k).start else totLen θ

private lemma batEnd_kStart {c0 : ℝ} {K R : ℕ} (hc0 : 0 < c0) (hc0h : c0 ≤ 1 / 2) (hR : 2 ≤ R)
    {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R) {h : ℕ} (hh : h ≤ K) :
    batEnd R θ (kStart R θ h) = blkStart θ h := by
  unfold batEnd
  rcases hh.lt_or_eq with hlt | rfl
  · have hk := batAt_kStart hc0 hc0h hR hθ ⟨h, hlt⟩
    rw [if_pos hk.1, hk.2.2]
  · rw [← nBat_eq_kStart, if_neg (lt_irrefl _)]; rfl

private lemma batEnd_succ {c0 : ℝ} {K R : ℕ} (hc0 : 0 < c0) (hR : 1 ≤ R)
    {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R) {k : ℕ} (hk : k < nBat R θ) :
    batEnd R θ (k + 1) = (batAt R θ k).start + (batAt R θ k).len := by
  have hc := batches_contig hc0 hR hθ
  unfold batEnd
  split_ifs with hk1
  · rw [batAt_eq_getElem R θ hk, batAt_eq_getElem R θ hk1]
    exact (hc.step k hk1).symm
  · have hlast : k = nBat R θ - 1 := by omega
    have hnb : nBat R θ = (batches R θ).length := rfl
    rw [hlast, batAt_eq_getElem R θ (by omega)]
    exact (hc.last_end (by omega)).symm

private lemma batEnd_mono {c0 : ℝ} {K R : ℕ} (hc0 : 0 < c0) (hR : 1 ≤ R)
    {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R) {k₁ k₂ : ℕ}
    (h12 : k₁ ≤ k₂) (hk2 : k₂ ≤ nBat R θ) :
    batEnd R θ k₁ ≤ batEnd R θ k₂ := by
  have hc := batches_contig hc0 hR hθ
  have hnb : nBat R θ = (batches R θ).length := rfl
  unfold batEnd
  split_ifs with h1 h2
  · rw [batAt_eq_getElem R θ h1, batAt_eq_getElem R θ h2]
    exact hc.mono_start h1 h2 h12
  · have hlast := hc.last_end (by omega : 0 < (batches R θ).length)
    have hle := hc.mono_start h1 (by omega : (batches R θ).length - 1 < (batches R θ).length)
      (by omega)
    rw [batAt_eq_getElem R θ h1]; omega
  · omega
  · exact le_rfl

private lemma kStart_mono {K NB : ℕ} (R : ℕ) (θ : RPar K NB) {h₁ h₂ : ℕ} (h : h₁ ≤ h₂) :
    kStart R θ h₁ ≤ kStart R θ h₂ := by
  unfold kStart
  exact Finset.sum_le_sum fun i _ => by split_ifs <;> omega

private lemma kStart_le_nBat {K NB : ℕ} (R : ℕ) (θ : RPar K NB) {h : ℕ} (hh : h ≤ K) :
    kStart R θ h ≤ nBat R θ := by
  rw [nBat_eq_kStart]; exact kStart_mono R θ hh

private lemma kStart_pos {c0 : ℝ} {K R : ℕ} (hc0 : 0 < c0) (hc0h : c0 ≤ 1 / 2) (hR : 2 ≤ R)
    {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R) {h : ℕ} (hh1 : 1 ≤ h) (hhK : h ≤ K) :
    1 ≤ kStart R θ h := by
  have hmem : θ.1 ⟨0, by omega⟩ ∈ lenSet c0 R :=
    (Fintype.mem_piFinset.1 (Finset.mem_product.1 hθ).1) ⟨0, by omega⟩
  have hnb1 := (lenSet_mem_props hc0 hc0h hR hmem).2.2.2.2.1
  have h1 : kStart R θ 1 = nbIn R (θ.1 ⟨0, by omega⟩) := by
    simpa [kStart_zero] using kStart_succ R θ ⟨0, by omega⟩
  exact le_trans (by omega) (kStart_mono R θ hh1)

private lemma rtPre_split {a₀ x : V} {t j : ℕ} (F : List V → ℝ) :
    ∑ u' ∈ rtPre G a₀ x (t + j), F u' =
      ∑ u ∈ rtPre G a₀ x t, ∑ u' ∈ extSet G a₀ x u j, F u' := by
  rw [← Finset.sum_biUnion]
  · refine Finset.sum_congr ?_ fun _ _ => rfl
    ext u'
    rw [Finset.mem_biUnion]
    constructor
    · intro hu'
      have hu : u'.take (t + 1) ∈ rtPre G a₀ x t := rtPre_take G hu' (by omega)
      have hlu := (rtPre_props G hu).2.2.2.1
      refine ⟨u'.take (t + 1), hu, ?_⟩
      rw [extSet, Finset.mem_filter]
      exact ⟨by simpa [hlu] using hu', List.take_prefix _ _⟩
    · rintro ⟨u, hu, hu'⟩
      have hlu := (rtPre_props G hu).2.2.2.1
      rw [extSet, Finset.mem_filter] at hu'
      simpa [hlu] using hu'.1
  · intro u₁ h1 u₂ h2 hne
    show Disjoint _ _
    rw [Finset.disjoint_left]
    intro u' hu'1 hu'2
    dsimp only at hu'1 hu'2
    rw [extSet, Finset.mem_filter] at hu'1 hu'2
    have hl1 := (rtPre_props G (Finset.mem_coe.1 h1)).2.2.2.1
    have hl2 := (rtPre_props G (Finset.mem_coe.1 h2)).2.2.2.1
    have e1 : u'.take (t + 1) = u₁ := by
      obtain ⟨suf, rfl⟩ := hu'1.2
      rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
    have e2 : u'.take (t + 1) = u₂ := by
      obtain ⟨suf, rfl⟩ := hu'2.2
      rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
    exact hne (e1.symm.trans e2)

/-- Bounds on `T0Ref` along a live prefix through `blkStart θ h`. -/
private lemma T0Ref_on_prefix {d : ℕ} (hd : 2 ≤ d)
    {Cs : ℝ} (hCs0 : 0 ≤ Cs)
    (hCs : ∀ h : ℕ, 1 ≤ h → |(SCAng.fwd d)^[h] 0 - (SCAng.fwd d)^[h - 1] 0| ≤ Cs / Real.sqrt h)
    {c0 : ℝ} {K R : ℕ} (hc0 : 0 < c0) (hc0h : c0 ≤ 1 / 2) (hR : 2 ≤ R)
    (hR_half : (Cs / (1 - (d : ℝ)⁻¹)) / Real.sqrt R ≤ 1 / 2)
    {W : V → ℝ} {O : Finset V} {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R)
    {a₀ x : V} (hadj : G.Adj a₀ x) {h t : ℕ} (hh : h ≤ K) (ht : blkStart θ h ≤ t)
    {u : List V} (hu : u ∈ rtPre G a₀ x t) (hok : okBef G d c0 W O R θ a₀ x u (kStart R θ h))
    (σ : V → Bool) {s : ℕ} (hs : s < blkStart θ h) :
    0 < T0Ref d G R θ a₀ x u s σ ∧
      T0Ref d G R θ a₀ x u s σ ≤ Real.exp ((d : ℝ) * ((Cs / (1 - (d : ℝ)⁻¹)) / Real.sqrt R)) := by
  have hh1 : 1 ≤ h := by
    by_contra h0
    have heq : h = 0 := by omega
    rw [heq, blkStart_zero] at hs; omega
  have hkp := kStart_pos hc0 hc0h hR hθ hh1 hh
  have hk_le := kStart_le_nBat R θ hh
  set kmax := kStart R θ h - 1
  have hkmax_lt : kmax < nBat R θ := by omega
  have hend : (batAt R θ kmax).start + (batAt R θ kmax).len = blkStart θ h := by
    have h1 := batEnd_succ hc0 (by omega) hθ hkmax_lt
    have h2 : kmax + 1 = kStart R θ h := by omega
    rw [h2, batEnd_kStart hc0 hc0h hR hθ hh] at h1
    exact h1.symm
  have hstart_le : (batAt R θ kmax).start ≤ blkStart θ h := by omega
  set u' := u.take (blkStart θ h + 1)
  have hu' : u' ∈ rtPre G a₀ x (blkStart θ h) := rtPre_take G hu ht
  have hlu := (rtPre_props G hu).2.2.2.1
  have hlu' := (rtPre_props G hu').2.2.2.1
  have htake : u'.take (blkStart θ h + 1) = u.take (blkStart θ h + 1) := by
    simp [u', List.take_take]
  have hlive' : liveAt G d c0 W O R θ a₀ x u' kmax := by
    intro k' hk'
    have hk'lt : k' < kStart R θ h := by omega
    have hk'n : k' < nBat R θ := by omega
    have hchk := hok k' hk'lt
    have hk's : (batAt R θ k').start ≤ blkStart θ h := by
      have hc := batches_contig hc0 (by omega) hθ
      have := hc.mono_start hk'n hkmax_lt hk'
      rw [← batAt_eq_getElem R θ hk'n, ← batAt_eq_getElem R θ hkmax_lt] at this
      omega
    exact (chkAt_iff_of_take_eq G hc0 (by omega) hθ (by omega) (by omega) htake hk'n hk's).2 hchk
  obtain ⟨hstep, ha⟩ := ref_mem_sandI G hd hc0 (by omega) hθ hadj hkmax_lt hu' hstart_le
    (by omega) hlive' σ
  obtain ⟨hcard, hg, _⟩ := hstep s hs
  obtain ⟨pa, hpa_m, hpa_e⟩ := ha s (by omega)
  have hC7nn : 0 ≤ (Cs / (1 - (d : ℝ)⁻¹)) / Real.sqrt R := by
    have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
    have : (d : ℝ)⁻¹ ≤ 1 / 2 := by
      rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by positivity) hd'
    exact div_nonneg (div_nonneg hCs0 (by linarith)) (Real.sqrt_nonneg _)
  have hbd := T0Ref_bounds G σ hC7nn hR_half hcard (rtPre_next_mem_kidsF G hu' hs)
    (by rw [hpa_e]; exact abs_normMsg_le_of_mem_sandI hd hCs (by omega) hpa_m)
    (fun w hw => by
      obtain ⟨pg, hpg_m, hpg_e⟩ := hg w hw
      rw [hpg_e]; exact abs_normMsg_le_of_mem_sandI hd hCs (by omega) hpg_m)
  have heq : T0Ref d G R θ a₀ x u' s σ = T0Ref d G R θ a₀ x u s σ :=
    T0Ref_eq_of_take_eq G σ (T := blkStart θ h) (by omega) (by omega) htake (by omega)
  rwa [heq] at hbd

/-- Comparison of `|blkW|` to `∏ T0Ref` via [J8]. -/
private lemma blkW_abs_le_T0Ref {d : ℕ} (hd : 2 ≤ d)
    {Cs ρ κ C8 : ℝ} (hCs0 : 0 ≤ Cs)
    (hCs : ∀ h : ℕ, 1 ≤ h → |(SCAng.fwd d)^[h] 0 - (SCAng.fwd d)^[h - 1] 0| ≤ Cs / Real.sqrt h)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hκ : 0 < κ) (hC8 : 0 ≤ C8)
    {c0 : ℝ} {K R : ℕ} (hc0 : 0 < c0) (hc0h : c0 ≤ 1 / 2) (hR : 2 ≤ R)
    (hR_half : (Cs / (1 - (d : ℝ)⁻¹)) / Real.sqrt R ≤ 1 / 2)
    {lam : V → ℝ} {O : Finset V} {W : V → ℝ} {a₀ x : V} (hadj : G.Adj a₀ x)
    {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R)
    (hJ8_at : ∀ t₀ t₁ : ℕ, t₀ ≤ t₁ → t₁ ≤ totLen θ → t₁ - t₀ ≤ Bc c0 K * R →
      ∀ u ∈ rtPre G a₀ x t₁,
      (∀ k < nBat R θ, (batAt R θ k).start < t₁ → chkAt G d c0 W O R θ a₀ x u k) →
      ∀ σ : V → Bool, 0 < SCProb.hcMu G lam σ →
        |∏ s ∈ Ico t₀ t₁, (-stepF G d lam R θ a₀ x u s σ) -
            ∏ s ∈ Ico t₀ t₁, T0Ref d G R θ a₀ x u s σ| ≤
          C8 * (ρ ^ t₀ + (R : ℝ) * Real.exp (-(κ * (R : ℝ)))) *
            ∏ s ∈ Ico t₀ t₁, T0Ref d G R θ a₀ x u s σ)
    {h' : Fin K} {t : ℕ} (ht : blkStart θ (h'.1 + 1) ≤ t)
    {u : List V} (hu : u ∈ rtPre G a₀ x t)
    (hok : okBef G d c0 W O R θ a₀ x u (kStart R θ (h'.1 + 1)))
    {σ : V → Bool} (hσ : 0 < SCProb.hcMu G lam σ) :
    |blkW G d lam R θ a₀ x u h'.1 σ| ≤
      (1 + C8 * (1 + 1 / κ)) *
        ∏ s ∈ Ico (blkStart θ h'.1) (blkStart θ (h'.1 + 1)), T0Ref d G R θ a₀ x u s σ := by
  set t₀ := blkStart θ h'.1
  set t₁ := blkStart θ (h'.1 + 1)
  have ht01 : t₀ ≤ t₁ := blkStart_mono θ (Nat.le_succ _)
  have ht1_tot : t₁ ≤ totLen θ := blkStart_mono θ (by omega)
  have ht_diff : t₁ - t₀ ≤ Bc c0 K * R :=
    le_trans (Nat.sub_le _ _) (blkStart_le_Bc hc0 hc0h hR hθ _)
  set u₁ := u.take (t₁ + 1)
  have hu₁ : u₁ ∈ rtPre G a₀ x t₁ := rtPre_take G hu ht
  have hlu := (rtPre_props G hu).2.2.2.1
  have hlu₁ := (rtPre_props G hu₁).2.2.2.1
  have htake : u₁.take (t₁ + 1) = u.take (t₁ + 1) := by simp [u₁, List.take_take]
  have hchk_all : ∀ k < nBat R θ, (batAt R θ k).start < t₁ → chkAt G d c0 W O R θ a₀ x u₁ k := by
    intro k hk hkst
    have hk_lt : k < kStart R θ (h'.1 + 1) := by
      by_contra hge
      push Not at hge
      rcases (show h'.1 + 1 ≤ K by omega).lt_or_eq with hlt | heq
      · have hk1 := batAt_kStart hc0 hc0h hR hθ ⟨h'.1 + 1, hlt⟩
        have hc := batches_contig hc0 (by omega) hθ
        have hle := hc.mono_start hk1.1 hk hge
        rw [← batAt_eq_getElem R θ hk1.1, ← batAt_eq_getElem R θ hk, hk1.2.2] at hle
        dsimp only at hk1 hle
        omega
      · rw [heq, ← nBat_eq_kStart] at hge; omega
    exact (chkAt_iff_of_take_eq G hc0 (by omega) hθ (by omega) (by omega) htake hk (by omega)).2
      (hok k hk_lt)
  have h8 := hJ8_at t₀ t₁ ht01 ht1_tot ht_diff u₁ hu₁ hchk_all σ hσ
  have hstep_eq : ∏ s ∈ Ico t₀ t₁, (-stepF G d lam R θ a₀ x u₁ s σ) =
      blkW G d lam R θ a₀ x u h'.1 σ := by
    have h1 : ∏ s ∈ Ico t₀ t₁, (-stepF G d lam R θ a₀ x u₁ s σ) =
        ∏ s ∈ Ico t₀ t₁, (-stepF G d lam R θ a₀ x u s σ) :=
      Finset.prod_congr rfl fun s hs => by
        rw [Finset.mem_Ico] at hs
        rw [stepF_eq_of_take_eq G hc0 (by omega) hθ σ (by omega) (by omega) htake
          (by omega) (by omega)]
    rw [h1, Finset.prod_neg]
    have hmem : θ.1 h' ∈ lenSet c0 R :=
      (Fintype.mem_piFinset.1 (Finset.mem_product.1 hθ).1) h'
    have hev : Even (Ico t₀ t₁).card := by
      rw [Nat.card_Ico, show t₁ - t₀ = θ.1 h' by simp only [t₁, t₀]; rw [blkStart_succ θ h']; omega]
      exact (lenSet_mem_props hc0 hc0h hR hmem).1
    rw [hev.neg_one_pow, one_mul]; rfl
  have hT_eq : ∏ s ∈ Ico t₀ t₁, T0Ref d G R θ a₀ x u₁ s σ =
      ∏ s ∈ Ico t₀ t₁, T0Ref d G R θ a₀ x u s σ :=
    Finset.prod_congr rfl fun s hs => by
      rw [Finset.mem_Ico] at hs
      exact T0Ref_eq_of_take_eq G σ (by omega) (by omega) htake (by omega)
  rw [hstep_eq, hT_eq] at h8
  have hTnn : 0 ≤ ∏ s ∈ Ico t₀ t₁, T0Ref d G R θ a₀ x u s σ :=
    Finset.prod_nonneg fun s hs =>
      (T0Ref_on_prefix G hd hCs0 hCs hc0 hc0h hR hR_half hθ hadj (by omega) ht hu hok σ
        (Finset.mem_Ico.1 hs).2).1.le
  have hρ_le : ρ ^ t₀ ≤ 1 := pow_le_one₀ hρ0.le hρ1.le
  have hκ_le : (R : ℝ) * Real.exp (-(κ * (R : ℝ))) ≤ 1 / κ :=
    mul_exp_neg_le' hκ (Nat.cast_nonneg R)
  have htri : |blkW G d lam R θ a₀ x u h'.1 σ| ≤
      |blkW G d lam R θ a₀ x u h'.1 σ - ∏ s ∈ Ico t₀ t₁, T0Ref d G R θ a₀ x u s σ| +
        ∏ s ∈ Ico t₀ t₁, T0Ref d G R θ a₀ x u s σ := by
    have := abs_sub_abs_le_abs_sub (blkW G d lam R θ a₀ x u h'.1 σ)
      (∏ s ∈ Ico t₀ t₁, T0Ref d G R θ a₀ x u s σ)
    rw [abs_of_nonneg hTnn] at this; linarith
  have hfac : C8 * (ρ ^ t₀ + (R : ℝ) * Real.exp (-(κ * (R : ℝ)))) ≤ C8 * (1 + 1 / κ) :=
    mul_le_mul_of_nonneg_left (by linarith) hC8
  calc |blkW G d lam R θ a₀ x u h'.1 σ|
      ≤ C8 * (ρ ^ t₀ + (R : ℝ) * Real.exp (-(κ * (R : ℝ)))) *
            (∏ s ∈ Ico t₀ t₁, T0Ref d G R θ a₀ x u s σ) +
          ∏ s ∈ Ico t₀ t₁, T0Ref d G R θ a₀ x u s σ := by linarith
    _ ≤ C8 * (1 + 1 / κ) * (∏ s ∈ Ico t₀ t₁, T0Ref d G R θ a₀ x u s σ) +
          ∏ s ∈ Ico t₀ t₁, T0Ref d G R θ a₀ x u s σ := by
        gcongr
    _ = (1 + C8 * (1 + 1 / κ)) * ∏ s ∈ Ico t₀ t₁, T0Ref d G R θ a₀ x u s σ := by ring

/-- Pointwise rough bound on `|Jm|` along a live prefix. -/
private lemma abs_Jm_le_exp_sqrt {d : ℕ} (hd : 2 ≤ d)
    {Cs ρ κ C8 : ℝ} (hCs0 : 0 ≤ Cs)
    (hCs : ∀ h : ℕ, 1 ≤ h → |(SCAng.fwd d)^[h] 0 - (SCAng.fwd d)^[h - 1] 0| ≤ Cs / Real.sqrt h)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hκ : 0 < κ) (hC8 : 0 ≤ C8)
    {c0 : ℝ} {K R : ℕ} (hc0 : 0 < c0) (hc0h : c0 ≤ 1 / 2) (hR : 2 ≤ R)
    (hR_half : (Cs / (1 - (d : ℝ)⁻¹)) / Real.sqrt R ≤ 1 / 2)
    {lam : V → ℝ} {O : Finset V} {W : V → ℝ} {a₀ x : V} (hadj : G.Adj a₀ x)
    {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R)
    (hJ8_at : ∀ t₀ t₁ : ℕ, t₀ ≤ t₁ → t₁ ≤ totLen θ → t₁ - t₀ ≤ Bc c0 K * R →
      ∀ u ∈ rtPre G a₀ x t₁,
      (∀ k < nBat R θ, (batAt R θ k).start < t₁ → chkAt G d c0 W O R θ a₀ x u k) →
      ∀ σ : V → Bool, 0 < SCProb.hcMu G lam σ →
        |∏ s ∈ Ico t₀ t₁, (-stepF G d lam R θ a₀ x u s σ) -
            ∏ s ∈ Ico t₀ t₁, T0Ref d G R θ a₀ x u s σ| ≤
          C8 * (ρ ^ t₀ + (R : ℝ) * Real.exp (-(κ * (R : ℝ)))) *
            ∏ s ∈ Ico t₀ t₁, T0Ref d G R θ a₀ x u s σ)
    {h t : ℕ} (hh : h ≤ K) (ht : blkStart θ h ≤ t)
    {u : List V} (hu : u ∈ rtPre G a₀ x t)
    (hok : okBef G d c0 W O R θ a₀ x u (kStart R θ h))
    {σ : V → Bool} (hσ : 0 < SCProb.hcMu G lam σ) :
    |Jm G d lam R θ a₀ x u h σ| ≤
      (2 + C8 * (1 + 1 / κ)) ^ K *
        Real.exp ((K : ℝ) * (d : ℝ) * (Cs / (1 - (d : ℝ)⁻¹)) * (Bc c0 K : ℝ) * Real.sqrt R) := by
  set C7 := Cs / (1 - (d : ℝ)⁻¹)
  set CW := 1 + C8 * (1 + 1 / κ)
  have hC7nn : 0 ≤ C7 := by
    have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
    have : (d : ℝ)⁻¹ ≤ 1 / 2 := by
      rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by positivity) hd'
    exact div_nonneg hCs0 (by linarith)
  have hCW1 : 1 ≤ CW := by
    have : 0 ≤ C8 * (1 + 1 / κ) := by positivity
    linarith
  have hRpos : (0 : ℝ) < R := by exact_mod_cast (by omega : 0 < R)
  have hblk_bd : ∀ h' ∈ range h,
      |blkW G d lam R θ a₀ x u h' σ - 1| ≤
        (1 + CW) * Real.exp ((d : ℝ) * C7 * (Bc c0 K : ℝ) * Real.sqrt R) := by
    intro h' hh'
    rw [Finset.mem_range] at hh'
    let hf : Fin K := ⟨h', by omega⟩
    have hle_t : blkStart θ (h' + 1) ≤ t := (blkStart_mono θ (by omega)).trans ht
    have hok' : okBef G d c0 W O R θ a₀ x u (kStart R θ (h' + 1)) :=
      fun k hk => hok k (lt_of_lt_of_le hk (kStart_mono R θ (by omega)))
    have hW := blkW_abs_le_T0Ref G hd hCs0 hCs hρ0 hρ1 hκ hC8 hc0 hc0h hR hR_half hadj hθ hJ8_at
      (h' := hf) hle_t hu hok' hσ
    have hTprod : ∏ s ∈ Ico (blkStart θ h') (blkStart θ (h' + 1)), T0Ref d G R θ a₀ x u s σ ≤
        Real.exp ((d : ℝ) * C7 * (Bc c0 K : ℝ) * Real.sqrt R) := by
      have hcard : (Ico (blkStart θ h') (blkStart θ (h' + 1))).card ≤ Bc c0 K * R := by
        rw [Nat.card_Ico]
        exact le_trans (Nat.sub_le _ _) (blkStart_le_Bc hc0 hc0h hR hθ _)
      calc ∏ s ∈ Ico (blkStart θ h') (blkStart θ (h' + 1)), T0Ref d G R θ a₀ x u s σ
          ≤ ∏ _s ∈ Ico (blkStart θ h') (blkStart θ (h' + 1)),
              Real.exp ((d : ℝ) * (C7 / Real.sqrt R)) := by
            refine Finset.prod_le_prod₀ (fun s hs => ?_) (fun s hs => ?_)
            · exact (T0Ref_on_prefix G hd hCs0 hCs hc0 hc0h hR hR_half hθ hadj hh ht hu hok σ
                (lt_of_lt_of_le (Finset.mem_Ico.1 hs).2 (blkStart_mono θ (by omega)))).1.le
            · exact (T0Ref_on_prefix G hd hCs0 hCs hc0 hc0h hR hR_half hθ hadj hh ht hu hok σ
                (lt_of_lt_of_le (Finset.mem_Ico.1 hs).2 (blkStart_mono θ (by omega)))).2
        _ = Real.exp (((Ico (blkStart θ h') (blkStart θ (h' + 1))).card : ℝ) *
              ((d : ℝ) * (C7 / Real.sqrt R))) := by
            rw [Finset.prod_const, ← Real.exp_nat_mul]
        _ ≤ Real.exp (((Bc c0 K * R : ℕ) : ℝ) * ((d : ℝ) * (C7 / Real.sqrt R))) := by
            refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right ?_ (by positivity))
            exact_mod_cast hcard
        _ = Real.exp ((d : ℝ) * C7 * (Bc c0 K : ℝ) * Real.sqrt R) := by
            congr 1; push_cast
            have hsr : (R : ℝ) / Real.sqrt R = Real.sqrt R := by
              rw [div_eq_iff (Real.sqrt_pos.2 hRpos).ne', Real.mul_self_sqrt hRpos.le]
            calc (Bc c0 K : ℝ) * (R : ℝ) * ((d : ℝ) * (C7 / Real.sqrt R))
                = (d : ℝ) * C7 * (Bc c0 K : ℝ) * ((R : ℝ) / Real.sqrt R) := by ring
              _ = (d : ℝ) * C7 * (Bc c0 K : ℝ) * Real.sqrt R := by rw [hsr]
    have hexp1 : 1 ≤ Real.exp ((d : ℝ) * C7 * (Bc c0 K : ℝ) * Real.sqrt R) :=
      Real.one_le_exp (by positivity)
    calc |blkW G d lam R θ a₀ x u h' σ - 1|
        ≤ |blkW G d lam R θ a₀ x u h' σ| + 1 := by simpa using abs_sub (blkW G d lam R θ a₀ x u h' σ) 1
      _ ≤ CW * Real.exp ((d : ℝ) * C7 * (Bc c0 K : ℝ) * Real.sqrt R) + 1 := by
          linarith [mul_le_mul_of_nonneg_left hTprod (by linarith : 0 ≤ CW)]
      _ ≤ CW * Real.exp ((d : ℝ) * C7 * (Bc c0 K : ℝ) * Real.sqrt R) +
            Real.exp ((d : ℝ) * C7 * (Bc c0 K : ℝ) * Real.sqrt R) := by linarith
      _ = (1 + CW) * Real.exp ((d : ℝ) * C7 * (Bc c0 K : ℝ) * Real.sqrt R) := by ring
  unfold Jm
  rw [Finset.abs_prod]
  calc ∏ h' ∈ range h, |blkW G d lam R θ a₀ x u h' σ - 1|
      ≤ ∏ _h' ∈ range h, ((1 + CW) * Real.exp ((d : ℝ) * C7 * (Bc c0 K : ℝ) * Real.sqrt R)) :=
        Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) hblk_bd
    _ = ((1 + CW) * Real.exp ((d : ℝ) * C7 * (Bc c0 K : ℝ) * Real.sqrt R)) ^ h := by
        rw [Finset.prod_const, Finset.card_range]
    _ ≤ ((1 + CW) * Real.exp ((d : ℝ) * C7 * (Bc c0 K : ℝ) * Real.sqrt R)) ^ K := by
        refine pow_le_pow_right₀ ?_ hh
        have : 1 ≤ Real.exp ((d : ℝ) * C7 * (Bc c0 K : ℝ) * Real.sqrt R) :=
          Real.one_le_exp (by positivity)
        nlinarith
    _ = (1 + CW) ^ K *
          Real.exp ((K : ℝ) * (d : ℝ) * C7 * (Bc c0 K : ℝ) * Real.sqrt R) := by
        rw [mul_pow, ← Real.exp_nat_mul]; congr 2; ring
    _ = (2 + C8 * (1 + 1 / κ)) ^ K *
          Real.exp ((K : ℝ) * (d : ℝ) * C7 * (Bc c0 K : ℝ) * Real.sqrt R) := by
        congr 2; simp only [CW]; ring

/-- Multi-batch second-moment bound on `∏ T0Ref ^ 2` by backward induction via `one_batch_sq_bound`. -/
private lemma multi_batch_T0Ref_sq_bound {d : ℕ} (hd : 2 ≤ d)
    {δ₀ C9 Cs : ℝ} (hδ₀ : 0 < δ₀) (hC9 : 0 ≤ C9) (hCs0 : 0 ≤ Cs)
    (hCs : ∀ h : ℕ, 1 ≤ h → |(SCAng.fwd d)^[h] 0 - (SCAng.fwd d)^[h - 1] 0| ≤ Cs / Real.sqrt h)
    (hJ9_2 : ∀ (a : ℝ) (g : Fin d → ℝ), |a| ≤ δ₀ → (∀ w, |g w| ≤ δ₀) →
      |(d : ℝ)⁻¹ * ∑ v, T0D d a g v ^ (2 : ℝ) * Hm d 2 (aNextD d a g v) (g v) -
        Hm d 2 a (Fd d g)| ≤ C9 * (a ^ 2 + ∑ w, g w ^ 2))
    {c0 : ℝ} {K R : ℕ} (hc0 : 0 < c0) (hR : 1 ≤ R)
    (hR_small : (Cs / (1 - (d : ℝ)⁻¹)) / Real.sqrt R ≤ min δ₀ (1 / 2))
    (hR_H : 2 * (|alphaJ d| + |betaJ d|) * ((Cs / (1 - (d : ℝ)⁻¹)) / Real.sqrt R) ≤ 1 / 2)
    {W : V → ℝ} {O : Finset V} {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R)
    {a₀ x : V} (hadj : G.Adj a₀ x) (σ : V → Bool) :
    ∀ (m k_a : ℕ), k_a + m ≤ nBat R θ →
      ∀ u ∈ rtPre G a₀ x (batEnd R θ k_a),
      ∑ u_end ∈ extSet G a₀ x u (batEnd R θ (k_a + m) - batEnd R θ k_a),
        ((d : ℝ)⁻¹) ^ (batEnd R θ (k_a + m) - batEnd R θ k_a) *
          (if okBef G d c0 W O R θ a₀ x u_end (k_a + m) then
            ∏ s ∈ Ico (batEnd R θ k_a) (batEnd R θ (k_a + m)),
              T0Ref d G R θ a₀ x u_end s σ ^ 2 else 0) ≤
        (4 * Real.exp (2 * C9 * ((d : ℝ) + 1) * (Cs / (1 - (d : ℝ)⁻¹)) ^ 2)) ^ m := by
  set Cbat := 4 * Real.exp (2 * C9 * ((d : ℝ) + 1) * (Cs / (1 - (d : ℝ)⁻¹)) ^ 2)
  have hCbat0 : 0 ≤ Cbat := by positivity
  intro m
  induction m with
  | zero =>
    intro k_a _ u hu
    have hlu := (rtPre_props G hu).2.2.2.1
    have hext0 : extSet G a₀ x u 0 = {u} := by
      ext u'
      rw [Finset.mem_singleton, extSet, Finset.mem_filter]
      constructor
      · rintro ⟨hu'r, suf, hsuf⟩
        have hl' := (rtPre_props G hu'r).2.2.2.1
        have hs0 : suf = [] := List.eq_nil_of_length_eq_zero (by
          have := congrArg List.length hsuf
          simp only [List.length_append] at this
          omega)
        rw [hs0, List.append_nil] at hsuf; exact hsuf.symm
      · rintro rfl; exact ⟨by simpa [hlu] using hu, List.prefix_refl _⟩
    simp only [add_zero, Nat.sub_self, hext0, Finset.sum_singleton, pow_zero, one_mul,
      Finset.Ico_self, Finset.prod_empty]
    split_ifs <;> norm_num
  | succ m ih =>
    intro k_a hkm u hu
    have hka : k_a < nBat R θ := by omega
    have heq_a : batEnd R θ k_a = (batAt R θ k_a).start := by
      unfold batEnd; rw [if_pos hka]
    have heq_a1 : batEnd R θ (k_a + 1) = (batAt R θ k_a).start + (batAt R θ k_a).len :=
      batEnd_succ hc0 hR hθ hka
    have hle1 : batEnd R θ k_a ≤ batEnd R θ (k_a + 1) :=
      batEnd_mono hc0 hR hθ (Nat.le_succ _) (by omega)
    have hle2 : batEnd R θ (k_a + 1) ≤ batEnd R θ (k_a + (m + 1)) :=
      batEnd_mono hc0 hR hθ (by omega) hkm
    set l_a := (batAt R θ k_a).len
    set l_rem := batEnd R θ (k_a + (m + 1)) - batEnd R θ (k_a + 1)
    have hdiff : batEnd R θ (k_a + (m + 1)) - batEnd R θ k_a = l_a + l_rem := by omega
    have hlu := (rtPre_props G hu).2.2.2.1
    by_cases hlive : liveAt G d c0 W O R θ a₀ x u k_a
    · rw [hdiff, extSet_split G hu]
      have hinner : ∀ u_mid ∈ extSet G a₀ x u l_a,
          ∑ u_end ∈ extSet G a₀ x u_mid l_rem, ((d : ℝ)⁻¹) ^ (l_a + l_rem) *
              (if okBef G d c0 W O R θ a₀ x u_end (k_a + (m + 1)) then
                ∏ s ∈ Ico (batEnd R θ k_a) (batEnd R θ (k_a + (m + 1))),
                  T0Ref d G R θ a₀ x u_end s σ ^ 2 else 0) ≤
            ((d : ℝ)⁻¹) ^ l_a *
              (∏ s ∈ Ico (batAt R θ k_a).start ((batAt R θ k_a).start + l_a),
                T0Ref d G R θ a₀ x u_mid s σ ^ 2) * Cbat ^ m := by
        intro u_mid hu_mid
        have hum_r : u_mid ∈ rtPre G a₀ x (batEnd R θ (k_a + 1)) := by
          have := (Finset.mem_filter.1 hu_mid).1
          simpa [hlu, heq_a, heq_a1] using this
        have hlm := (rtPre_props G hum_r).2.2.2.1
        have hrew : ∑ u_end ∈ extSet G a₀ x u_mid l_rem, ((d : ℝ)⁻¹) ^ (l_a + l_rem) *
              (if okBef G d c0 W O R θ a₀ x u_end (k_a + (m + 1)) then
                ∏ s ∈ Ico (batEnd R θ k_a) (batEnd R θ (k_a + (m + 1))),
                  T0Ref d G R θ a₀ x u_end s σ ^ 2 else 0) =
            ((d : ℝ)⁻¹) ^ l_a *
              (∏ s ∈ Ico (batAt R θ k_a).start ((batAt R θ k_a).start + l_a),
                T0Ref d G R θ a₀ x u_mid s σ ^ 2) *
              ∑ u_end ∈ extSet G a₀ x u_mid l_rem, ((d : ℝ)⁻¹) ^ l_rem *
                (if okBef G d c0 W O R θ a₀ x u_end (k_a + 1 + m) then
                  ∏ s ∈ Ico (batEnd R θ (k_a + 1)) (batEnd R θ (k_a + 1 + m)),
                    T0Ref d G R θ a₀ x u_end s σ ^ 2 else 0) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun u_end hu_end => ?_
          have hue_r : u_end ∈ rtPre G a₀ x (batEnd R θ (k_a + (m + 1))) := by
            have := (Finset.mem_filter.1 hu_end).1
            simpa [hlm, l_rem, Nat.add_sub_cancel' hle2] using this
          have hle := (rtPre_props G hue_r).2.2.2.1
          have htake : u_end.take (batEnd R θ (k_a + 1) + 1) =
              u_mid.take (batEnd R θ (k_a + 1) + 1) := by
            obtain ⟨suf, hsuf⟩ := (Finset.mem_filter.1 hu_end).2
            rw [← hsuf, List.take_append_of_le_length (by omega)]
          have hsplit : ∏ s ∈ Ico (batEnd R θ k_a) (batEnd R θ (k_a + (m + 1))),
                T0Ref d G R θ a₀ x u_end s σ ^ 2 =
              (∏ s ∈ Ico (batAt R θ k_a).start ((batAt R θ k_a).start + l_a),
                  T0Ref d G R θ a₀ x u_mid s σ ^ 2) *
                ∏ s ∈ Ico (batEnd R θ (k_a + 1)) (batEnd R θ (k_a + 1 + m)),
                  T0Ref d G R θ a₀ x u_end s σ ^ 2 := by
            rw [← Finset.prod_Ico_consecutive _ hle1 hle2, heq_a, heq_a1,
              show k_a + (m + 1) = k_a + 1 + m by omega]
            refine congrArg₂ (fun a b : ℝ => a * b) ?_ rfl
            refine Finset.prod_congr rfl fun s hs => ?_
            rw [Finset.mem_Ico] at hs
            rw [T0Ref_eq_of_take_eq G σ (T := batEnd R θ (k_a + 1))
              (by omega) (by omega) htake (by omega)]
          rw [show k_a + (m + 1) = k_a + 1 + m by omega]
          split_ifs
          · rw [pow_add, show k_a + 1 + m = k_a + (m + 1) by omega, hsplit]; ring
          · ring
        rw [hrew]
        have hih := ih (k_a + 1) (by omega) u_mid hum_r
        have hrew2 : batEnd R θ (k_a + 1 + m) - batEnd R θ (k_a + 1) = l_rem := by
          simp only [l_rem, show k_a + 1 + m = k_a + (m + 1) by omega]
        rw [hrew2] at hih
        exact mul_le_mul_of_nonneg_left hih
          (mul_nonneg (by positivity) (Finset.prod_nonneg fun _ _ => sq_nonneg _))
      have houter := one_batch_sq_bound G hd hδ₀ hC9 hCs0 hCs hJ9_2 hc0 hR hR_small hR_H hθ hadj
        hka (by rwa [heq_a] at hu) hlive σ
      calc ∑ u_mid ∈ extSet G a₀ x u l_a, _
          ≤ ∑ u_mid ∈ extSet G a₀ x u l_a, ((d : ℝ)⁻¹) ^ l_a *
              (∏ s ∈ Ico (batAt R θ k_a).start ((batAt R θ k_a).start + l_a),
                T0Ref d G R θ a₀ x u_mid s σ ^ 2) * Cbat ^ m := Finset.sum_le_sum hinner
        _ = (∑ u_mid ∈ extSet G a₀ x u l_a, ((d : ℝ)⁻¹) ^ l_a *
              (∏ s ∈ Ico (batAt R θ k_a).start ((batAt R θ k_a).start + l_a),
                T0Ref d G R θ a₀ x u_mid s σ ^ 2)) * Cbat ^ m := (Finset.sum_mul _ _ _).symm
        _ ≤ Cbat * Cbat ^ m := mul_le_mul_of_nonneg_right houter (pow_nonneg hCbat0 _)
        _ = Cbat ^ (m + 1) := by ring
    · have hzero : ∀ u_end ∈ extSet G a₀ x u
          (batEnd R θ (k_a + (m + 1)) - batEnd R θ k_a),
          ¬ okBef G d c0 W O R θ a₀ x u_end (k_a + (m + 1)) := by
        intro u_end hu_end hok_e
        have hue_r : u_end ∈ rtPre G a₀ x (batEnd R θ (k_a + (m + 1))) := by
          have := (Finset.mem_filter.1 hu_end).1
          have hle_all : batEnd R θ k_a ≤ batEnd R θ (k_a + (m + 1)) := hle1.trans hle2
          simpa [hlu, Nat.add_sub_cancel' hle_all] using this
        have hle := (rtPre_props G hue_r).2.2.2.1
        have htake : u_end.take (batEnd R θ k_a + 1) = u.take (batEnd R θ k_a + 1) := by
          obtain ⟨suf, hsuf⟩ := (Finset.mem_filter.1 hu_end).2
          rw [← hsuf, List.take_append_of_le_length (by omega)]
        have hlive_e : liveAt G d c0 W O R θ a₀ x u_end k_a :=
          fun k' hk' => hok_e k' (by omega)
        exact hlive ((liveAt_iff_of_take_eq G hc0 hR hθ (by omega) (by omega) htake hka
          (by rw [heq_a])).1 hlive_e)
      have hsum0 : ∑ u_end ∈ extSet G a₀ x u (batEnd R θ (k_a + (m + 1)) - batEnd R θ k_a),
            ((d : ℝ)⁻¹) ^ (batEnd R θ (k_a + (m + 1)) - batEnd R θ k_a) *
              (if okBef G d c0 W O R θ a₀ x u_end (k_a + (m + 1)) then
                ∏ s ∈ Ico (batEnd R θ k_a) (batEnd R θ (k_a + (m + 1))),
                  T0Ref d G R θ a₀ x u_end s σ ^ 2 else 0) = 0 :=
        Finset.sum_eq_zero fun u_end hu_end => by rw [if_neg (hzero u_end hu_end), mul_zero]
      rw [hsum0]
      exact pow_nonneg hCbat0 _

/-- Second-moment route bound on `Jm` at any block start `h ≤ K`. -/
private lemma Jm_sq_route_bound {d : ℕ} (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1)
    {δ₀ C9 Cs ρ κ C8 : ℝ} (hδ₀ : 0 < δ₀) (hC9 : 0 ≤ C9) (hCs0 : 0 ≤ Cs)
    (hCs : ∀ h : ℕ, 1 ≤ h → |(SCAng.fwd d)^[h] 0 - (SCAng.fwd d)^[h - 1] 0| ≤ Cs / Real.sqrt h)
    (hJ9_2 : ∀ (a : ℝ) (g : Fin d → ℝ), |a| ≤ δ₀ → (∀ w, |g w| ≤ δ₀) →
      |(d : ℝ)⁻¹ * ∑ v, T0D d a g v ^ (2 : ℝ) * Hm d 2 (aNextD d a g v) (g v) -
        Hm d 2 a (Fd d g)| ≤ C9 * (a ^ 2 + ∑ w, g w ^ 2))
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hκ : 0 < κ) (hC8 : 0 ≤ C8)
    {c0 : ℝ} {K R : ℕ} (hc0 : 0 < c0) (hc0h : c0 ≤ 1 / 2) (hR : 2 ≤ R)
    (hR_small : (Cs / (1 - (d : ℝ)⁻¹)) / Real.sqrt R ≤ min δ₀ (1 / 2))
    (hR_H : 2 * (|alphaJ d| + |betaJ d|) * ((Cs / (1 - (d : ℝ)⁻¹)) / Real.sqrt R) ≤ 1 / 2)
    {lam : V → ℝ} {O : Finset V} {W : V → ℝ} {a₀ x : V} (hadj : G.Adj a₀ x)
    {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R)
    (hJ8_at : ∀ t₀ t₁ : ℕ, t₀ ≤ t₁ → t₁ ≤ totLen θ → t₁ - t₀ ≤ Bc c0 K * R →
      ∀ u ∈ rtPre G a₀ x t₁,
      (∀ k < nBat R θ, (batAt R θ k).start < t₁ → chkAt G d c0 W O R θ a₀ x u k) →
      ∀ σ : V → Bool, 0 < SCProb.hcMu G lam σ →
        |∏ s ∈ Ico t₀ t₁, (-stepF G d lam R θ a₀ x u s σ) -
            ∏ s ∈ Ico t₀ t₁, T0Ref d G R θ a₀ x u s σ| ≤
          C8 * (ρ ^ t₀ + (R : ℝ) * Real.exp (-(κ * (R : ℝ)))) *
            ∏ s ∈ Ico t₀ t₁, T0Ref d G R θ a₀ x u s σ)
    {σ : V → Bool} (hσ : 0 < SCProb.hcMu G lam σ) :
    ∀ h ≤ K,
      ∑ u ∈ rtPre G a₀ x (blkStart θ h), ((d : ℝ)⁻¹) ^ (blkStart θ h) *
        (if okBef G d c0 W O R θ a₀ x u (kStart R θ h) then
          Jm G d lam R θ a₀ x u h σ ^ 2 else 0) ≤
        ((2 + 2 * (1 + C8 * (1 + 1 / κ)) ^ 2) *
          (1 + (4 * Real.exp (2 * C9 * ((d : ℝ) + 1) * (Cs / (1 - (d : ℝ)⁻¹)) ^ 2)) ^ nbMax c0)) ^ h := by
  set CW := 1 + C8 * (1 + 1 / κ)
  set Cbat := 4 * Real.exp (2 * C9 * ((d : ℝ) + 1) * (Cs / (1 - (d : ℝ)⁻¹)) ^ 2)
  set Cblk := (2 + 2 * CW ^ 2) * (1 + Cbat ^ nbMax c0)
  have hCbat1 : 1 ≤ Cbat := by
    have : 1 ≤ Real.exp (2 * C9 * ((d : ℝ) + 1) * (Cs / (1 - (d : ℝ)⁻¹)) ^ 2) :=
      Real.one_le_exp (by positivity)
    linarith
  have hCW0 : 0 ≤ CW := by positivity
  have hR_half : (Cs / (1 - (d : ℝ)⁻¹)) / Real.sqrt R ≤ 1 / 2 :=
    hR_small.trans (min_le_right _ _)
  intro h
  induction h with
  | zero =>
    intro _
    rw [blkStart_zero, rtPre_zero G (G.ne_of_adj hadj)]
    simp only [Finset.sum_singleton, pow_zero, one_mul, Jm, Finset.range_zero, Finset.prod_empty,
      one_pow]
    split_ifs <;> norm_num
  | succ h ih =>
    intro hh
    let hf : Fin K := ⟨h, by omega⟩
    have hsucc : blkStart θ (h + 1) = blkStart θ h + θ.1 hf := blkStart_succ θ hf
    have hmono : blkStart θ h ≤ blkStart θ (h + 1) := blkStart_mono θ (Nat.le_succ h)
    rw [hsucc, rtPre_split G]
    have hmem : θ.1 hf ∈ lenSet c0 R :=
      (Fintype.mem_piFinset.1 (Finset.mem_product.1 hθ).1) hf
    have hnb_le : nbIn R (θ.1 hf) ≤ nbMax c0 :=
      le_of_lt (lenSet_mem_props hc0 hc0h hR hmem).2.2.2.2.2
    have hinner : ∀ u ∈ rtPre G a₀ x (blkStart θ h),
        ∑ u' ∈ extSet G a₀ x u (θ.1 hf), ((d : ℝ)⁻¹) ^ (blkStart θ h + θ.1 hf) *
          (if okBef G d c0 W O R θ a₀ x u' (kStart R θ (h + 1)) then
            Jm G d lam R θ a₀ x u' (h + 1) σ ^ 2 else 0) ≤
          ((d : ℝ)⁻¹) ^ (blkStart θ h) *
            (if okBef G d c0 W O R θ a₀ x u (kStart R θ h) then
              Jm G d lam R θ a₀ x u h σ ^ 2 else 0) * Cblk := by
      intro u hu
      have hlu := (rtPre_props G hu).2.2.2.1
      by_cases hok_u : okBef G d c0 W O R θ a₀ x u (kStart R θ h)
      · rw [if_pos hok_u]
        have hpt : ∀ u' ∈ extSet G a₀ x u (θ.1 hf),
            ((d : ℝ)⁻¹) ^ (blkStart θ h + θ.1 hf) *
              (if okBef G d c0 W O R θ a₀ x u' (kStart R θ (h + 1)) then
                Jm G d lam R θ a₀ x u' (h + 1) σ ^ 2 else 0) ≤
            ((d : ℝ)⁻¹) ^ (blkStart θ h) * Jm G d lam R θ a₀ x u h σ ^ 2 * (2 + 2 * CW ^ 2) *
              (((d : ℝ)⁻¹) ^ (θ.1 hf) +
                ((d : ℝ)⁻¹) ^ (θ.1 hf) *
                  (if okBef G d c0 W O R θ a₀ x u' (kStart R θ (h + 1)) then
                    ∏ s ∈ Ico (blkStart θ h) (blkStart θ (h + 1)),
                      T0Ref d G R θ a₀ x u' s σ ^ 2 else 0)) := by
          intro u' hu'
          have hu'_r : u' ∈ rtPre G a₀ x (blkStart θ (h + 1)) := by
            have h1 : u' ∈ rtPre G a₀ x (u.length - 1 + θ.1 hf) := (Finset.mem_filter.1 hu').1
            rw [hlu, Nat.add_sub_cancel, ← hsucc] at h1
            exact h1
          have hlu' := (rtPre_props G hu'_r).2.2.2.1
          by_cases hok' : okBef G d c0 W O R θ a₀ x u' (kStart R θ (h + 1))
          · rw [if_pos hok', if_pos hok']
            have htake : u'.take (blkStart θ h + 1) = u.take (blkStart θ h + 1) := by
              obtain ⟨suf, hsuf⟩ := (Finset.mem_filter.1 hu').2
              rw [← hsuf, List.take_append_of_le_length (by omega)]
            have hJm_succ : Jm G d lam R θ a₀ x u' (h + 1) σ =
                Jm G d lam R θ a₀ x u h σ * (blkW G d lam R θ a₀ x u' h σ - 1) := by
              have h1 : Jm G d lam R θ a₀ x u' (h + 1) σ =
                  Jm G d lam R θ a₀ x u' h σ * (blkW G d lam R θ a₀ x u' h σ - 1) := by
                unfold Jm; rw [Finset.prod_range_succ]
              rw [h1, Jm_eq_of_take_eq G hc0 (by omega) hθ σ (by omega) (by omega) htake
                (by omega) le_rfl]
            have hW := blkW_abs_le_T0Ref G hd hCs0 hCs hρ0 hρ1 hκ hC8 hc0 hc0h hR hR_half
              hadj hθ hJ8_at (h' := hf) le_rfl hu'_r hok' hσ
            have hWsq : (blkW G d lam R θ a₀ x u' h σ - 1) ^ 2 ≤
                (2 + 2 * CW ^ 2) * (1 + ∏ s ∈ Ico (blkStart θ h) (blkStart θ (h + 1)),
                  T0Ref d G R θ a₀ x u' s σ ^ 2) := by
              have h1 : (blkW G d lam R θ a₀ x u' h σ - 1) ^ 2 ≤
                  2 + 2 * blkW G d lam R θ a₀ x u' h σ ^ 2 := by
                have hid : (2 + 2 * blkW G d lam R θ a₀ x u' h σ ^ 2) -
                    (blkW G d lam R θ a₀ x u' h σ - 1) ^ 2 =
                    (blkW G d lam R θ a₀ x u' h σ + 1) ^ 2 := by ring
                linarith [sq_nonneg (blkW G d lam R θ a₀ x u' h σ + 1)]
              have h2 : blkW G d lam R θ a₀ x u' h σ ^ 2 ≤
                  CW ^ 2 * ∏ s ∈ Ico (blkStart θ h) (blkStart θ (h + 1)),
                    T0Ref d G R θ a₀ x u' s σ ^ 2 := by
                have hp := pow_le_pow_left₀ (abs_nonneg _) hW 2
                rw [sq_abs, mul_pow, ← Finset.prod_pow] at hp
                exact hp
              have hP0 : 0 ≤ ∏ s ∈ Ico (blkStart θ h) (blkStart θ (h + 1)),
                  T0Ref d G R θ a₀ x u' s σ ^ 2 := Finset.prod_nonneg fun _ _ => sq_nonneg _
              have hid2 : (2 + 2 * CW ^ 2) *
                    (1 + ∏ s ∈ Ico (blkStart θ h) (blkStart θ (h + 1)),
                      T0Ref d G R θ a₀ x u' s σ ^ 2) -
                  (2 + 2 * (CW ^ 2 * ∏ s ∈ Ico (blkStart θ h) (blkStart θ (h + 1)),
                    T0Ref d G R θ a₀ x u' s σ ^ 2)) =
                  2 * CW ^ 2 + 2 * ∏ s ∈ Ico (blkStart θ h) (blkStart θ (h + 1)),
                    T0Ref d G R θ a₀ x u' s σ ^ 2 := by ring
              have hCW2 : 0 ≤ CW ^ 2 := sq_nonneg CW
              linarith
            rw [hJm_succ, mul_pow, pow_add]
            have hfac : 0 ≤ ((d : ℝ)⁻¹) ^ (blkStart θ h) * ((d : ℝ)⁻¹) ^ (θ.1 hf) *
                Jm G d lam R θ a₀ x u h σ ^ 2 :=
              mul_nonneg (mul_nonneg (pow_nonneg (inv_nonneg.2 (Nat.cast_nonneg d)) _)
                (pow_nonneg (inv_nonneg.2 (Nat.cast_nonneg d)) _)) (sq_nonneg _)
            calc ((d : ℝ)⁻¹) ^ blkStart θ h * ((d : ℝ)⁻¹) ^ θ.1 hf *
                  (Jm G d lam R θ a₀ x u h σ ^ 2 * (blkW G d lam R θ a₀ x u' h σ - 1) ^ 2)
                = (((d : ℝ)⁻¹) ^ blkStart θ h * ((d : ℝ)⁻¹) ^ θ.1 hf *
                    Jm G d lam R θ a₀ x u h σ ^ 2) * (blkW G d lam R θ a₀ x u' h σ - 1) ^ 2 := by
                  ring
              _ ≤ (((d : ℝ)⁻¹) ^ blkStart θ h * ((d : ℝ)⁻¹) ^ θ.1 hf *
                    Jm G d lam R θ a₀ x u h σ ^ 2) *
                  ((2 + 2 * CW ^ 2) * (1 + ∏ s ∈ Ico (blkStart θ h) (blkStart θ (h + 1)),
                    T0Ref d G R θ a₀ x u' s σ ^ 2)) :=
                  mul_le_mul_of_nonneg_left hWsq hfac
              _ = _ := by ring
          · rw [if_neg hok', if_neg hok', mul_zero, mul_zero, add_zero]
            positivity
        have hsum1 : ∑ _u' ∈ extSet G a₀ x u (θ.1 hf), ((d : ℝ)⁻¹) ^ (θ.1 hf) ≤ 1 := by
          rw [Finset.sum_const, nsmul_eq_mul]
          have hcard := card_extSet_le G hdeg hadj hu (θ.1 hf)
          have hdpos : (0 : ℝ) < (d : ℝ) ^ (θ.1 hf) := by
            have : (2 : ℝ) ≤ d := by exact_mod_cast hd
            positivity
          calc ((extSet G a₀ x u (θ.1 hf)).card : ℝ) * ((d : ℝ)⁻¹) ^ (θ.1 hf)
              ≤ (d : ℝ) ^ (θ.1 hf) * ((d : ℝ)⁻¹) ^ (θ.1 hf) :=
                mul_le_mul_of_nonneg_right hcard (by positivity)
            _ = 1 := by rw [inv_pow, mul_inv_cancel₀ hdpos.ne']
        have hsum2 : ∑ u' ∈ extSet G a₀ x u (θ.1 hf), ((d : ℝ)⁻¹) ^ (θ.1 hf) *
              (if okBef G d c0 W O R θ a₀ x u' (kStart R θ (h + 1)) then
                ∏ s ∈ Ico (blkStart θ h) (blkStart θ (h + 1)),
                  T0Ref d G R θ a₀ x u' s σ ^ 2 else 0) ≤ Cbat ^ nbMax c0 := by
          have hksucc : kStart R θ (h + 1) = kStart R θ h + nbIn R (θ.1 hf) := kStart_succ R θ hf
          have hmb := multi_batch_T0Ref_sq_bound G hd hδ₀ hC9 hCs0 hCs hJ9_2 hc0 (by omega)
            hR_small hR_H (W := W) (O := O) hθ hadj σ (nbIn R (θ.1 hf)) (kStart R θ h)
            (by rw [← hksucc]; exact kStart_le_nBat R θ hh)
            u (by rwa [batEnd_kStart hc0 hc0h hR hθ (h := h) (by omega)])
          rw [← hksucc, batEnd_kStart hc0 hc0h hR hθ (h := h) (by omega),
            batEnd_kStart hc0 hc0h hR hθ (h := h + 1) hh,
            show blkStart θ (h + 1) - blkStart θ h = θ.1 hf by rw [hsucc]; omega]
            at hmb
          exact hmb.trans (pow_le_pow_right₀ hCbat1 hnb_le)
        calc ∑ u' ∈ extSet G a₀ x u (θ.1 hf), _
            ≤ ∑ u' ∈ extSet G a₀ x u (θ.1 hf),
                ((d : ℝ)⁻¹) ^ (blkStart θ h) * Jm G d lam R θ a₀ x u h σ ^ 2 * (2 + 2 * CW ^ 2) *
                  (((d : ℝ)⁻¹) ^ (θ.1 hf) +
                    ((d : ℝ)⁻¹) ^ (θ.1 hf) *
                      (if okBef G d c0 W O R θ a₀ x u' (kStart R θ (h + 1)) then
                        ∏ s ∈ Ico (blkStart θ h) (blkStart θ (h + 1)),
                          T0Ref d G R θ a₀ x u' s σ ^ 2 else 0)) := Finset.sum_le_sum hpt
          _ = ((d : ℝ)⁻¹) ^ (blkStart θ h) * Jm G d lam R θ a₀ x u h σ ^ 2 * (2 + 2 * CW ^ 2) *
                ((∑ _u' ∈ extSet G a₀ x u (θ.1 hf), ((d : ℝ)⁻¹) ^ (θ.1 hf)) +
                  ∑ u' ∈ extSet G a₀ x u (θ.1 hf), ((d : ℝ)⁻¹) ^ (θ.1 hf) *
                    (if okBef G d c0 W O R θ a₀ x u' (kStart R θ (h + 1)) then
                      ∏ s ∈ Ico (blkStart θ h) (blkStart θ (h + 1)),
                        T0Ref d G R θ a₀ x u' s σ ^ 2 else 0)) := by
              rw [← Finset.mul_sum, Finset.sum_add_distrib]
          _ ≤ ((d : ℝ)⁻¹) ^ (blkStart θ h) * Jm G d lam R θ a₀ x u h σ ^ 2 * (2 + 2 * CW ^ 2) *
                (1 + Cbat ^ nbMax c0) :=
              mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          _ = ((d : ℝ)⁻¹) ^ (blkStart θ h) * Jm G d lam R θ a₀ x u h σ ^ 2 * Cblk := by
              simp only [Cblk]; ring
      · rw [if_neg hok_u, mul_zero, zero_mul]
        have hzero : ∀ u' ∈ extSet G a₀ x u (θ.1 hf),
            ¬ okBef G d c0 W O R θ a₀ x u' (kStart R θ (h + 1)) := by
          intro u' hu' hok'
          have hu'_r : u' ∈ rtPre G a₀ x (blkStart θ (h + 1)) := by
            have h1 : u' ∈ rtPre G a₀ x (u.length - 1 + θ.1 hf) := (Finset.mem_filter.1 hu').1
            rw [hlu, Nat.add_sub_cancel, ← hsucc] at h1
            exact h1
          have hlu' := (rtPre_props G hu'_r).2.2.2.1
          have htake : u'.take (blkStart θ h + 1) = u.take (blkStart θ h + 1) := by
            obtain ⟨suf, hsuf⟩ := (Finset.mem_filter.1 hu').2
            rw [← hsuf, List.take_append_of_le_length (by omega)]
          have hk_mono : kStart R θ h ≤ kStart R θ (h + 1) := kStart_mono R θ (Nat.le_succ h)
          apply hok_u
          intro k' hk'
          have hk'n : k' < nBat R θ := lt_of_lt_of_le hk' (kStart_le_nBat R θ (by omega))
          have hkst : (batAt R θ k').start ≤ blkStart θ h := by
            have h1 := batEnd_mono hc0 (by omega) hθ (le_of_lt hk') (kStart_le_nBat R θ (by omega))
            rw [batEnd_kStart hc0 hc0h hR hθ (by omega)] at h1
            unfold batEnd at h1; rwa [if_pos hk'n] at h1
          exact (chkAt_iff_of_take_eq G hc0 (by omega) hθ (by omega) (by omega) htake hk'n hkst).1
            (hok' k' (lt_of_lt_of_le hk' hk_mono))
        exact le_of_eq (Finset.sum_eq_zero fun u' hu' => by rw [if_neg (hzero u' hu'), mul_zero])
    calc ∑ u ∈ rtPre G a₀ x (blkStart θ h), _
        ≤ ∑ u ∈ rtPre G a₀ x (blkStart θ h), ((d : ℝ)⁻¹) ^ (blkStart θ h) *
            (if okBef G d c0 W O R θ a₀ x u (kStart R θ h) then
              Jm G d lam R θ a₀ x u h σ ^ 2 else 0) * Cblk := Finset.sum_le_sum hinner
      _ = (∑ u ∈ rtPre G a₀ x (blkStart θ h), ((d : ℝ)⁻¹) ^ (blkStart θ h) *
            (if okBef G d c0 W O R θ a₀ x u (kStart R θ h) then
              Jm G d lam R θ a₀ x u h σ ^ 2 else 0)) * Cblk := (Finset.sum_mul _ _ _).symm
      _ ≤ Cblk ^ h * Cblk := mul_le_mul_of_nonneg_right (ih (by omega)) (by positivity)
      _ = Cblk ^ (h + 1) := by ring

end jm_bounds

/-! ## Section 6: Extending block continuations and bounding the change by `failMass` -/

section block_extend

open Classical

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Nominal average of `Yrow` over all simple continuations of length `M` from dart `p → z`. -/
private def dartKer (d : ℕ) (lam : V → ℝ) (p z : V) (M : ℕ) (σ : V → Bool) : ℝ :=
  ∑ q ∈ rtPre G p z M, ((d : ℝ)⁻¹) ^ M *
    SCCutsPre.Yrow (SCProb.hcMu G lam) (prd p q M) (vtx z q M) σ

open Classical in
/-- Extended factor-one terminal for block `h`: uses all simple continuations `dartKer`. -/
private def termOneExtBlk (d : ℕ) (lam : V → ℝ) (c0 : ℝ) (W : V → ℝ) (O : Finset V) (R : ℕ)
    {K NB : ℕ} (θ : RPar K NB) (a₀ x : V) (h : Fin K) (σ : V → Bool) : ℝ :=
  ∑ u ∈ rtPre G a₀ x (blkStart θ h.1), ((d : ℝ)⁻¹) ^ (blkStart θ h.1) *
    (if liveAt G d c0 W O R θ a₀ x u (kStart R θ h.1) then
      Jm G d lam R θ a₀ x u h.1 σ *
        dartKer G d lam (prd a₀ u (blkStart θ h.1)) (vtx x u (blkStart θ h.1)) (θ.1 h) σ
    else 0)

open Classical in
/-- Sum of `termOneExtBlk` over all blocks `h : Fin K`. -/
private def termOneExt (d : ℕ) (lam : V → ℝ) (c0 : ℝ) (W : V → ℝ) (O : Finset V) (R : ℕ)
    {K NB : ℕ} (θ : RPar K NB) (a₀ x : V) (σ : V → Bool) : ℝ :=
  ∑ h : Fin K, termOneExtBlk G d lam c0 W O R θ a₀ x h σ

/-- Advancing a simple continuation `q` across one live batch preserves membership in `rtPre`. -/
private lemma step_batch_preserves_rtPre {d : ℕ} {c0 : ℝ} {K R : ℕ} (hc0 : 0 < c0) (hR : 1 ≤ R)
    {W : V → ℝ} {O : Finset V} {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R)
    {a₀ x : V} (hadj : G.Adj a₀ x) {t_h M k : ℕ} (hk : k < nBat R θ)
    (ht_le : t_h ≤ (batAt R θ k).start)
    (hM_ge : (batAt R θ k).start - t_h + (batAt R θ k).len ≤ M)
    {u q : List V} (hu : u ∈ rtPre G a₀ x t_h)
    (hq : q ∈ rtPre G (prd a₀ u t_h) (vtx x u t_h) M)
    (huk : u ++ q.tail.take ((batAt R θ k).start - t_h) ∈ rtPre G a₀ x (batAt R θ k).start)
    (hlive : liveAt G d c0 W O R θ a₀ x (u ++ q.tail.take ((batAt R θ k).start - t_h)) k) :
    u ++ q.tail.take ((batAt R θ k).start - t_h + (batAt R θ k).len) ∈
      rtPre G a₀ x ((batAt R θ k).start + (batAt R θ k).len) := by
  set tk := (batAt R θ k).start
  set lk := (batAt R θ k).len
  set off := tk - t_h
  set uk := u ++ q.tail.take off
  have hkb := batAt_bounds hc0 hR hθ hk
  obtain ⟨_, hqnd, hqch, hqlen, hpnotq⟩ := rtPre_props G hq
  obtain ⟨huk_h, huk_nd, huk_ch, huk_len, huk_a0⟩ := rtPre_props G huk
  have hlu := (rtPre_props G hu).2.2.2.1
  have hqtail_len : q.tail.length = M := by rw [List.length_tail, hqlen]; omega
  set qseg := (q.drop off).take (lk + 1)
  have hqseg_len : qseg.length = lk + 1 := by simp [qseg, hqlen]; omega
  have hqseg_get : ∀ i (hi : i < lk + 1), qseg[i]'(by omega) = q[off + i]'(by omega) := by
    intro i hi; simp [qseg]
  have hq0_eq : q[0]'(by omega) = vtx x u t_h := by
    have hh := (rtPre_props G hq).1
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega : 0 < q.length)] at hh
    exact Option.some.inj hh
  have huk_last : uk[tk]'(by omega) = q[off]'(by omega) := by
    by_cases hoff0 : off = 0
    · have htk : tk = t_h := by omega
      simp only [uk, hoff0, List.take_zero, List.append_nil, htk]
      rw [← vtx_eq_getElem (by omega), hq0_eq]
    · simp only [uk]
      rw [List.getElem_append_right (by omega), List.getElem_take, List.getElem_tail]
      congr 1; omega
  have hvtx_uk : vtx x uk tk = qseg[0]'(by omega) := by
    rw [vtx_eq_getElem (by omega), huk_last]
    simpa using (hqseg_get 0 (by omega)).symm
  have hprd_not_qseg : prd a₀ uk tk ∉ qseg := by
    intro hm
    rw [List.mem_iff_getElem] at hm
    obtain ⟨i, hi, hqi⟩ := hm
    rw [hqseg_get i (by omega)] at hqi
    by_cases hoff0 : off = 0
    · have htk : tk = t_h := by omega
      have hprdeq : prd a₀ uk tk = prd a₀ u t_h := by simp [uk, hoff0, htk]
      rw [hprdeq] at hqi
      exact hpnotq (hqi ▸ List.getElem_mem (by omega))
    · have hprdeq : prd a₀ uk tk = q[off - 1]'(by omega) := by
        rw [prd_eq_getElem (by omega) (by omega)]
        by_cases hoff1 : off = 1
        · have htk : tk - 1 = t_h := by omega
          simp only [uk, htk]
          rw [List.getElem_append_left (by omega), ← vtx_eq_getElem (by omega), ← hq0_eq]
          congr 1; omega
        · simp only [uk]
          rw [List.getElem_append_right (by omega), List.getElem_take, List.getElem_tail]
          congr 1; omega
      rw [hprdeq] at hqi
      have hinj := (List.nodup_iff_injective_getElem.1 hqnd)
        (a₁ := ⟨off + i, by omega⟩) (a₂ := ⟨off - 1, by omega⟩) hqi
      simp at hinj; omega
  have hfwd : ∀ j, 1 ≤ j → j ≤ lk →
      prd a₀ uk tk :: qseg.take (j + 1) ∈
        SCLarge.fwdPaths G (prd a₀ uk tk) (vtx x uk tk) j := by
    intro j hj1 hj2
    unfold SCLarge.fwdPaths
    rw [Finset.mem_filter, Walks.mem_pfrom]
    refine ⟨⟨by simp, ?_, ?_⟩, ?_, ?_⟩
    · rw [List.nodup_cons]
      exact ⟨fun hm => hprd_not_qseg (List.mem_of_mem_take hm), (hqnd.drop.take).take⟩
    · rw [List.isChain_cons]
      refine ⟨fun b hb => ?_, ((hqch.drop off).take (lk + 1)).take _⟩
      rw [List.head?_take, if_neg (by omega), List.head?_eq_getElem?,
        List.getElem?_eq_getElem (by omega : 0 < qseg.length), Option.mem_some_iff] at hb
      rw [← hb, ← hvtx_uk]
      exact rtPre_adj_prd_vtx G hadj huk le_rfl
    · simp [hqseg_len, Nat.min_eq_left (by omega : j + 1 ≤ lk + 1)]
    · rw [List.getElem?_cons_succ, List.getElem?_take_of_lt (by omega),
        List.getElem?_eq_getElem (by omega : 0 < qseg.length), hvtx_uk]
  have hchk_k := hlive k le_rfl
  have hspine := (spine_mem_retInt G hc0 hR hθ hadj hk huk le_rfl
    (fun i hi => hlive i (by omega))).1
  have hqseg_tail_len : qseg.tail.length = lk := by rw [List.length_tail, hqseg_len]; omega
  have hqseg_tail_disj : ∀ z ∈ qseg.tail, z ≠ a₀ ∧ z ∉ uk := by
    intro z hz
    rw [List.mem_iff_getElem] at hz
    obtain ⟨i, hi, rfl⟩ := hz
    have hj1 : 1 ≤ i + 1 := by omega
    have hj2 : i + 1 ≤ lk := by omega
    have hfp := hfwd (i + 1) hj1 hj2
    have hfp_last : (prd a₀ uk tk :: qseg.take (i + 1 + 1)).getLastD (prd a₀ uk tk) =
        qseg.tail[i]'hi := by
      have hlen_f : (prd a₀ uk tk :: qseg.take (i + 1 + 1)).length = (i + 1) + 2 := by
        simp [hqseg_len, Nat.min_eq_left (by omega : i + 1 + 1 ≤ lk + 1)]
      rw [getLastD_eq_getElem_of_length _ hlen_f]
      simp [List.getElem_tail]
    have hnotInc := (hchk_k.2.2.2.2 (i + 1) hj1 (by omega) _ hfp).2.1
    rw [hfp_last] at hnotInc
    refine ⟨fun heq => hnotInc (by rw [heq]; exact Finset.mem_insert_self a₀ _), fun hmem => ?_⟩
    rw [List.mem_iff_getElem] at hmem
    obtain ⟨r, hr, hru⟩ := hmem
    rcases (show r ≤ tk by omega).lt_or_eq with rlt | rfl
    · have hret := hspine r rlt
      rw [vtx_eq_getElem (by omega), hru] at hret
      exact hnotInc (Finset.mem_insert_of_mem hret)
    · rw [huk_last, List.getElem_tail, hqseg_get (i + 1) (by omega)] at hru
      have hinj := (List.nodup_iff_injective_getElem.1 hqnd)
        (a₁ := ⟨off, by omega⟩) (a₂ := ⟨off + (i + 1), by omega⟩) hru
      simp at hinj
  have hcat_eq : u ++ q.tail.take (off + lk) = uk ++ qseg.tail := by
    have ht_eq : qseg.tail = (q.tail.drop off).take lk := by
      apply List.ext_getElem
      · simp [hqseg_tail_len]; omega
      · intro i h1 h2
        rw [List.getElem_tail, hqseg_get (i + 1) (by omega)]
        simp; congr 1; omega
    simp only [uk, List.append_assoc, ht_eq]
    congr 1
    exact List.take_add
  rw [hcat_eq, rtPre, Finset.mem_filter, Walks.mem_pfrom]
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [List.head?_append_of_ne_nil _ (by intro h; simp [h] at huk_len)]; exact huk_h
  · rw [List.nodup_append]
    exact ⟨huk_nd, (hqnd.drop.take).tail, fun a ha b hb heq => (hqseg_tail_disj b hb).2 (heq ▸ ha)⟩
  · rw [List.isChain_append]
    refine ⟨huk_ch, ((hqch.drop off).take (lk + 1)).tail, fun a ha b hb => ?_⟩
    rw [List.getLast?_eq_getElem?, huk_len, show tk + 1 - 1 = tk by omega,
      List.getElem?_eq_getElem (by omega), huk_last, Option.mem_some_iff] at ha
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega : 0 < qseg.tail.length),
      List.getElem_tail, hqseg_get 1 (by omega), Option.mem_some_iff] at hb
    rw [← ha, ← hb]
    exact List.isChain_iff_getElem.1 hqch off (by omega)
  · rw [List.length_append, huk_len, hqseg_tail_len]; omega
  · intro ha0
    rcases List.mem_append.1 ha0 with h1 | h2
    · exact huk_a0 h1
    · exact (hqseg_tail_disj a₀ h2).1 rfl

/-- Any continuation `q ∈ rtPre(p, z, M)` failing to produce a live block continuation hits a failed
check at some later batch `k ∈ (kStart h, kStart (h+1))`. -/
private lemma bad_q_hits_fail {d : ℕ} {c0 : ℝ} {K R : ℕ} (hc0 : 0 < c0) (hc0h : c0 ≤ 1 / 2)
    (hR : 2 ≤ R) {W : V → ℝ} {O : Finset V} {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R)
    {a₀ x : V} (hadj : G.Adj a₀ x) (h : Fin K)
    {u q : List V} (hu : u ∈ rtPre G a₀ x (blkStart θ h.1))
    (hlive : liveAt G d c0 W O R θ a₀ x u (kStart R θ h.1))
    (hq : q ∈ rtPre G (prd a₀ u (blkStart θ h.1)) (vtx x u (blkStart θ h.1)) (θ.1 h))
    (hbad : ¬ (u ++ q.tail ∈ extSet G a₀ x u (θ.1 h) ∧
      okBef G d c0 W O R θ a₀ x (u ++ q.tail) (kStart R θ (h.1 + 1)))) :
    ∃ k, kStart R θ h.1 < k ∧ k < kStart R θ (h.1 + 1) ∧
      u ++ q.tail.take ((batAt R θ k).start - blkStart θ h.1) ∈
        rtPre G a₀ x (batAt R θ k).start ∧
      okBef G d c0 W O R θ a₀ x (u ++ q.tail.take ((batAt R θ k).start - blkStart θ h.1)) k ∧
      ¬ chkAt G d c0 W O R θ a₀ x (u ++ q.tail.take ((batAt R θ k).start - blkStart θ h.1)) k := by
  by_contra hnone
  push Not at hnone
  set kh := kStart R θ h.1
  set kend := kStart R θ (h.1 + 1)
  set th := blkStart θ h.1
  have hmem : θ.1 h ∈ lenSet c0 R := (Fintype.mem_piFinset.1 (Finset.mem_product.1 hθ).1) h
  have hnb1 := (lenSet_mem_props hc0 hc0h hR hmem).2.2.2.2.1
  have hks := kStart_succ R θ h
  have hkend_le : kend ≤ nBat R θ := kStart_le_nBat R θ (by omega)
  have hlu := (rtPre_props G hu).2.2.2.1
  have hqlen := (rtPre_props G hq).2.2.2.1
  have hqtail_len : q.tail.length = θ.1 h := by rw [List.length_tail, hqlen]; omega
  have hall : ∀ m, kh + m < kend →
      u ++ q.tail.take ((batAt R θ (kh + m)).start - th) ∈
        rtPre G a₀ x (batAt R θ (kh + m)).start ∧
      liveAt G d c0 W O R θ a₀ x (u ++ q.tail.take ((batAt R θ (kh + m)).start - th)) (kh + m) := by
    intro m
    induction m with
    | zero =>
      intro _
      have hst : (batAt R θ kh).start = th := (batAt_kStart hc0 hc0h hR hθ h).2.2
      simp only [add_zero, hst, Nat.sub_self, List.take_zero, List.append_nil]
      exact ⟨hu, hlive⟩
    | succ m ih =>
      intro hm
      obtain ⟨huk, hlk⟩ := ih (by omega)
      have hkn : kh + m < nBat R θ := by omega
      have hkn1 : kh + (m + 1) < nBat R θ := by omega
      have hst_ge : th ≤ (batAt R θ (kh + m)).start := by
        have h1 := batEnd_mono hc0 (by omega) hθ (Nat.le_add_right kh m) (by omega)
        rw [batEnd_kStart hc0 hc0h hR hθ (by omega)] at h1
        unfold batEnd at h1; rwa [if_pos hkn] at h1
      have hstep_st : (batAt R θ (kh + m)).start + (batAt R θ (kh + m)).len =
          (batAt R θ (kh + (m + 1))).start := by
        have := batEnd_succ hc0 (by omega) hθ hkn
        have hkn1' : kh + m + 1 < nBat R θ := by omega
        unfold batEnd at this; rw [if_pos hkn1'] at this
        simpa [add_assoc] using this.symm
      have hle_end : (batAt R θ (kh + (m + 1))).start ≤ th + θ.1 h := by
        have h1 := batEnd_mono hc0 (by omega) hθ (le_of_lt hm) hkend_le
        rw [batEnd_kStart hc0 hc0h hR hθ (by omega), blkStart_succ θ h] at h1
        unfold batEnd at h1; rwa [if_pos hkn1] at h1
      have hnext_rt := step_batch_preserves_rtPre G hc0 (by omega) hθ hadj hkn hst_ge
        (by omega) hu hq huk hlk
      have hsub_eq : (batAt R θ (kh + m)).start - th + (batAt R θ (kh + m)).len =
          (batAt R θ (kh + (m + 1))).start - th := by omega
      rw [hstep_st, hsub_eq] at hnext_rt
      have hnext_len := (rtPre_props G hnext_rt).2.2.2.1
      have huk_len := (rtPre_props G huk).2.2.2.1
      have htake : (u ++ q.tail.take ((batAt R θ (kh + (m + 1))).start - th)).take
            ((batAt R θ (kh + m)).start + 1) =
          (u ++ q.tail.take ((batAt R θ (kh + m)).start - th)).take
            ((batAt R θ (kh + m)).start + 1) := by
        rw [List.take_append, List.take_append, List.take_of_length_le (by omega),
          show (batAt R θ (kh + m)).start + 1 - u.length = (batAt R θ (kh + m)).start - th by omega,
          List.take_take, List.take_take, Nat.min_eq_left (by omega), Nat.min_self]
      have hlive_prev : liveAt G d c0 W O R θ a₀ x
          (u ++ q.tail.take ((batAt R θ (kh + (m + 1))).start - th)) (kh + m) :=
        (liveAt_iff_of_take_eq G hc0 (by omega) hθ (by omega) (by omega) htake hkn le_rfl).2 hlk
      have hok_next : okBef G d c0 W O R θ a₀ x
          (u ++ q.tail.take ((batAt R θ (kh + (m + 1))).start - th)) (kh + (m + 1)) :=
        fun k' hk' => hlive_prev k' (by omega)
      have hchk_next : chkAt G d c0 W O R θ a₀ x
          (u ++ q.tail.take ((batAt R θ (kh + (m + 1))).start - th)) (kh + (m + 1)) :=
        hnone (kh + (m + 1)) (by omega) hm hnext_rt hok_next
      refine ⟨hnext_rt, fun k' hk' => ?_⟩
      rcases hk'.lt_or_eq with hlt | rfl
      · exact hok_next k' hlt
      · exact hchk_next
  set mlast := kend - kh - 1
  have hmlast : kh + mlast < kend := by omega
  obtain ⟨hul, hll⟩ := hall mlast hmlast
  have hk_last : kh + mlast < nBat R θ := by omega
  have hst_ge : th ≤ (batAt R θ (kh + mlast)).start := by
    have h1 := batEnd_mono hc0 (by omega) hθ (Nat.le_add_right kh mlast) (by omega)
    rw [batEnd_kStart hc0 hc0h hR hθ (by omega)] at h1
    unfold batEnd at h1; rwa [if_pos hk_last] at h1
  have hend_eq : (batAt R θ (kh + mlast)).start + (batAt R θ (kh + mlast)).len = th + θ.1 h := by
    have h1 := batEnd_succ hc0 (by omega) hθ hk_last
    have h2 : kh + mlast + 1 = kend := by omega
    rw [h2, batEnd_kStart hc0 hc0h hR hθ (by omega), blkStart_succ θ h] at h1
    exact h1.symm
  have hfin := step_batch_preserves_rtPre G hc0 (by omega) hθ hadj hk_last hst_ge
    (by omega) hu hq hul hll
  have hsub_fin : (batAt R θ (kh + mlast)).start - th + (batAt R θ (kh + mlast)).len = θ.1 h := by
    omega
  rw [hend_eq, hsub_fin, List.take_of_length_le (by omega)] at hfin
  have hfin_len := (rtPre_props G hfin).2.2.2.1
  have hul_len := (rtPre_props G hul).2.2.2.1
  have htake_fin : (u ++ q.tail).take ((batAt R θ (kh + mlast)).start + 1) =
      (u ++ q.tail.take ((batAt R θ (kh + mlast)).start - th)).take
        ((batAt R θ (kh + mlast)).start + 1) := by
    rw [List.take_append, List.take_append, List.take_of_length_le (by omega),
      show (batAt R θ (kh + mlast)).start + 1 - u.length =
        (batAt R θ (kh + mlast)).start - th by omega,
      List.take_take, Nat.min_self]
  have hlive_fin : liveAt G d c0 W O R θ a₀ x (u ++ q.tail) (kh + mlast) :=
    (liveAt_iff_of_take_eq G hc0 (by omega) hθ (by omega) (by omega) htake_fin hk_last le_rfl).2 hll
  apply hbad
  refine ⟨?_, fun k' hk' => hlive_fin k' (by omega)⟩
  rw [extSet, Finset.mem_filter]
  exact ⟨by simpa [hlu] using hfin, List.prefix_append _ _⟩

/-- Pointwise comparison of `termOne` and `termOneExt` by `failMass`. -/
private lemma abs_termOne_sub_termOneExt_le {d : ℕ} (hd : 2 ≤ d)
    (hdeg : ∀ v, G.degree v ≤ d + 1) {c0 : ℝ} {K R : ℕ} (hc0 : 0 < c0) (hc0h : c0 ≤ 1 / 2)
    (hR : 2 ≤ R) {lam : V → ℝ} (hlam : ∀ v, 0 ≤ lam v) {O : Finset V} {W : V → ℝ}
    {a₀ x : V} (hadj : G.Adj a₀ x) {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R)
    (σ : V → Bool) {MJ : ℝ} (hMJ0 : 0 ≤ MJ)
    (hMJ : ∀ (h : Fin K), ∀ u ∈ rtPre G a₀ x (blkStart θ h.1),
      liveAt G d c0 W O R θ a₀ x u (kStart R θ h.1) →
      |Jm G d lam R θ a₀ x u h.1 σ| ≤ MJ) :
    |termOne G d lam c0 W O R θ a₀ x σ - termOneExt G d lam c0 W O R θ a₀ x σ| ≤
      MJ * failMass G d c0 W O R θ a₀ x := by
  have hblock : ∀ h : Fin K,
      |∑ u' ∈ rtPre G a₀ x (blkStart θ (h.1 + 1)), ((d : ℝ)⁻¹) ^ (blkStart θ (h.1 + 1)) *
          (if liveBlk G d c0 W O R θ a₀ x u' h.1 then
            Jm G d lam R θ a₀ x u' h.1 σ *
              SCCutsPre.Yrow (SCProb.hcMu G lam) (prd a₀ u' (blkStart θ (h.1 + 1)))
                (vtx x u' (blkStart θ (h.1 + 1))) σ else 0) -
        termOneExtBlk G d lam c0 W O R θ a₀ x h σ| ≤
      MJ * ∑ k ∈ Ioo (kStart R θ h.1) (kStart R θ (h.1 + 1)),
        ∑ uk ∈ rtPre G a₀ x (batAt R θ k).start, ((d : ℝ)⁻¹) ^ (batAt R θ k).start *
          (if okBef G d c0 W O R θ a₀ x uk k ∧ ¬ chkAt G d c0 W O R θ a₀ x uk k then 1 else 0) := by
    intro h
    set th := blkStart θ h.1
    set M := θ.1 h
    set kh := kStart R θ h.1
    set kend := kStart R θ (h.1 + 1)
    have hmem : M ∈ lenSet c0 R := (Fintype.mem_piFinset.1 (Finset.mem_product.1 hθ).1) h
    have hM2 : 2 ≤ M := (lenSet_mem_props hc0 hc0h hR hmem).2.2.2.1
    have hnb1 : 1 ≤ nbIn R M := (lenSet_mem_props hc0 hc0h hR hmem).2.2.2.2.1
    have hks := kStart_succ R θ h
    have hkh_n : kh < nBat R θ := (batAt_kStart hc0 hc0h hR hθ h).1
    have hkh_st : (batAt R θ kh).start = th := (batAt_kStart hc0 hc0h hR hθ h).2.2
    have hkend_le : kend ≤ nBat R θ := kStart_le_nBat R θ (by omega)
    -- Rewrite the actual block term by splitting prefixes `u ∈ rtPre th` and `u' ∈ extSet u M`
    have hact_eq : ∑ u' ∈ rtPre G a₀ x (blkStart θ (h.1 + 1)), ((d : ℝ)⁻¹) ^ (blkStart θ (h.1 + 1)) *
          (if liveBlk G d c0 W O R θ a₀ x u' h.1 then
            Jm G d lam R θ a₀ x u' h.1 σ *
              SCCutsPre.Yrow (SCProb.hcMu G lam) (prd a₀ u' (blkStart θ (h.1 + 1)))
                (vtx x u' (blkStart θ (h.1 + 1))) σ else 0) =
        ∑ u ∈ rtPre G a₀ x th, ((d : ℝ)⁻¹) ^ th *
          (if liveAt G d c0 W O R θ a₀ x u kh then
            Jm G d lam R θ a₀ x u h.1 σ *
              ∑ u' ∈ extSet G a₀ x u M, ((d : ℝ)⁻¹) ^ M *
                (if okBef G d c0 W O R θ a₀ x u' kend then
                  SCCutsPre.Yrow (SCProb.hcMu G lam) (prd a₀ u' (th + M)) (vtx x u' (th + M)) σ
                else 0)
          else 0) := by
      rw [blkStart_succ θ h, rtPre_split G]
      refine Finset.sum_congr rfl fun u hu => ?_
      have hlu := (rtPre_props G hu).2.2.2.1
      have hliveBlk_iff : ∀ u' ∈ extSet G a₀ x u M,
          liveBlk G d c0 W O R θ a₀ x u' h.1 ↔ okBef G d c0 W O R θ a₀ x u' kend := by
        intro u' _
        unfold liveBlk okBef
        constructor
        · intro hlb k hk
          have hkn : k < nBat R θ := lt_of_lt_of_le hk hkend_le
          have hblk : (batAt R θ k).blk < h.1 + 1 :=
            (batAt_blk_lt_iff hc0 hc0h hR hθ hkn (h.1 + 1) (by omega)).2 hk
          exact hlb k hkn (by omega)
        · intro hok k hkn hblk
          exact hok k ((batAt_blk_lt_iff hc0 hc0h hR hθ hkn (h.1 + 1) (by omega)).1 (by omega))
      by_cases hlive : liveAt G d c0 W O R θ a₀ x u kh
      · rw [if_pos hlive, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun u' hu' => ?_
        have hu'_r : u' ∈ rtPre G a₀ x (th + M) := by
          simpa [hlu] using (Finset.mem_filter.1 hu').1
        have hlu' := (rtPre_props G hu'_r).2.2.2.1
        have htake : u'.take (th + 1) = u.take (th + 1) := by
          obtain ⟨suf, hsuf⟩ := (Finset.mem_filter.1 hu').2
          rw [← hsuf, List.take_append_of_le_length (by omega)]
        rw [hliveBlk_iff u' hu']
        split_ifs
        · rw [Jm_eq_of_take_eq G hc0 (by omega) hθ σ (by omega) (by omega) htake (by omega) le_rfl,
            pow_add]
          ring
        · ring
      · rw [if_neg hlive, mul_zero]
        refine Finset.sum_eq_zero fun u' hu' => ?_
        have hu'_r : u' ∈ rtPre G a₀ x (th + M) := by
          simpa [hlu] using (Finset.mem_filter.1 hu').1
        have hlu' := (rtPre_props G hu'_r).2.2.2.1
        have htake : u'.take (th + 1) = u.take (th + 1) := by
          obtain ⟨suf, hsuf⟩ := (Finset.mem_filter.1 hu').2
          rw [← hsuf, List.take_append_of_le_length (by omega)]
        have hnot : ¬ liveBlk G d c0 W O R θ a₀ x u' h.1 := by
          intro hlb
          have hok' := (hliveBlk_iff u' hu').1 hlb
          have hkh_lt : kh < kend := by
            have hnb1' : 1 ≤ nbIn R (θ.1 h) := hnb1
            omega
          have hlu_e : liveAt G d c0 W O R θ a₀ x u' kh := fun k' hk' => hok' k' (by omega)
          exact hlive ((liveAt_iff_of_take_eq G hc0 (by omega) hθ (by omega) (by omega)
            htake hkh_n (by rw [hkh_st])).1 hlu_e)
        rw [if_neg hnot, mul_zero]
    rw [hact_eq, termOneExtBlk, ← Finset.sum_sub_distrib]
    -- Bound each `u` term by the failed checks below `u`
    have hu_bd : ∀ u ∈ rtPre G a₀ x th,
        |((d : ℝ)⁻¹) ^ th *
            (if liveAt G d c0 W O R θ a₀ x u kh then
              Jm G d lam R θ a₀ x u h.1 σ *
                ∑ u' ∈ extSet G a₀ x u M, ((d : ℝ)⁻¹) ^ M *
                  (if okBef G d c0 W O R θ a₀ x u' kend then
                    SCCutsPre.Yrow (SCProb.hcMu G lam) (prd a₀ u' (th + M)) (vtx x u' (th + M)) σ
                  else 0)
            else 0) -
          ((d : ℝ)⁻¹) ^ th *
            (if liveAt G d c0 W O R θ a₀ x u kh then
              Jm G d lam R θ a₀ x u h.1 σ *
                dartKer G d lam (prd a₀ u th) (vtx x u th) M σ
            else 0)| ≤
        MJ * ∑ k ∈ Ioo kh kend,
          ∑ uk ∈ (rtPre G a₀ x (batAt R θ k).start).filter (fun uk => u <+: uk),
            ((d : ℝ)⁻¹) ^ (batAt R θ k).start *
              (if okBef G d c0 W O R θ a₀ x uk k ∧ ¬ chkAt G d c0 W O R θ a₀ x uk k then 1 else 0) := by
      intro u hu
      have hlu := (rtPre_props G hu).2.2.2.1
      set p := prd a₀ u th
      set z := vtx x u th
      have hadj_pz : G.Adj p z := rtPre_adj_prd_vtx G hadj hu le_rfl
      by_cases hlive : liveAt G d c0 W O R θ a₀ x u kh
      · rw [if_pos hlive, if_pos hlive]
        set Good : List V → Prop := fun q =>
          u ++ q.tail ∈ extSet G a₀ x u M ∧ okBef G d c0 W O R θ a₀ x (u ++ q.tail) kend
        have hbij : ∑ u' ∈ extSet G a₀ x u M, ((d : ℝ)⁻¹) ^ M *
              (if okBef G d c0 W O R θ a₀ x u' kend then
                SCCutsPre.Yrow (SCProb.hcMu G lam) (prd a₀ u' (th + M)) (vtx x u' (th + M)) σ
              else 0) =
            ∑ q ∈ (rtPre G p z M).filter Good, ((d : ℝ)⁻¹) ^ M *
              SCCutsPre.Yrow (SCProb.hcMu G lam) (prd p q M) (vtx z q M) σ := by
          have hpull : ∑ u' ∈ extSet G a₀ x u M, ((d : ℝ)⁻¹) ^ M *
                (if okBef G d c0 W O R θ a₀ x u' kend then
                  SCCutsPre.Yrow (SCProb.hcMu G lam) (prd a₀ u' (th + M)) (vtx x u' (th + M)) σ
                else 0) =
              ∑ u' ∈ (extSet G a₀ x u M).filter (fun u' => okBef G d c0 W O R θ a₀ x u' kend),
                ((d : ℝ)⁻¹) ^ M *
                  SCCutsPre.Yrow (SCProb.hcMu G lam) (prd a₀ u' (th + M)) (vtx x u' (th + M)) σ := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun u' _ => by split_ifs <;> ring
          rw [hpull]
          have hu_drop : u.drop th = [z] := by
            apply List.ext_getElem
            · simp [hlu]
            · intro i h1 _
              simp only [List.length_drop, hlu, Nat.add_sub_cancel_left] at h1
              have hi : i = 0 := by omega
              subst hi
              simp only [List.getElem_drop, add_zero, List.getElem_singleton]
              exact (vtx_eq_getElem (x := x) (by omega)).symm
          refine Finset.sum_bij (fun u' _ => u'.drop th) ?_ ?_ ?_ ?_
          · intro u' hu'
            rw [Finset.mem_filter] at hu' ⊢
            obtain ⟨hu'e, hok'⟩ := hu'
            rw [extSet, Finset.mem_filter] at hu'e
            obtain ⟨hu'r, suf, hsuf⟩ := hu'e
            have hu'r' : u' ∈ rtPre G a₀ x (th + M) := by simpa [hlu] using hu'r
            obtain ⟨_, hu'nd, hu'ch, hu'len, hu'a0⟩ := rtPre_props G hu'r'
            have hdrop_eq : u'.drop th = z :: suf := by
              rw [← hsuf, List.drop_append_of_le_length (by omega), hu_drop]; rfl
            have hcat : u ++ (u'.drop th).tail = u' := by rw [hdrop_eq]; exact hsuf
            have hq_mem : u'.drop th ∈ rtPre G p z M := by
              rw [rtPre, Finset.mem_filter, Walks.mem_pfrom]
              refine ⟨⟨?_, hu'nd.drop, hu'ch.drop _⟩, by simp [hu'len]; omega, ?_⟩
              · rw [hdrop_eq]; simp
              · intro hpm
                rw [List.mem_iff_getElem] at hpm
                obtain ⟨i, hi, hqi⟩ := hpm
                rw [List.getElem_drop] at hqi
                have hdrop_len : (u'.drop th).length = M + 1 := by simp [hu'len]; omega
                by_cases hth0 : th = 0
                · have hp0 : p = a₀ := by simp [p, hth0, prd]
                  rw [hp0] at hqi
                  exact hu'a0 (hqi ▸ List.getElem_mem (by omega))
                · have hp1 : p = u'[th - 1]'(by omega) := by
                    have h1 : p = u[th - 1]'(by omega) := prd_eq_getElem (by omega) (by omega)
                    have h2 : (u ++ suf)[th - 1]'(by simp [hsuf, hu'len]; omega) =
                        u[th - 1]'(by omega) := List.getElem_append_left (by omega)
                    simp only [hsuf] at h2
                    exact h1.trans h2.symm
                  rw [hp1] at hqi
                  have hinj := (List.nodup_iff_injective_getElem.1 hu'nd)
                    (a₁ := ⟨th + i, by omega⟩) (a₂ := ⟨th - 1, by omega⟩) hqi
                  simp at hinj; omega
            refine ⟨hq_mem, ?_⟩
            dsimp only [Good]
            rw [hcat]
            exact ⟨Finset.mem_filter.2 ⟨hu'r, suf, hsuf⟩, hok'⟩
          · intro u₁ h1 u₂ h2 heq
            rw [Finset.mem_filter, extSet, Finset.mem_filter] at h1 h2
            obtain ⟨⟨_, s₁, hs₁⟩, _⟩ := h1
            obtain ⟨⟨_, s₂, hs₂⟩, _⟩ := h2
            have hd1 : u₁.drop th = z :: s₁ := by
              rw [← hs₁, List.drop_append_of_le_length (by omega), hu_drop]; rfl
            have hd2 : u₂.drop th = z :: s₂ := by
              rw [← hs₂, List.drop_append_of_le_length (by omega), hu_drop]; rfl
            rw [hd1, hd2, List.cons.injEq] at heq
            rw [← hs₁, ← hs₂, heq.2]
          · intro q hq
            rw [Finset.mem_filter] at hq
            obtain ⟨hqr, hqe, hokq⟩ := hq
            have hqlen := (rtPre_props G hqr).2.2.2.1
            have hq0 : q[0]'(by omega) = z := by
              have hh := (rtPre_props G hqr).1
              rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega : 0 < q.length)] at hh
              exact Option.some.inj hh
            refine ⟨u ++ q.tail, Finset.mem_filter.2 ⟨hqe, hokq⟩, ?_⟩
            rw [List.drop_append_of_le_length (by omega), hu_drop]
            cases q with
            | nil => simp at hqlen
            | cons v vs => simp only [List.getElem_cons_zero] at hq0; simp [hq0]
          · intro u' hu'
            rw [Finset.mem_filter, extSet, Finset.mem_filter] at hu'
            have hu'r' : u' ∈ rtPre G a₀ x (th + M) := by simpa [hlu] using hu'.1.1
            have hu'len := (rtPre_props G hu'r').2.2.2.1
            have hprd_eq : prd a₀ u' (th + M) = prd p (u'.drop th) M := by
              rw [prd_eq_getElem (by omega) (by omega),
                prd_eq_getElem (by omega) (by simp [hu'len]; omega), List.getElem_drop]
              congr 1; omega
            have hvtx_eq : vtx x u' (th + M) = vtx z (u'.drop th) M := by
              rw [vtx_eq_getElem (by omega),
                vtx_eq_getElem (by simp [hu'len]; omega), List.getElem_drop]
            rw [hprd_eq, hvtx_eq]
        -- Difference between `hbij` and `dartKer` is supported on `¬ Good`
        have hdiff_ker : |∑ u' ∈ extSet G a₀ x u M, ((d : ℝ)⁻¹) ^ M *
              (if okBef G d c0 W O R θ a₀ x u' kend then
                SCCutsPre.Yrow (SCProb.hcMu G lam) (prd a₀ u' (th + M)) (vtx x u' (th + M)) σ
              else 0) - dartKer G d lam p z M σ| ≤
            ∑ _q ∈ (rtPre G p z M).filter (fun q => ¬ Good q), ((d : ℝ)⁻¹) ^ M := by
          rw [hbij]
          unfold dartKer
          have hpart := Finset.sum_filter_add_sum_filter_not (rtPre G p z M) Good
            (fun q => ((d : ℝ)⁻¹) ^ M *
              SCCutsPre.Yrow (SCProb.hcMu G lam) (prd p q M) (vtx z q M) σ)
          have hsub_eq : (∑ q ∈ (rtPre G p z M).filter Good, ((d : ℝ)⁻¹) ^ M *
                SCCutsPre.Yrow (SCProb.hcMu G lam) (prd p q M) (vtx z q M) σ) -
              (∑ q ∈ rtPre G p z M, ((d : ℝ)⁻¹) ^ M *
                SCCutsPre.Yrow (SCProb.hcMu G lam) (prd p q M) (vtx z q M) σ) =
              -(∑ q ∈ (rtPre G p z M).filter (fun q => ¬ Good q), ((d : ℝ)⁻¹) ^ M *
                SCCutsPre.Yrow (SCProb.hcMu G lam) (prd p q M) (vtx z q M) σ) := by linarith
          rw [hsub_eq, abs_neg]
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q hq => ?_)
          have hqr := (Finset.mem_filter.1 hq).1
          rw [abs_mul, abs_of_nonneg (by positivity)]
          calc ((d : ℝ)⁻¹) ^ M * |SCCutsPre.Yrow (SCProb.hcMu G lam) (prd p q M) (vtx z q M) σ|
              ≤ ((d : ℝ)⁻¹) ^ M * 1 := mul_le_mul_of_nonneg_left
                (abs_Yrow_le_one G hlam (rtPre_adj_prd_vtx G hadj_pz hqr le_rfl) σ) (by positivity)
            _ = ((d : ℝ)⁻¹) ^ M := mul_one _
        -- Cover bad `q` by the failing batches `k ∈ Ioo kh kend`
        have hbad_le : ((d : ℝ)⁻¹) ^ th *
              ∑ _q ∈ (rtPre G p z M).filter (fun q => ¬ Good q), ((d : ℝ)⁻¹) ^ M ≤
            ∑ k ∈ Ioo kh kend,
              ∑ uk ∈ (rtPre G a₀ x (batAt R θ k).start).filter (fun uk => u <+: uk),
                ((d : ℝ)⁻¹) ^ (batAt R θ k).start *
                  (if okBef G d c0 W O R θ a₀ x uk k ∧ ¬ chkAt G d c0 W O R θ a₀ x uk k
                    then 1 else 0) := by
          let cover : Finset (List V) :=
            (Ioo kh kend).biUnion fun k =>
              ((rtPre G a₀ x (batAt R θ k).start).filter
                (fun uk => u <+: uk ∧ okBef G d c0 W O R θ a₀ x uk k ∧
                  ¬ chkAt G d c0 W O R θ a₀ x uk k)).biUnion fun uk =>
                extSet G p z (uk.drop th) (M - ((batAt R θ k).start - th))
          have hsub : (rtPre G p z M).filter (fun q => ¬ Good q) ⊆ cover := by
            intro q hq
            rw [Finset.mem_filter] at hq
            obtain ⟨hqr, hqbad⟩ := hq
            obtain ⟨k, hk1, hk2, huk_rt, huk_ok, huk_nchk⟩ :=
              bad_q_hits_fail G hc0 hc0h hR hθ hadj h hu hlive hqr hqbad
            set uk := u ++ q.tail.take ((batAt R θ k).start - th)
            have hkn : k < nBat R θ := lt_of_lt_of_le hk2 hkend_le
            have hst_ge : th ≤ (batAt R θ k).start := by
              have h1 := batEnd_mono hc0 (by omega) hθ (le_of_lt hk1) (le_of_lt hkn)
              rw [batEnd_kStart hc0 hc0h hR hθ (by omega)] at h1
              unfold batEnd at h1; rwa [if_pos hkn] at h1
            have hst_le : (batAt R θ k).start ≤ th + M := by
              have h1 := batEnd_mono hc0 (by omega) hθ (le_of_lt hk2) hkend_le
              rw [batEnd_kStart hc0 hc0h hR hθ (by omega), blkStart_succ θ h] at h1
              unfold batEnd at h1; rwa [if_pos hkn] at h1
            have hqlen := (rtPre_props G hqr).2.2.2.1
            have hq0 : q[0]'(by omega) = z := by
              have hh := (rtPre_props G hqr).1
              rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega : 0 < q.length)] at hh
              exact Option.some.inj hh
            have huk_drop : uk.drop th = q.take ((batAt R θ k).start - th + 1) := by
              simp only [uk]
              rw [List.drop_append_of_le_length (by omega)]
              have hu_drop : u.drop th = [z] := by
                apply List.ext_getElem
                · simp [hlu]
                · intro i h1' _
                  simp [hlu] at h1'; subst h1'
                  simp only [z, List.getElem_drop, add_zero, List.getElem_singleton]
                  exact (vtx_eq_getElem (by omega)).symm
              rw [hu_drop]
              cases q with
              | nil => simp at hqlen
              | cons v vs => simp only [List.getElem_cons_zero] at hq0; simp [hq0]
            have huk_drop_len : (uk.drop th).length = (batAt R θ k).start - th + 1 := by
              rw [huk_drop, List.length_take, hqlen]; omega
            simp only [cover, Finset.mem_biUnion, Finset.mem_Ioo, Finset.mem_filter]
            refine ⟨k, ⟨hk1, hk2⟩, uk, ⟨huk_rt, List.prefix_append _ _, huk_ok, huk_nchk⟩, ?_⟩
            rw [extSet, Finset.mem_filter]
            refine ⟨by simpa [huk_drop_len, show (batAt R θ k).start - th + (M - ((batAt R θ k).start - th)) = M by omega] using hqr,
              by rw [huk_drop]; exact List.take_prefix _ _⟩
          have hcov_le : ∑ _q ∈ cover, ((d : ℝ)⁻¹) ^ M ≤
              ∑ k ∈ Ioo kh kend,
                ∑ uk ∈ (rtPre G a₀ x (batAt R θ k).start).filter
                  (fun uk => u <+: uk ∧ okBef G d c0 W O R θ a₀ x uk k ∧
                    ¬ chkAt G d c0 W O R θ a₀ x uk k),
                  ((d : ℝ)⁻¹) ^ ((batAt R θ k).start - th) := by
            refine (Walks.sum_biUnion_le' _ _ _ (fun _ _ _ _ => by positivity)).trans ?_
            refine Finset.sum_le_sum fun k hk => ?_
            rw [Finset.mem_Ioo] at hk
            have hkn : k < nBat R θ := lt_of_lt_of_le hk.2 hkend_le
            have hst_ge : th ≤ (batAt R θ k).start := by
              have h1 := batEnd_mono hc0 (by omega) hθ (le_of_lt hk.1) (le_of_lt hkn)
              rw [batEnd_kStart hc0 hc0h hR hθ (by omega)] at h1
              unfold batEnd at h1; rwa [if_pos hkn] at h1
            have hst_le : (batAt R θ k).start ≤ th + M := by
              have h1 := batEnd_mono hc0 (by omega) hθ (le_of_lt hk.2) hkend_le
              rw [batEnd_kStart hc0 hc0h hR hθ (by omega), blkStart_succ θ h] at h1
              unfold batEnd at h1; rwa [if_pos hkn] at h1
            refine (Walks.sum_biUnion_le' _ _ _ (fun _ _ _ _ => by positivity)).trans ?_
            refine Finset.sum_le_sum fun uk huk => ?_
            rw [Finset.mem_filter] at huk
            obtain ⟨hukr, ⟨suf, hsuf⟩, _, _⟩ := huk
            obtain ⟨_, huk_nd, huk_ch, huk_len, huk_a0⟩ := rtPre_props G hukr
            have hdrop_mem : uk.drop th ∈ rtPre G p z ((batAt R θ k).start - th) := by
              have hu_drop : u.drop th = [z] := by
                apply List.ext_getElem
                · simp [hlu]
                · intro i h1' _
                  simp [hlu] at h1'; subst h1'
                  simp only [z, List.getElem_drop, add_zero, List.getElem_singleton]
                  exact (vtx_eq_getElem (by omega)).symm
              have hdrop_eq : uk.drop th = z :: suf := by
                rw [← hsuf, List.drop_append_of_le_length (by omega), hu_drop]; rfl
              have hdrop_len : (uk.drop th).length = (batAt R θ k).start - th + 1 := by
                simp [huk_len]; omega
              rw [rtPre, Finset.mem_filter, Walks.mem_pfrom]
              refine ⟨⟨by rw [hdrop_eq]; simp, huk_nd.drop, huk_ch.drop _⟩,
                by simp [huk_len]; omega, ?_⟩
              intro hpm
              rw [List.mem_iff_getElem] at hpm
              obtain ⟨i, hi, hqi⟩ := hpm
              rw [List.getElem_drop] at hqi
              by_cases hth0 : th = 0
              · have hp0 : p = a₀ := by simp [p, hth0, prd]
                rw [hp0] at hqi
                exact huk_a0 (hqi ▸ List.getElem_mem (by omega))
              · have hp1 : p = uk[th - 1]'(by omega) := by
                  have h1 : p = u[th - 1]'(by omega) := prd_eq_getElem (by omega) (by omega)
                  have h2 : (u ++ suf)[th - 1]'(by simp [hlu]; omega) = u[th - 1]'(by omega) :=
                    List.getElem_append_left (by omega)
                  simp only [hsuf] at h2
                  rw [h1, ← h2]
                rw [hp1] at hqi
                have hinj := (List.nodup_iff_injective_getElem.1 huk_nd)
                  (a₁ := ⟨th + i, by omega⟩) (a₂ := ⟨th - 1, by omega⟩) hqi
                simp at hinj; omega
            have hcard := card_extSet_le G hdeg hadj_pz hdrop_mem (M - ((batAt R θ k).start - th))
            rw [Finset.sum_const, nsmul_eq_mul]
            have hdpos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
            have hM_eq : (batAt R θ k).start - th + (M - ((batAt R θ k).start - th)) = M := by omega
            calc ((extSet G p z (uk.drop th) (M - ((batAt R θ k).start - th))).card : ℝ) *
                    ((d : ℝ)⁻¹) ^ M
                ≤ (d : ℝ) ^ (M - ((batAt R θ k).start - th)) * ((d : ℝ)⁻¹) ^ M :=
                  mul_le_mul_of_nonneg_right hcard (by positivity)
              _ = (d : ℝ) ^ (M - ((batAt R θ k).start - th)) *
                    (((d : ℝ)⁻¹) ^ ((batAt R θ k).start - th) *
                      ((d : ℝ)⁻¹) ^ (M - ((batAt R θ k).start - th))) := by
                  rw [← pow_add, hM_eq]
              _ = ((d : ℝ) ^ (M - ((batAt R θ k).start - th)) *
                    ((d : ℝ) ^ (M - ((batAt R θ k).start - th)))⁻¹) *
                    ((d : ℝ)⁻¹) ^ ((batAt R θ k).start - th) := by
                  rw [inv_pow]; ring
              _ = ((d : ℝ)⁻¹) ^ ((batAt R θ k).start - th) := by
                  rw [mul_inv_cancel₀ (pow_ne_zero _ hdpos.ne'), one_mul]
          calc ((d : ℝ)⁻¹) ^ th * ∑ _q ∈ (rtPre G p z M).filter (fun q => ¬ Good q), ((d : ℝ)⁻¹) ^ M
              ≤ ((d : ℝ)⁻¹) ^ th * ∑ _q ∈ cover, ((d : ℝ)⁻¹) ^ M :=
                mul_le_mul_of_nonneg_left
                  (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity)
                  (by positivity)
            _ ≤ ((d : ℝ)⁻¹) ^ th * ∑ k ∈ Ioo kh kend,
                  ∑ uk ∈ (rtPre G a₀ x (batAt R θ k).start).filter
                    (fun uk => u <+: uk ∧ okBef G d c0 W O R θ a₀ x uk k ∧
                      ¬ chkAt G d c0 W O R θ a₀ x uk k),
                    ((d : ℝ)⁻¹) ^ ((batAt R θ k).start - th) :=
                mul_le_mul_of_nonneg_left hcov_le (by positivity)
            _ = ∑ k ∈ Ioo kh kend,
                  ∑ uk ∈ (rtPre G a₀ x (batAt R θ k).start).filter (fun uk => u <+: uk),
                    ((d : ℝ)⁻¹) ^ (batAt R θ k).start *
                      (if okBef G d c0 W O R θ a₀ x uk k ∧ ¬ chkAt G d c0 W O R θ a₀ x uk k
                        then 1 else 0) := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun k hk => ?_
                rw [Finset.mem_Ioo] at hk
                have hkn : k < nBat R θ := lt_of_lt_of_le hk.2 hkend_le
                have hst_ge : th ≤ (batAt R θ k).start := by
                  have h1 := batEnd_mono hc0 (by omega) hθ (le_of_lt hk.1) (le_of_lt hkn)
                  rw [batEnd_kStart hc0 hc0h hR hθ (by omega)] at h1
                  unfold batEnd at h1; rwa [if_pos hkn] at h1
                have hrhs : ∑ uk ∈ (rtPre G a₀ x (batAt R θ k).start).filter (fun uk => u <+: uk),
                      ((d : ℝ)⁻¹) ^ (batAt R θ k).start *
                        (if okBef G d c0 W O R θ a₀ x uk k ∧ ¬ chkAt G d c0 W O R θ a₀ x uk k
                          then 1 else 0) =
                    ∑ uk ∈ (rtPre G a₀ x (batAt R θ k).start).filter
                      (fun uk => u <+: uk ∧ okBef G d c0 W O R θ a₀ x uk k ∧
                        ¬ chkAt G d c0 W O R θ a₀ x uk k),
                      ((d : ℝ)⁻¹) ^ (batAt R θ k).start := by
                  simp only [Finset.sum_filter]
                  refine Finset.sum_congr rfl fun uk _ => ?_
                  by_cases h1 : u <+: uk <;>
                    by_cases h2 : okBef G d c0 W O R θ a₀ x uk k ∧
                      ¬ chkAt G d c0 W O R θ a₀ x uk k <;> simp [h1, h2]
                rw [hrhs, Finset.mul_sum]
                refine Finset.sum_congr rfl fun uk _ => ?_
                rw [← pow_add, Nat.add_sub_cancel' hst_ge]
        have hfact : ((d : ℝ)⁻¹) ^ th * (Jm G d lam R θ a₀ x u h.1 σ *
              ∑ u' ∈ extSet G a₀ x u M, ((d : ℝ)⁻¹) ^ M *
                (if okBef G d c0 W O R θ a₀ x u' kend then
                  SCCutsPre.Yrow (SCProb.hcMu G lam) (prd a₀ u' (th + M)) (vtx x u' (th + M)) σ
                else 0)) -
            ((d : ℝ)⁻¹) ^ th * (Jm G d lam R θ a₀ x u h.1 σ * dartKer G d lam p z M σ) =
            Jm G d lam R θ a₀ x u h.1 σ * (((d : ℝ)⁻¹) ^ th *
              ((∑ u' ∈ extSet G a₀ x u M, ((d : ℝ)⁻¹) ^ M *
                (if okBef G d c0 W O R θ a₀ x u' kend then
                  SCCutsPre.Yrow (SCProb.hcMu G lam) (prd a₀ u' (th + M)) (vtx x u' (th + M)) σ
                else 0)) - dartKer G d lam p z M σ)) := by ring
        rw [hfact, abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((d : ℝ)⁻¹) ^ th)]
        calc |Jm G d lam R θ a₀ x u h.1 σ| * (((d : ℝ)⁻¹) ^ th *
                |∑ u' ∈ extSet G a₀ x u M, ((d : ℝ)⁻¹) ^ M *
                  (if okBef G d c0 W O R θ a₀ x u' kend then
                    SCCutsPre.Yrow (SCProb.hcMu G lam) (prd a₀ u' (th + M)) (vtx x u' (th + M)) σ
                  else 0) - dartKer G d lam p z M σ|)
            ≤ MJ * (((d : ℝ)⁻¹) ^ th *
                ∑ _q ∈ (rtPre G p z M).filter (fun q => ¬ Good q), ((d : ℝ)⁻¹) ^ M) :=
              mul_le_mul (hMJ h u hu hlive)
                (mul_le_mul_of_nonneg_left hdiff_ker (by positivity))
                (by positivity) hMJ0
          _ ≤ MJ * ∑ k ∈ Ioo kh kend,
                ∑ uk ∈ (rtPre G a₀ x (batAt R θ k).start).filter (fun uk => u <+: uk),
                  ((d : ℝ)⁻¹) ^ (batAt R θ k).start *
                    (if okBef G d c0 W O R θ a₀ x uk k ∧ ¬ chkAt G d c0 W O R θ a₀ x uk k
                      then 1 else 0) :=
              mul_le_mul_of_nonneg_left hbad_le hMJ0
      · rw [if_neg hlive, if_neg hlive, sub_self, abs_zero]
        exact mul_nonneg hMJ0 (Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun uk _ =>
          mul_nonneg (by positivity) (by split_ifs <;> norm_num))
    -- Sum `hu_bd` over `u ∈ rtPre G a₀ x th` and recombine fibers of `uk.take (th + 1) = u`
    calc |∑ u ∈ rtPre G a₀ x th, _|
        ≤ ∑ u ∈ rtPre G a₀ x th, |_| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ u ∈ rtPre G a₀ x th, MJ * ∑ k ∈ Ioo kh kend,
            ∑ uk ∈ (rtPre G a₀ x (batAt R θ k).start).filter (fun uk => u <+: uk),
              ((d : ℝ)⁻¹) ^ (batAt R θ k).start *
                (if okBef G d c0 W O R θ a₀ x uk k ∧ ¬ chkAt G d c0 W O R θ a₀ x uk k
                  then 1 else 0) := Finset.sum_le_sum hu_bd
      _ = MJ * ∑ k ∈ Ioo kh kend, ∑ u ∈ rtPre G a₀ x th,
            ∑ uk ∈ (rtPre G a₀ x (batAt R θ k).start).filter (fun uk => u <+: uk),
              ((d : ℝ)⁻¹) ^ (batAt R θ k).start *
                (if okBef G d c0 W O R θ a₀ x uk k ∧ ¬ chkAt G d c0 W O R θ a₀ x uk k
                  then 1 else 0) := by
          rw [← Finset.mul_sum, Finset.sum_comm]
      _ = MJ * ∑ k ∈ Ioo kh kend, ∑ uk ∈ rtPre G a₀ x (batAt R θ k).start,
            ((d : ℝ)⁻¹) ^ (batAt R θ k).start *
              (if okBef G d c0 W O R θ a₀ x uk k ∧ ¬ chkAt G d c0 W O R θ a₀ x uk k
                then 1 else 0) := by
          congr 1
          refine Finset.sum_congr rfl fun k hk => ?_
          rw [Finset.mem_Ioo] at hk
          have hkn : k < nBat R θ := lt_of_lt_of_le hk.2 hkend_le
          have hst_ge : th ≤ (batAt R θ k).start := by
            have h1 := batEnd_mono hc0 (by omega) hθ (le_of_lt hk.1) (le_of_lt hkn)
            rw [batEnd_kStart hc0 hc0h hR hθ (by omega)] at h1
            unfold batEnd at h1; rwa [if_pos hkn] at h1
          have hpart := (Finset.sum_fiberwise_of_maps_to
            (s := rtPre G a₀ x (batAt R θ k).start) (t := rtPre G a₀ x th)
            (g := fun uk : List V => uk.take (th + 1))
            (fun uk huk => rtPre_take G huk hst_ge)
            (f := fun uk => ((d : ℝ)⁻¹) ^ (batAt R θ k).start *
              (if okBef G d c0 W O R θ a₀ x uk k ∧ ¬ chkAt G d c0 W O R θ a₀ x uk k
                then 1 else 0)))
          rw [← hpart]
          refine Finset.sum_congr rfl fun u hu => ?_
          have hlu := (rtPre_props G hu).2.2.2.1
          refine Finset.sum_congr ?_ fun _ _ => rfl
          ext uk
          rw [Finset.mem_filter, Finset.mem_filter]
          refine and_congr_right fun huk => ?_
          have huk_len := (rtPre_props G huk).2.2.2.1
          constructor
          · rintro ⟨suf, rfl⟩
            rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
          · intro heq; rw [← heq]; exact List.take_prefix _ _
  -- Sum `hblock` over `h : Fin K` and bound disjoint `Ioo` union by `range (nBat R θ)`
  unfold termOne termOneExt
  rw [← Fin.sum_univ_eq_sum_range, ← Finset.sum_sub_distrib]
  have hsum_bd : |∑ h : Fin K,
        ((∑ u' ∈ rtPre G a₀ x (blkStart θ (h.1 + 1)), ((d : ℝ)⁻¹) ^ (blkStart θ (h.1 + 1)) *
            (if liveBlk G d c0 W O R θ a₀ x u' h.1 then
              Jm G d lam R θ a₀ x u' h.1 σ *
                SCCutsPre.Yrow (SCProb.hcMu G lam) (prd a₀ u' (blkStart θ (h.1 + 1)))
                  (vtx x u' (blkStart θ (h.1 + 1))) σ else 0)) -
          termOneExtBlk G d lam c0 W O R θ a₀ x h σ)| ≤
      MJ * ∑ h : Fin K,
      ∑ k ∈ Ioo (kStart R θ h.1) (kStart R θ (h.1 + 1)),
        ∑ uk ∈ rtPre G a₀ x (batAt R θ k).start, ((d : ℝ)⁻¹) ^ (batAt R θ k).start *
          (if okBef G d c0 W O R θ a₀ x uk k ∧ ¬ chkAt G d c0 W O R θ a₀ x uk k then 1 else 0) := by
    rw [Finset.mul_sum]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun h _ => hblock h)
  have hdisj : Set.PairwiseDisjoint (univ : Finset (Fin K))
      (fun h : Fin K => Ioo (kStart R θ h.1) (kStart R θ (h.1 + 1))) := by
    intro h₁ _ h₂ _ hne
    show Disjoint _ _
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    rw [Finset.mem_Ioo] at hk1 hk2
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
    · have := kStart_mono R θ (show h₁.1 + 1 ≤ h₂.1 by omega); omega
    · have := kStart_mono R θ (show h₂.1 + 1 ≤ h₁.1 by omega); omega
  have hsub_range : (univ : Finset (Fin K)).biUnion
      (fun h : Fin K => Ioo (kStart R θ h.1) (kStart R θ (h.1 + 1))) ⊆ range (nBat R θ) := by
    intro k hk
    rw [Finset.mem_biUnion] at hk
    obtain ⟨h, _, hk'⟩ := hk
    rw [Finset.mem_Ioo] at hk'
    exact Finset.mem_range.2 (lt_of_lt_of_le hk'.2 (kStart_le_nBat R θ (by omega)))
  have hfm_ge : ∑ h : Fin K, ∑ k ∈ Ioo (kStart R θ h.1) (kStart R θ (h.1 + 1)),
        ∑ uk ∈ rtPre G a₀ x (batAt R θ k).start, ((d : ℝ)⁻¹) ^ (batAt R θ k).start *
          (if okBef G d c0 W O R θ a₀ x uk k ∧ ¬ chkAt G d c0 W O R θ a₀ x uk k then 1 else 0) ≤
      failMass G d c0 W O R θ a₀ x := by
    rw [← Finset.sum_biUnion hdisj]
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub_range
      (f := fun k => ∑ uk ∈ rtPre G a₀ x (batAt R θ k).start, ((d : ℝ)⁻¹) ^ (batAt R θ k).start *
        (if okBef G d c0 W O R θ a₀ x uk k ∧ ¬ chkAt G d c0 W O R θ a₀ x uk k then 1 else 0))
      fun k _ _ => Finset.sum_nonneg fun uk _ =>
        mul_nonneg (by positivity) (by split_ifs <;> norm_num)
    have h2 : 0 ≤ ∑ u ∈ rtPre G a₀ x (totLen θ), ((d : ℝ)⁻¹) ^ (totLen θ) *
        (if okBef G d c0 W O R θ a₀ x u (nBat R θ) ∧ ¬ chkFin G d c0 W O R θ a₀ x u then 1 else 0) :=
      Finset.sum_nonneg fun u _ => mul_nonneg (by positivity) (by split_ifs <;> norm_num)
    unfold failMass; linarith
  exact hsum_bd.trans (mul_le_mul_of_nonneg_left hfm_ge hMJ0)

end block_extend

/-! ## Section 7: `parSet` marginal, Jensen, and point-probability lemmas -/

section par_prob

private lemma avgPar_sq_le {c0 : ℝ} {K R : ℕ} (hc0 : 0 < c0) (hc0h : c0 ≤ 1 / 2) (hR : 2 ≤ R)
    (F : RPar K (nbMax c0) → ℝ) :
    avgPar c0 K R F ^ 2 ≤ avgPar c0 K R (fun θ => F θ ^ 2) := by
  have hne := parSet_nonempty (K := K) hc0 hc0h hR
  have hpos : (0 : ℝ) < (parSet c0 K R).card := Nat.cast_pos.2 hne.card_pos
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (parSet c0 K R) (fun _ => (1 : ℝ)) F
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
  unfold avgPar
  rw [mul_pow, inv_pow, sq ((parSet c0 K R).card : ℝ), mul_inv, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hpos.le)
  rw [inv_mul_le_iff₀ hpos]
  exact hcs

private lemma avgPar_dep_only_len {c0 : ℝ} {K R : ℕ} (hc0 : 0 < c0) (hc0h : c0 ≤ 1 / 2)
    (hR : 2 ≤ R) (f : (Fin K → ℕ) → ℝ) :
    avgPar c0 K R (fun θ => f θ.1) =
      ((Fintype.piFinset (fun _ : Fin K => lenSet c0 R)).card : ℝ)⁻¹ *
        ∑ ℓ ∈ Fintype.piFinset (fun _ : Fin K => lenSet c0 R), f ℓ := by
  set L := Fintype.piFinset (fun _ : Fin K => lenSet c0 R)
  set D := Fintype.piFinset (fun _ : Fin K => Fintype.piFinset (fun _ : Fin (nbMax c0) => depSet R))
  have hDne : D.Nonempty := Fintype.piFinset_nonempty.2 fun _ =>
    Fintype.piFinset_nonempty.2 fun _ => depSet_nonempty R
  have hDpos : (0 : ℝ) < D.card := Nat.cast_pos.2 hDne.card_pos
  unfold avgPar parSet
  change ((L ×ˢ D).card : ℝ)⁻¹ * ∑ θ ∈ L ×ˢ D, f θ.1 = _
  rw [Finset.card_product, Nat.cast_mul, mul_inv, Finset.sum_product]
  simp only [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
  field_simp [hDpos.ne']

private lemma avgPar_coord {c0 : ℝ} {K R : ℕ} (hc0 : 0 < c0) (hc0h : c0 ≤ 1 / 2) (hR : 2 ≤ R)
    (h : Fin K) (g : ℕ → ℝ) :
    avgPar c0 K R (fun θ => g (θ.1 h)) =
      ((lenSet c0 R).card : ℝ)⁻¹ * ∑ M ∈ lenSet c0 R, g M := by
  rw [avgPar_dep_only_len hc0 hc0h hR (fun ℓ => g (ℓ h))]
  set L := Fintype.piFinset (fun _ : Fin K => lenSet c0 R)
  have hMne := lenSet_nonempty hc0 hc0h hR
  obtain ⟨M₀, hM₀⟩ := lenSet_nonempty hc0 hc0h hR
  have hfib_eq : ∀ M ∈ lenSet c0 R,
      (L.filter (fun ℓ => ℓ h = M)).card = (L.filter (fun ℓ => ℓ h = M₀)).card := by
    intro M hM
    refine Finset.card_bij (fun ℓ _ => Function.update ℓ h M₀) ?_ ?_ ?_
    · intro ℓ hℓ
      rw [Finset.mem_filter] at hℓ ⊢
      refine ⟨Fintype.mem_piFinset.2 fun i => ?_, Function.update_self h M₀ ℓ⟩
      by_cases hi : i = h
      · subst hi; simpa using hM₀
      · rw [Function.update_of_ne hi]; exact Fintype.mem_piFinset.1 hℓ.1 i
    · intro ℓ₁ h1 ℓ₂ h2 heq
      rw [Finset.mem_filter] at h1 h2
      funext i
      by_cases hi : i = h
      · subst hi; exact h1.2.trans h2.2.symm
      · have := congrFun heq i
        rwa [Function.update_of_ne hi, Function.update_of_ne hi] at this
    · intro ℓ' hℓ'
      rw [Finset.mem_filter] at hℓ'
      refine ⟨Function.update ℓ' h M, Finset.mem_filter.2 ⟨Fintype.mem_piFinset.2 fun i => ?_,
        Function.update_self h M ℓ'⟩, ?_⟩
      · by_cases hi : i = h
        · subst hi; simpa using hM
        · rw [Function.update_of_ne hi]; exact Fintype.mem_piFinset.1 hℓ'.1 i
      · funext i
        by_cases hi : i = h
        · subst hi; simp [hℓ'.2]
        · simp [Function.update_of_ne hi]
  have hLcard : L.card = (lenSet c0 R).card * (L.filter (fun ℓ => ℓ h = M₀)).card := by
    have hsum := Finset.sum_card_fiberwise_eq_card_filter L (lenSet c0 R) (fun ℓ => ℓ h)
    have hflt : L.filter (fun ℓ => ℓ h ∈ lenSet c0 R) = L :=
      Finset.filter_true_of_mem fun ℓ hℓ => Fintype.mem_piFinset.1 hℓ h
    rw [hflt] at hsum
    rw [← hsum, Finset.sum_congr rfl hfib_eq, Finset.sum_const, smul_eq_mul]
  have hLpos : (0 : ℝ) < L.card := Nat.cast_pos.2
    (Fintype.piFinset_nonempty.2 fun _ => lenSet_nonempty hc0 hc0h hR).card_pos
  have hMpos : (0 : ℝ) < (lenSet c0 R).card := Nat.cast_pos.2 hMne.card_pos
  have hFpos : (0 : ℝ) < (L.filter (fun ℓ => ℓ h = M₀)).card := by
    have h1 : (L.card : ℝ) = ((lenSet c0 R).card : ℝ) * ((L.filter (fun ℓ => ℓ h = M₀)).card : ℝ) := by
      exact_mod_cast hLcard
    nlinarith
  rw [← Finset.sum_fiberwise_of_maps_to (s := L) (t := lenSet c0 R) (g := fun ℓ => ℓ h)
    (fun ℓ hℓ => Fintype.mem_piFinset.1 hℓ h)]
  have hcongr : ∑ M ∈ lenSet c0 R, ∑ ℓ ∈ L.filter (fun ℓ => ℓ h = M), g (ℓ h) =
      ((L.filter (fun ℓ => ℓ h = M₀)).card : ℝ) * ∑ M ∈ lenSet c0 R, g M := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun M hM => ?_
    rw [Finset.sum_congr rfl (fun ℓ hℓ => by rw [(Finset.mem_filter.1 hℓ).2]),
      Finset.sum_const, nsmul_eq_mul, hfib_eq M hM]
  rw [hcongr]
  have h1 : (L.card : ℝ) = ((lenSet c0 R).card : ℝ) * ((L.filter (fun ℓ => ℓ h = M₀)).card : ℝ) := by
    exact_mod_cast hLcard
  rw [h1]
  field_simp [hMpos.ne', hFpos.ne']

/-- Point-probability bound for `(blkStart θ h, θ.1 h)` at any later block `1 ≤ h.1`. -/
private lemma avgPar_blkStart_and_len_le {c0 : ℝ} {K R : ℕ} (hc0 : 0 < c0) (hc0h : c0 ≤ 1 / 2)
    (hR : 2 ≤ R) {h : Fin K} (hh1 : 1 ≤ h.1) {F : ℕ → ℕ → ℝ} (hF : ∀ j M, 0 ≤ F j M) :
    avgPar c0 K R (fun θ => F (blkStart θ h.1) (θ.1 h)) ≤
      ((lenSet c0 R).card : ℝ)⁻¹ * (R : ℝ)⁻¹ *
        ∑ M ∈ lenSet c0 R, ∑ j ∈ range (Bc c0 K * R + 1), F j M := by
  let bS : (Fin K → ℕ) → ℕ := fun ℓ => ∑ h' : Fin K, if h'.1 < h.1 then ℓ h' else 0
  have heq_bS : ∀ θ : RPar K (nbMax c0), blkStart θ h.1 = bS θ.1 := fun _ => rfl
  simp_rw [heq_bS]
  rw [avgPar_dep_only_len hc0 hc0h hR (fun ℓ => F (bS ℓ) (ℓ h))]
  set L := Fintype.piFinset (fun _ : Fin K => lenSet c0 R)
  have hMne := lenSet_nonempty hc0 hc0h hR
  have hLpos : (0 : ℝ) < L.card := Nat.cast_pos.2
    (Fintype.piFinset_nonempty.2 fun _ => hMne).card_pos
  have hMpos : (0 : ℝ) < (lenSet c0 R).card := Nat.cast_pos.2 hMne.card_pos
  have hRpos : (0 : ℝ) < R := by exact_mod_cast (by omega : 0 < R)
  have hbS_le : ∀ ℓ ∈ L, bS ℓ ∈ range (Bc c0 K * R + 1) := by
    intro ℓ hℓ
    obtain ⟨D₀, hD₀⟩ := (Fintype.piFinset_nonempty.2 fun _ : Fin K =>
      Fintype.piFinset_nonempty.2 fun _ : Fin (nbMax c0) => depSet_nonempty R)
    have hθ : (ℓ, D₀) ∈ parSet c0 K R := Finset.mem_product.2 ⟨hℓ, hD₀⟩
    exact Finset.mem_range.2 (Nat.lt_succ_of_le (blkStart_le_Bc hc0 hc0h hR hθ h.1))
  -- Fiber cardinality bound via injection `(ℓ, M₀, M₁) ↦ update (update ℓ 0 M₀) h M₁`
  have hfib_le : ∀ M ∈ lenSet c0 R, ∀ j ∈ range (Bc c0 K * R + 1),
      ((L.filter (fun ℓ => ℓ h = M ∧ bS ℓ = j)).card : ℝ) *
          ((lenSet c0 R).card : ℝ) * ((lenSet c0 R).card : ℝ) ≤ (L.card : ℝ) := by
    intro M _ j _
    set S := L.filter (fun ℓ => ℓ h = M ∧ bS ℓ = j)
    let h₀ : Fin K := ⟨0, by omega⟩
    have hne0 : h₀ ≠ h := fun heq => by have := congrArg Fin.val heq; simp [h₀] at this; omega
    let φ : (Fin K → ℕ) × ℕ × ℕ → (Fin K → ℕ) :=
      fun p => Function.update (Function.update p.1 h₀ p.2.1) h p.2.2
    have hcard_le : (S ×ˢ lenSet c0 R ×ˢ lenSet c0 R).card ≤ L.card := by
      refine Finset.card_le_card_of_injOn φ ?_ ?_
      · intro p hp
        simp only [Finset.mem_coe, Finset.mem_product] at hp
        obtain ⟨hpS, hM0, hM1⟩ := hp
        have hpL := (Finset.mem_filter.1 hpS).1
        refine Finset.mem_coe.2 (Fintype.mem_piFinset.2 fun i => ?_)
        by_cases hi : i = h
        · subst hi; simpa [φ] using hM1
        · by_cases hi0 : i = h₀
          · subst hi0; simp [φ, Function.update_of_ne hi, hM0]
          · simp [φ, Function.update_of_ne hi, Function.update_of_ne hi0,
              Fintype.mem_piFinset.1 hpL i]
      · intro p₁ hp₁ p₂ hp₂ heq
        simp only [Finset.mem_coe, Finset.mem_product] at hp₁ hp₂
        have hp1S := Finset.mem_filter.1 hp₁.1
        have hp2S := Finset.mem_filter.1 hp₂.1
        have hM1 : p₁.2.2 = p₂.2.2 := by
          have := congrFun heq h; simpa [φ] using this
        have hM0 : p₁.2.1 = p₂.2.1 := by
          have := congrFun heq h₀
          simpa [φ, Function.update_of_ne hne0] using this
        have hoth : ∀ i : Fin K, i ≠ h → i ≠ h₀ → p₁.1 i = p₂.1 i := by
          intro i hi hi0
          have := congrFun heq i
          simpa [φ, Function.update_of_ne hi, Function.update_of_ne hi0] using this
        have h_at_h : p₁.1 h = p₂.1 h := hp1S.2.1.trans hp2S.2.1.symm
        have h_at_0 : p₁.1 h₀ = p₂.1 h₀ := by
          have hsum_eq : bS p₁.1 = bS p₂.1 := hp1S.2.2.trans hp2S.2.2.symm
          have hsplit : ∀ ℓ : Fin K → ℕ,
              bS ℓ = ℓ h₀ + ∑ h' ∈ univ.erase h₀, if h'.1 < h.1 then ℓ h' else 0 := fun ℓ => by
            unfold bS
            rw [← Finset.add_sum_erase univ _ (Finset.mem_univ h₀), if_pos (by simp [h₀]; omega)]
          rw [hsplit p₁.1, hsplit p₂.1] at hsum_eq
          have hrest : ∑ h' ∈ univ.erase h₀, (if h'.1 < h.1 then p₁.1 h' else 0) =
              ∑ h' ∈ univ.erase h₀, (if h'.1 < h.1 then p₂.1 h' else 0) := by
            refine Finset.sum_congr rfl fun h' hh' => ?_
            split_ifs with hlt
            · exact hoth h' (fun hc => by subst hc; omega) (Finset.mem_erase.1 hh').1
            · rfl
          omega
        have hfun : p₁.1 = p₂.1 := by
          funext i
          by_cases hi : i = h
          · subst hi; exact h_at_h
          · by_cases hi0 : i = h₀
            · subst hi0; exact h_at_0
            · exact hoth i hi hi0
        exact Prod.ext hfun (Prod.ext hM0 hM1)
    have hprod_card : (S ×ˢ lenSet c0 R ×ˢ lenSet c0 R).card =
        S.card * (lenSet c0 R).card * (lenSet c0 R).card := by
      simp [Finset.card_product, mul_assoc]
    rw [hprod_card] at hcard_le
    exact_mod_cast hcard_le
  have hM_ge_R : (R : ℝ) ≤ ((lenSet c0 R).card : ℝ) := by
    have hge := lenSet_card_ge hc0 hc0h hR
    have : 4 * (R : ℝ) ≤ 2 * (R : ℝ) / c0 := (le_div_iff₀ hc0).2 (by nlinarith)
    linarith
  have hpart : ∑ ℓ ∈ L, F (bS ℓ) (ℓ h) =
      ∑ M ∈ lenSet c0 R, ∑ j ∈ range (Bc c0 K * R + 1),
        ((L.filter (fun ℓ => ℓ h = M ∧ bS ℓ = j)).card : ℝ) * F j M := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := L) (t := lenSet c0 R) (g := fun ℓ => ℓ h)
      (fun ℓ hℓ => Fintype.mem_piFinset.1 hℓ h)]
    refine Finset.sum_congr rfl fun M _ => ?_
    rw [← Finset.sum_fiberwise_of_maps_to (s := L.filter (fun ℓ => ℓ h = M))
      (t := range (Bc c0 K * R + 1)) (g := bS) (fun ℓ hℓ => hbS_le ℓ (Finset.mem_filter.1 hℓ).1)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.filter_filter]
    rw [Finset.sum_congr rfl fun ℓ hℓ => by
      obtain ⟨_, h1, h2⟩ := Finset.mem_filter.1 hℓ; rw [h1, h2]]
    simp
  rw [hpart, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun M hM => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj => ?_
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (hF j M)
  have hf := hfib_le M hM j hj
  have h1 : (L.card : ℝ)⁻¹ * ((L.filter (fun ℓ => ℓ h = M ∧ bS ℓ = j)).card : ℝ) ≤
      ((lenSet c0 R).card : ℝ)⁻¹ * ((lenSet c0 R).card : ℝ)⁻¹ := by
    rw [inv_mul_le_iff₀ hLpos]
    have h2 : ((L.filter (fun ℓ => ℓ h = M ∧ bS ℓ = j)).card : ℝ) ≤
        (L.card : ℝ) / (((lenSet c0 R).card : ℝ) * ((lenSet c0 R).card : ℝ)) := by
      rw [le_div_iff₀ (mul_pos hMpos hMpos)]; linarith
    have h3 : (L.card : ℝ) / (((lenSet c0 R).card : ℝ) * ((lenSet c0 R).card : ℝ)) =
        (L.card : ℝ) * (((lenSet c0 R).card : ℝ)⁻¹ * ((lenSet c0 R).card : ℝ)⁻¹) := by
      rw [div_eq_mul_inv, mul_inv]
    linarith
  have h2 : ((lenSet c0 R).card : ℝ)⁻¹ ≤ (R : ℝ)⁻¹ :=
    inv_anti₀ hRpos hM_ge_R
  exact h1.trans (mul_le_mul_of_nonneg_left h2 (inv_nonneg.2 hMpos.le))

end par_prob

/-! ## Section 8: Dart kernel decomposition `K^{(0)}, K^{(1)}` and `PosRows` bounds -/

section dart_rows

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

private def dartCoef0 (d : ℕ) (p z : V) (M : ℕ) (y : V) : ℝ :=
  -(∑ _q ∈ (rtPre G p z M).filter (fun q => q.getLastD z = y), ((d : ℝ)⁻¹) ^ M)

private def dartCoef1 (d : ℕ) (lam : V → ℝ) (p z : V) (M : ℕ) (y : V) : ℝ :=
  -(∑ q ∈ (rtPre G p z M).filter (fun q => prd p q M = y),
      ((d : ℝ)⁻¹) ^ M * SCCutsPre.sRow (SCProb.hcMu G lam) (prd p q M) (vtx z q M))

private lemma dartKer_eq_add {d : ℕ} {lam : V → ℝ} (hlam : ∀ v, 0 ≤ lam v)
    (p z : V) (M : ℕ) (σ : V → Bool) :
    dartKer G d lam p z M σ =
      (∑ y, dartCoef0 G d p z M y * SCPositive.centSpin G lam σ y) +
      (∑ y, dartCoef1 G d lam p z M y * SCPositive.centSpin G lam σ y) := by
  unfold dartKer
  have hstep : ∀ q ∈ rtPre G p z M,
      ((d : ℝ)⁻¹) ^ M * SCCutsPre.Yrow (SCProb.hcMu G lam) (prd p q M) (vtx z q M) σ =
      (-(((d : ℝ)⁻¹) ^ M) * SCPositive.centSpin G lam σ (q.getLastD z)) +
      (-(((d : ℝ)⁻¹) ^ M * SCCutsPre.sRow (SCProb.hcMu G lam) (prd p q M) (vtx z q M)) *
        SCPositive.centSpin G lam σ (prd p q M)) := by
    intro q hq
    have hlen := (rtPre_props G hq).2.2.2.1
    have hlast : vtx z q M = q.getLastD z := by
      rw [vtx_eq_getElem (by omega), getLastD_eq_getElem_of_length z hlen]
    rw [Yrow_eq_centSpin G hlam, hlast]
    ring
  rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib]
  congr 1
  · rw [← Finset.sum_fiberwise (s := rtPre G p z M) (g := fun q => q.getLastD z)]
    refine Finset.sum_congr rfl fun y _ => ?_
    unfold dartCoef0
    rw [neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun q hq => ?_
    rw [(Finset.mem_filter.1 hq).2]; ring
  · rw [← Finset.sum_fiberwise (s := rtPre G p z M) (g := fun q => prd p q M)]
    refine Finset.sum_congr rfl fun y _ => ?_
    unfold dartCoef1
    rw [neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun q hq => ?_
    rw [(Finset.mem_filter.1 hq).2]; ring

private lemma abs_dartCoef0_le (d : ℕ) (p z : V) (M : ℕ) (y : V) :
    |dartCoef0 G d p z M y| ≤ Walks.greenLen G d M z y := by
  unfold dartCoef0
  rw [abs_neg, abs_of_nonneg (Finset.sum_nonneg fun _ _ => by positivity),
    greenLen_eq_sum_pl G d M z y]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
  intro q hq
  rw [Finset.mem_filter] at hq ⊢
  rw [rtPre, Finset.mem_filter] at hq
  rw [Walks.pl_eq_filter, Finset.mem_filter]
  exact ⟨⟨hq.1.1, hq.2⟩, hq.1.2.1⟩

private lemma abs_dartCoef1_le {d : ℕ} (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1)
    {lam : V → ℝ} (hlam : ∀ v, 0 ≤ lam v) {p z : V} (hadj : G.Adj p z)
    {M : ℕ} (hM : 1 ≤ M) (y : V) :
    |dartCoef1 G d lam p z M y| ≤ Walks.greenLen G d (M - 1) z y := by
  unfold dartCoef1
  rw [abs_neg]
  have h1 : |∑ q ∈ (rtPre G p z M).filter (fun q => prd p q M = y),
        ((d : ℝ)⁻¹) ^ M * SCCutsPre.sRow (SCProb.hcMu G lam) (prd p q M) (vtx z q M)| ≤
      ∑ _q ∈ (rtPre G p z M).filter (fun q => prd p q M = y), ((d : ℝ)⁻¹) ^ M := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q hq => ?_)
    have hqr := (Finset.mem_filter.1 hq).1
    have hadj_q := rtPre_adj_prd_vtx G hadj hqr le_rfl
    obtain ⟨hs0, hs1⟩ := sRow_bounds G hlam hadj_q
    rw [abs_mul, abs_of_nonneg (by positivity), abs_of_nonneg hs0]
    exact mul_le_of_le_one_right (by positivity) hs1
  have h2 : ∑ _q ∈ (rtPre G p z M).filter (fun q => prd p q M = y), ((d : ℝ)⁻¹) ^ M ≤
      ∑ _q' ∈ (rtPre G p z (M - 1)).filter (fun q' => q'.getLastD z = y),
        ((d : ℝ)⁻¹) ^ (M - 1) := by
    rw [← Finset.sum_fiberwise_of_maps_to
      (s := (rtPre G p z M).filter (fun q => prd p q M = y))
      (t := (rtPre G p z (M - 1)).filter (fun q' => q'.getLastD z = y))
      (g := fun q : List V => q.take M) (fun q hq => by
        rw [Finset.mem_filter] at hq ⊢
        have hqt := rtPre_take G hq.1 (show M - 1 ≤ M by omega)
        rw [show M - 1 + 1 = M by omega] at hqt
        refine ⟨hqt, ?_⟩
        have hlen := (rtPre_props G hq.1).2.2.2.1
        have hlt : (q.take M).length = (M - 1) + 1 := by rw [List.length_take, hlen]; omega
        rw [getLastD_eq_getElem_of_length z hlt, List.getElem_take,
          ← prd_eq_getElem hM (by omega), hq.2])]
    refine Finset.sum_le_sum fun q' hq' => ?_
    have hq'r := (Finset.mem_filter.1 hq').1
    have hq'len := (rtPre_props G hq'r).2.2.2.1
    have hsub : ((rtPre G p z M).filter (fun q => prd p q M = y)).filter (fun q => q.take M = q') ⊆
        extSet G p z q' 1 := by
      intro q hq
      rw [Finset.mem_filter, Finset.mem_filter] at hq
      rw [extSet, Finset.mem_filter]
      refine ⟨by simpa [hq'len, show M - 1 + 1 = M by omega] using hq.1.1, ?_⟩
      rw [← hq.2]; exact List.take_prefix _ _
    have hcard := (Nat.cast_le (α := ℝ).2 (Finset.card_le_card hsub)).trans
      (card_extSet_le G hdeg hadj hq'r 1)
    rw [Finset.sum_const, nsmul_eq_mul]
    have hdpos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
    calc _ ≤ (d : ℝ) ^ 1 * ((d : ℝ)⁻¹) ^ M := mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = (d : ℝ) * ((d : ℝ)⁻¹ * ((d : ℝ)⁻¹) ^ (M - 1)) := by
          rw [pow_one, ← pow_succ', show M - 1 + 1 = M by omega]
      _ = ((d : ℝ) * (d : ℝ)⁻¹) * ((d : ℝ)⁻¹) ^ (M - 1) := by ring
      _ = ((d : ℝ)⁻¹) ^ (M - 1) := by rw [mul_inv_cancel₀ hdpos.ne', one_mul]
  have h3 : ∑ _q' ∈ (rtPre G p z (M - 1)).filter (fun q' => q'.getLastD z = y),
        ((d : ℝ)⁻¹) ^ (M - 1) ≤ Walks.greenLen G d (M - 1) z y := by
    rw [greenLen_eq_sum_pl G d (M - 1) z y]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
    intro q' hq'
    rw [Finset.mem_filter] at hq' ⊢
    rw [rtPre, Finset.mem_filter] at hq'
    rw [Walks.pl_eq_filter, Finset.mem_filter]
    exact ⟨⟨hq'.1.1, hq'.2⟩, hq'.1.2.1⟩
  exact h1.trans (h2.trans h3)

private lemma sq3_le' (u v w : ℝ) : (u + v + w) ^ 2 ≤ 3 * u ^ 2 + 3 * v ^ 2 + 3 * w ^ 2 := by
  nlinarith [sq_nonneg (u - v), sq_nonneg (v - w), sq_nonneg (u - w)]

private lemma sq2_le' (u v : ℝ) : (u + v) ^ 2 ≤ 2 * u ^ 2 + 2 * v ^ 2 := by
  nlinarith [sq_nonneg (u - v)]

private abbrev Idx1 (ι : Type) (R : ι → ℕ) (c0 : ℝ) (R0 : ℕ) : Type :=
  Σ i : {i : ι // R0 ≤ R i}, {M : ℕ // M ∈ lenSet c0 (R i.1)} × Bool

private abbrev Idx2 (V : Type) (S : Finset ℕ) (c0 : ℝ) : Type :=
  Σ k : {k : ℕ // k ∈ S}, V × V × {M : ℕ // M ∈ lenSet c0 (2 ^ k.1)} × Bool

end dart_rows

/-! ## Section 9: Modular assembly helpers and main theorem `t42_proof` -/

section t42_helpers

open Classical

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Part 1 helper: deterministic bound on the block-extension difference `FA` for one row. -/
private lemma t42_FA_bound {d : ℕ} (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1)
    {Cs ρ κ C8 CJ2 c0 : ℝ} (hCs0 : 0 ≤ Cs)
    (hCs : ∀ h : ℕ, 1 ≤ h → |(SCAng.fwd d)^[h] 0 - (SCAng.fwd d)^[h - 1] 0| ≤ Cs / Real.sqrt h)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hκ : 0 < κ) (hC8 : 0 ≤ C8) (hCJ2 : 0 ≤ CJ2)
    (hc0 : 0 < c0) (hc0h : c0 ≤ 1 / 2)
    {K R0 : ℕ} (hR0_2 : 2 ≤ R0)
    (hR_half_all : ∀ {r : ℕ}, R0 ≤ r → (Cs / (1 - (d : ℝ)⁻¹)) / Real.sqrt r ≤ 1 / 2)
    {lam : V → ℝ} (hlam : ∀ v, 0 ≤ lam v) {O : Finset V} {W : V → ℝ}
    {a₀ x : V} (hadj : G.Adj a₀ x)
    (hVpos : 0 < SCCutsPre.Vc G d W x) (hVle1 : SCCutsPre.Vc G d W x ≤ 1)
    (hj2 : avgPar c0 K (Rsc G d c0 W x) (fun θ =>
      failMass G d c0 W O (Rsc G d c0 W x) θ a₀ x) ≤
      CJ2 * SCCutsPre.Vc G d W x ^ ((4 : ℝ) / 5))
    (hJ8_at : ∀ θ ∈ parSet c0 K (Rsc G d c0 W x),
      ∀ t₀ t₁ : ℕ, t₀ ≤ t₁ → t₁ ≤ totLen θ → t₁ - t₀ ≤ Bc c0 K * Rsc G d c0 W x →
      ∀ u ∈ rtPre G a₀ x t₁,
      (∀ k < nBat (Rsc G d c0 W x) θ, (batAt (Rsc G d c0 W x) θ k).start < t₁ →
        chkAt G d c0 W O (Rsc G d c0 W x) θ a₀ x u k) →
      ∀ σ : V → Bool, 0 < SCProb.hcMu G lam σ →
        |∏ s ∈ Ico t₀ t₁, (-stepF G d lam (Rsc G d c0 W x) θ a₀ x u s σ) -
            ∏ s ∈ Ico t₀ t₁, T0Ref d G (Rsc G d c0 W x) θ a₀ x u s σ| ≤
          C8 * (ρ ^ t₀ + (Rsc G d c0 W x : ℝ) * Real.exp (-(κ * (Rsc G d c0 W x : ℝ)))) *
            ∏ s ∈ Ico t₀ t₁, T0Ref d G (Rsc G d c0 W x) θ a₀ x u s σ)
    {σ : V → Bool} (hσ : 0 < SCProb.hcMu G lam σ) :
    (if R0 ≤ Rsc G d c0 W x then avgPar c0 K (Rsc G d c0 W x) (fun θ =>
      termOne G d lam c0 W O (Rsc G d c0 W x) θ a₀ x σ -
        termOneExt G d lam c0 W O (Rsc G d c0 W x) θ a₀ x σ) else 0) ^ 2 ≤
      (CJ2 * (2 + C8 * (1 + 1 / κ)) ^ K *
        Real.exp (((K : ℝ) * (d : ℝ) * (Cs / (1 - (d : ℝ)⁻¹)) * (Bc c0 K : ℝ)) ^ 2 /
          (4 * (3 * Real.log (d : ℝ) / (10 * c0))))) ^ 2 *
        SCCutsPre.Vc G d W x := by
  set C7 := Cs / (1 - (d : ℝ)⁻¹)
  set αR := 3 * Real.log (d : ℝ) / (10 * c0)
  set βR := (K : ℝ) * (d : ℝ) * C7 * (Bc c0 K : ℝ)
  set Cdiff := CJ2 * (2 + C8 * (1 + 1 / κ)) ^ K * Real.exp (βR ^ 2 / (4 * αR))
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hαR : 0 < αR := by
    have hlog : 0 < Real.log (d : ℝ) := Real.log_pos (by linarith)
    positivity
  have hVnn : 0 ≤ SCCutsPre.Vc G d W x := hVpos.le
  set Rx := Rsc G d c0 W x with hRxdef
  by_cases hRi : R0 ≤ Rx
  · rw [if_pos hRi]
    have hR2 : 2 ≤ Rx := le_trans hR0_2 hRi
    have hR_half : C7 / Real.sqrt Rx ≤ 1 / 2 := hR_half_all hRi
    set MJ : ℝ := (2 + C8 * (1 + 1 / κ)) ^ K * Real.exp (βR * Real.sqrt Rx)
    have hMJ0 : 0 ≤ MJ := by positivity
    have hpt : ∀ θ ∈ parSet c0 K Rx,
        |termOne G d lam c0 W O Rx θ a₀ x σ - termOneExt G d lam c0 W O Rx θ a₀ x σ| ≤
          MJ * failMass G d c0 W O Rx θ a₀ x := by
      intro θ hθ
      refine abs_termOne_sub_termOneExt_le G hd hdeg hc0 hc0h hR2 hlam hadj hθ σ hMJ0
        fun h u hu hlive => ?_
      have hok : okBef G d c0 W O Rx θ a₀ x u (kStart Rx θ h.1) :=
        fun k' hk' => hlive k' (le_of_lt hk')
      exact abs_Jm_le_exp_sqrt G hd hCs0 hCs hρ0 hρ1 hκ hC8 hc0 hc0h hR2 hR_half hadj hθ
        (hJ8_at θ hθ) (le_of_lt h.2) le_rfl hu hok hσ
    have havg_bd : |avgPar c0 K Rx (fun θ =>
          termOne G d lam c0 W O Rx θ a₀ x σ - termOneExt G d lam c0 W O Rx θ a₀ x σ)| ≤
        MJ * avgPar c0 K Rx (fun θ => failMass G d c0 W O Rx θ a₀ x) := by
      unfold avgPar
      rw [abs_mul, abs_of_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)), ← mul_assoc,
        mul_comm MJ, mul_assoc, Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left
        ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hpt))
        (inv_nonneg.2 (Nat.cast_nonneg _))
    have hidx : 1 ≤ SCTransport.scIdx d c0 (SCCutsPre.Vc G d W x) := by
      by_contra h0
      have h0' : SCTransport.scIdx d c0 (SCCutsPre.Vc G d W x) = 0 := by omega
      have : Rx = 1 := by simp [hRxdef, Rsc, h0']
      omega
    have hVup : SCCutsPre.Vc G d W x ≤ (d : ℝ) ^ (-(Rx : ℝ) / c0) := by
      have hsc := (SCTransport.scale_bounds hd hc0 hVpos hVle1).2 hidx
      simpa [hRxdef, Rsc] using hsc
    have hV45 : SCCutsPre.Vc G d W x ^ ((4 : ℝ) / 5) ≤
        Real.exp (-(αR * (Rx : ℝ))) * Real.sqrt (SCCutsPre.Vc G d W x) := by
      rw [Real.sqrt_eq_rpow]
      have hsp : SCCutsPre.Vc G d W x ^ ((4 : ℝ) / 5) =
          SCCutsPre.Vc G d W x ^ ((3 : ℝ) / 10) * SCCutsPre.Vc G d W x ^ ((1 : ℝ) / 2) := by
        rw [← Real.rpow_add hVpos]; norm_num
      rw [hsp]
      refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hVpos.le _)
      have hdu : (d : ℝ) ^ (-(Rx : ℝ) / c0) = Real.exp (-(Real.log (d : ℝ) * (Rx : ℝ) / c0)) := by
        rw [Real.rpow_def_of_pos (by linarith : (0 : ℝ) < d)]; congr 1; ring
      rw [hdu] at hVup
      calc SCCutsPre.Vc G d W x ^ ((3 : ℝ) / 10)
          ≤ (Real.exp (-(Real.log (d : ℝ) * (Rx : ℝ) / c0))) ^ ((3 : ℝ) / 10) :=
            Real.rpow_le_rpow hVpos.le hVup (by norm_num)
        _ = Real.exp (-(αR * (Rx : ℝ))) := by
            rw [← Real.exp_mul]; congr 1; simp only [αR]; ring
    have hexp_bd : Real.exp (βR * Real.sqrt Rx) * Real.exp (-(αR * (Rx : ℝ))) ≤
        Real.exp (βR ^ 2 / (4 * αR)) := by
      rw [← Real.exp_add, show βR * Real.sqrt Rx + -(αR * (Rx : ℝ)) =
          βR * Real.sqrt Rx - αR * (Rx : ℝ) by ring]
      exact exp_sqrt_sub_lin_le' hαR (Nat.cast_nonneg _)
    have habs_le : |avgPar c0 K Rx (fun θ =>
          termOne G d lam c0 W O Rx θ a₀ x σ - termOneExt G d lam c0 W O Rx θ a₀ x σ)| ≤
        Cdiff * Real.sqrt (SCCutsPre.Vc G d W x) := by
      calc _ ≤ MJ * (CJ2 * SCCutsPre.Vc G d W x ^ ((4 : ℝ) / 5)) :=
            havg_bd.trans (mul_le_mul_of_nonneg_left hj2 hMJ0)
        _ ≤ MJ * (CJ2 * (Real.exp (-(αR * (Rx : ℝ))) * Real.sqrt (SCCutsPre.Vc G d W x))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hV45 hCJ2) hMJ0
        _ = CJ2 * (2 + C8 * (1 + 1 / κ)) ^ K *
              (Real.exp (βR * Real.sqrt Rx) * Real.exp (-(αR * (Rx : ℝ)))) *
              Real.sqrt (SCCutsPre.Vc G d W x) := by simp only [MJ]; ring
        _ ≤ Cdiff * Real.sqrt (SCCutsPre.Vc G d W x) := by
            refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
            exact mul_le_mul_of_nonneg_left hexp_bd (by positivity)
    have hsq := pow_le_pow_left₀ (abs_nonneg _) habs_le 2
    rw [sq_abs, mul_pow, Real.sq_sqrt hVnn] at hsq
    exact hsq
  · rw [if_neg hRi, sq, mul_zero]; positivity

/-- Case-1 `PosRows` for block 0 (`FB`). -/
private def t42_rows1 (d : ℕ) (lam : V → ℝ) (c0 : ℝ) (W : V → ℝ) (R0 : ℕ)
    {ι : Type} [Fintype ι] [DecidableEq ι] (a x : ι → V) :
    SCPositive.PosRows (Idx1 ι (fun i => Rsc G d c0 W (x i)) c0 R0) V :=
  { org := fun r => x r.1.1
    sorg := fun r => x r.1.1
    len := fun r => if r.2.2 then r.2.1.1 - 1 else r.2.1.1
    wt := fun r => ((lenSet c0 (Rsc G d c0 W (x r.1.1))).card : ℝ)⁻¹
    coef := fun r y =>
      if r.2.2 then dartCoef1 G d lam (a r.1.1) (x r.1.1) r.2.1.1 y
      else dartCoef0 G d (a r.1.1) (x r.1.1) r.2.1.1 y
    sc := fun r => SCTransport.scIdx d c0 (SCCutsPre.Vc G d W (x r.1.1)) }

/-- Verification of (Q6) Case 1 hypotheses and quadratic domination for block 0. -/
private lemma t42_rows1_props {d : ℕ} (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1)
    {c0 : ℝ} (hc0 : 0 < c0) (hc0h : c0 ≤ 1 / 2) {K R0 mult : ℕ} (hKpos : 0 < K) (hR0_2 : 2 ≤ R0)
    (Pth : List V) {lam : V → ℝ} (hlam : ∀ v, 0 ≤ lam v) (O : Finset V) (W : V → ℝ)
    {ι : Type} [Fintype ι] [DecidableEq ι] (a x : ι → V)
    (hdart : ∀ i, G.Adj (a i) (x i))
    (hroot_A : ∀ i, x i ∈ SCTransport.setA G Pth)
    (hmult : ∀ z, (univ.filter (fun i => x i = z)).card ≤ mult)
    (hVbd : ∀ z, 0 < SCCutsPre.Vc G d W z ∧ SCCutsPre.Vc G d W z ≤ 1) :
    let rows1 := t42_rows1 G d lam c0 W R0 a x
    SCPositive.RowsKernel G d 1 rows1 ∧
    (∀ z, SCPositive.orgWt rows1 z ≤
      (2 * (mult : ℝ)) * SCTransport.ind (SCTransport.setA G Pth) z) ∧
    SCTransportB.LenC1 G d 2 10 (SCCutsPre.cutCharge G d) W rows1 ∧
    (∀ σ, ∑ i, (if R0 ≤ Rsc G d c0 W (x i) then avgPar c0 K (Rsc G d c0 W (x i)) (fun θ =>
        termOneExtBlk G d lam c0 W O (Rsc G d c0 W (x i)) θ (a i) (x i) ⟨0, hKpos⟩ σ) else 0) ^ 2 ≤
      2 * ∑ r, rows1.wt r * (∑ y, rows1.coef r y * SCPositive.centSpin G lam σ y) ^ 2) := by
  intro rows1
  let R : ι → ℕ := fun i => Rsc G d c0 W (x i)
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r
    refine ⟨by dsimp only [rows1, t42_rows1]; positivity, Or.inl rfl, fun y => ?_⟩
    have hR2 : 2 ≤ R r.1.1 := le_trans hR0_2 r.1.2
    have hM2 : 2 ≤ r.2.1.1 := (lenSet_mem_props hc0 hc0h hR2 r.2.1.2).2.2.2.1
    simp only [rows1, t42_rows1, one_mul]
    split_ifs
    · exact abs_dartCoef1_le G hd hdeg hlam (hdart r.1.1) (by omega) y
    · exact abs_dartCoef0_le G d (a r.1.1) (x r.1.1) r.2.1.1 y
  · intro z
    unfold SCPositive.orgWt SCTransport.ind
    by_cases hzA : z ∈ SCTransport.setA G Pth
    · rw [if_pos hzA, mul_one]
      have hrew : ∑ r ∈ univ.filter (fun r : Idx1 ι R c0 R0 => rows1.org r = z), rows1.wt r =
          ∑ i ∈ (univ : Finset {i : ι // R0 ≤ R i}).filter (fun i => x i.1 = z),
            ∑ _p : {M : ℕ // M ∈ lenSet c0 (R i.1)} × Bool,
              ((lenSet c0 (R i.1)).card : ℝ)⁻¹ := by
        rw [Finset.sum_filter, Fintype.sum_sigma, Finset.sum_filter]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hix : x i.1 = z
        · simp [rows1, t42_rows1, R, hix]
        · simp [rows1, t42_rows1, R, hix]
      rw [hrew]
      have hinner : ∀ i : {i : ι // R0 ≤ R i},
          ∑ _p : {M : ℕ // M ∈ lenSet c0 (R i.1)} × Bool, ((lenSet c0 (R i.1)).card : ℝ)⁻¹ = 2 := by
        intro i
        have hne := lenSet_nonempty hc0 hc0h (le_trans hR0_2 i.2)
        have hpos : (0 : ℝ) < (lenSet c0 (R i.1)).card := Nat.cast_pos.2 hne.card_pos
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_coe,
          Fintype.card_bool, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
        field_simp [hpos.ne']
      simp_rw [hinner]
      rw [Finset.sum_const, nsmul_eq_mul]
      have hcard_le : ((univ : Finset {i : ι // R0 ≤ R i}).filter (fun i => x i.1 = z)).card ≤
          (univ.filter (fun i : ι => x i = z)).card := by
        refine Finset.card_le_card_of_injOn Subtype.val ?_ ?_
        · intro i hi; simp at hi ⊢; exact hi
        · intro i₁ _ i₂ _ heq; exact Subtype.ext heq
      have hle : (((univ : Finset {i : ι // R0 ≤ R i}).filter (fun i => x i.1 = z)).card : ℝ) ≤
          (mult : ℝ) := by exact_mod_cast hcard_le.trans (hmult z)
      linarith
    · rw [if_neg hzA, mul_zero]
      have hemp : univ.filter (fun r : Idx1 ι R c0 R0 => rows1.org r = z) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro r _ hEq
        exact hzA (hEq ▸ hroot_A r.1.1)
      rw [hemp, Finset.sum_empty]
  · intro r
    have hR2 : 2 ≤ R r.1.1 := le_trans hR0_2 r.1.2
    have hMp := lenSet_mem_props hc0 hc0h hR2 r.2.1.2
    have hVpos := (hVbd (x r.1.1)).1
    have hVle1 := (hVbd (x r.1.1)).2
    have hd1 : (1 : ℝ) < d := by linarith
    have hiv : 0 < 1 / SCCutsPre.Vc G d W (x r.1.1) := by positivity
    have hidx : 1 ≤ SCTransport.scIdx d c0 (SCCutsPre.Vc G d W (x r.1.1)) := by
      by_contra h0
      have h0' : SCTransport.scIdx d c0 (SCCutsPre.Vc G d W (x r.1.1)) = 0 := by omega
      have : R r.1.1 = 1 := by simp [R, Rsc, h0']
      omega
    have hsc := SCTransport.scale_bounds hd hc0 hVpos hVle1
    have hlo_sc : (d : ℝ) ^ (-(2 * (R r.1.1 : ℝ)) / c0) < SCCutsPre.Vc G d W (x r.1.1) := by
      simpa [R, Rsc] using hsc.1
    have hhi_sc : SCCutsPre.Vc G d W (x r.1.1) ≤ (d : ℝ) ^ (-(R r.1.1 : ℝ) / c0) := by
      simpa [R, Rsc] using hsc.2 hidx
    have hlog_lt : Real.logb (d : ℝ) (1 / SCCutsPre.Vc G d W (x r.1.1)) <
        2 * (R r.1.1 : ℝ) / c0 := by
      rw [Real.logb_lt_iff_lt_rpow hd1 hiv]
      have h1 : (d : ℝ) ^ (-(2 * (R r.1.1 : ℝ)) / c0) =
          ((d : ℝ) ^ (2 * (R r.1.1 : ℝ) / c0))⁻¹ := by
        rw [neg_div, Real.rpow_neg (by linarith)]
      rw [h1] at hlo_sc
      rw [one_div]
      exact (inv_lt_comm₀ hVpos (Real.rpow_pos_of_pos (by linarith) _)).2 hlo_sc
    have hlog_ge : (R r.1.1 : ℝ) / c0 ≤ Real.logb (d : ℝ) (1 / SCCutsPre.Vc G d W (x r.1.1)) := by
      rw [Real.le_logb_iff_rpow_le hd1 hiv]
      have h1 : (d : ℝ) ^ (-(R r.1.1 : ℝ) / c0) = ((d : ℝ) ^ ((R r.1.1 : ℝ) / c0))⁻¹ := by
        rw [neg_div, Real.rpow_neg (by linarith)]
      rw [h1] at hhi_sc
      rw [one_div]
      exact (le_inv_comm₀ (Real.rpow_pos_of_pos (by linarith) _) hVpos).2 hhi_sc
    have hrIdx_lt : (SCTransport.rIdx d (SCCutsPre.Vc G d W (x r.1.1)) : ℝ) <
        2 * (R r.1.1 : ℝ) / c0 + 1 := by
      unfold SCTransport.rIdx
      have h1 : (⌈Real.logb (d : ℝ) (1 / SCCutsPre.Vc G d W (x r.1.1))⌉₊ : ℝ) <
          Real.logb (d : ℝ) (1 / SCCutsPre.Vc G d W (x r.1.1)) + 1 :=
        Nat.ceil_lt_add_one (Real.logb_nonneg hd1 ((one_le_div hVpos).2 hVle1))
      linarith
    have hrIdx_ge : (R r.1.1 : ℝ) / c0 ≤
        (SCTransport.rIdx d (SCCutsPre.Vc G d W (x r.1.1)) : ℝ) :=
      hlog_ge.trans (Nat.le_ceil _)
    have hM_le_len : (r.2.1.1 : ℝ) - 1 ≤ (rows1.len r : ℝ) := by
      simp only [rows1, t42_rows1]
      split_ifs
      · rw [Nat.cast_sub (by omega : 1 ≤ r.2.1.1), Nat.cast_one]
      · linarith
    have hlen_le_M : (rows1.len r : ℝ) ≤ (r.2.1.1 : ℝ) := by
      simp only [rows1, t42_rows1]
      split_ifs
      · exact_mod_cast Nat.sub_le r.2.1.1 1
      · exact le_rfl
    constructor
    · have h25 : 2 * (R r.1.1 : ℝ) / c0 ≤ 5 * (R r.1.1 : ℝ) / c0 := by
        rw [mul_div_assoc, mul_div_assoc]
        nlinarith [div_nonneg (Nat.cast_nonneg (R r.1.1)) hc0.le]
      have hreal : (SCTransport.rIdx d (SCCutsPre.Vc G d W (x r.1.1)) : ℝ) ≤
          ((rows1.len r + 2 : ℕ) : ℝ) := by
        push_cast; linarith [hrIdx_lt, hMp.2.1, hM_le_len, h25]
      exact_mod_cast hreal
    · have h10 : 10 * (R r.1.1 : ℝ) / c0 = 10 * ((R r.1.1 : ℝ) / c0) := by ring
      have hreal : (rows1.len r : ℝ) ≤
          ((10 * (1 + SCTransport.rIdx d (SCCutsPre.Vc G d W (x r.1.1))) : ℕ) : ℝ) := by
        push_cast; linarith [hrIdx_ge, hMp.2.2.1, hlen_le_M, h10]
      exact_mod_cast hreal
  · intro σ
    rw [Fintype.sum_sigma, Finset.mul_sum]
    have hsum_filt' : ∑ i : ι, (if R0 ≤ R i then avgPar c0 K (R i) (fun θ =>
          termOneExtBlk G d lam c0 W O (R i) θ (a i) (x i) ⟨0, hKpos⟩ σ) else 0) ^ 2 =
        ∑ i : {i : ι // R0 ≤ R i}, avgPar c0 K (R i.1) (fun θ =>
          termOneExtBlk G d lam c0 W O (R i.1) θ (a i.1) (x i.1) ⟨0, hKpos⟩ σ) ^ 2 := by
      have h1 : ∑ i : ι, (if R0 ≤ R i then avgPar c0 K (R i) (fun θ =>
            termOneExtBlk G d lam c0 W O (R i) θ (a i) (x i) ⟨0, hKpos⟩ σ) else 0) ^ 2 =
          ∑ i ∈ univ.filter (fun i => R0 ≤ R i), avgPar c0 K (R i) (fun θ =>
            termOneExtBlk G d lam c0 W O (R i) θ (a i) (x i) ⟨0, hKpos⟩ σ) ^ 2 := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases h : R0 ≤ R i <;> simp [h]
      rw [h1]
      exact Finset.sum_subtype (p := fun i => R0 ≤ R i) (univ.filter (fun i => R0 ≤ R i))
        (fun i => by simp) (fun i => avgPar c0 K (R i) (fun θ =>
          termOneExtBlk G d lam c0 W O (R i) θ (a i) (x i) ⟨0, hKpos⟩ σ) ^ 2)
    rw [hsum_filt']
    refine Finset.sum_le_sum fun i _ => ?_
    have hR2 : 2 ≤ R i.1 := le_trans hR0_2 i.2
    have h1 := avgPar_sq_le (K := K) hc0 hc0h hR2
      (fun θ => termOneExtBlk G d lam c0 W O (R i.1) θ (a i.1) (x i.1) ⟨0, hKpos⟩ σ)
    have hblk0 : ∀ θ ∈ parSet c0 K (R i.1),
        termOneExtBlk G d lam c0 W O (R i.1) θ (a i.1) (x i.1) ⟨0, hKpos⟩ σ ^ 2 ≤
          dartKer G d lam (a i.1) (x i.1) (θ.1 ⟨0, hKpos⟩) σ ^ 2 := by
      intro θ _
      unfold termOneExtBlk
      rw [blkStart_zero, rtPre_zero G (G.ne_of_adj (hdart i.1))]
      simp only [Finset.sum_singleton, pow_zero, one_mul, Jm, Finset.range_zero, Finset.prod_empty,
        prd, ↓reduceIte, vtx, List.getD_cons_zero]
      split_ifs <;> simp [sq_nonneg]
    have h2 : avgPar c0 K (R i.1) (fun θ =>
          termOneExtBlk G d lam c0 W O (R i.1) θ (a i.1) (x i.1) ⟨0, hKpos⟩ σ ^ 2) ≤
        avgPar c0 K (R i.1) (fun θ => dartKer G d lam (a i.1) (x i.1) (θ.1 ⟨0, hKpos⟩) σ ^ 2) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum hblk0) (inv_nonneg.2 (Nat.cast_nonneg _))
    rw [avgPar_coord hc0 hc0h hR2 ⟨0, hKpos⟩ (fun M => dartKer G d lam (a i.1) (x i.1) M σ ^ 2)]
      at h2
    have h3 : ((lenSet c0 (R i.1)).card : ℝ)⁻¹ *
          ∑ M ∈ lenSet c0 (R i.1), dartKer G d lam (a i.1) (x i.1) M σ ^ 2 ≤
        2 * ∑ p : {M : ℕ // M ∈ lenSet c0 (R i.1)} × Bool,
          rows1.wt ⟨i, p⟩ * (∑ y, rows1.coef ⟨i, p⟩ y * SCPositive.centSpin G lam σ y) ^ 2 := by
      rw [Fintype.sum_prod_type, Finset.mul_sum, Finset.mul_sum]
      rw [← Finset.sum_coe_sort (lenSet c0 (R i.1))]
      refine Finset.sum_le_sum fun M _ => ?_
      simp only [Fintype.sum_bool, rows1, t42_rows1, ↓reduceIte, Bool.false_eq_true]
      rw [dartKer_eq_add G hlam (a i.1) (x i.1) M.1 σ]
      have hsq := sq2_le' (∑ y, dartCoef0 G d (a i.1) (x i.1) M.1 y * SCPositive.centSpin G lam σ y)
        (∑ y, dartCoef1 G d lam (a i.1) (x i.1) M.1 y * SCPositive.centSpin G lam σ y)
      have hnn : (0 : ℝ) ≤ ((lenSet c0 (R i.1)).card : ℝ)⁻¹ := inv_nonneg.2 (Nat.cast_nonneg _)
      nlinarith
    exact h1.trans (h2.trans h3)

/-- Case-2 `PosRows` for later blocks `1 ≤ h < K` (`FD`). -/
private def t42_rows2 (d : ℕ) (lam : V → ℝ) (c0 : ℝ) (K : ℕ) (W : V → ℝ) (S : Finset ℕ)
    {ι : Type} [Fintype ι] [DecidableEq ι] (a x : ι → V) :
    SCPositive.PosRows (Idx2 V S c0) V :=
  { org := fun r => r.2.1
    sorg := fun r => r.2.1
    len := fun r => if r.2.2.2.2 then r.2.2.2.1.1 - 1 else r.2.2.2.1.1
    wt := fun r =>
      (if SCCutsPre.Vc G d W r.2.1 ≤ (d : ℝ) ^ (-((2 : ℝ) ^ r.1.1) / (10 * c0)) then 1 else 0) *
        ((lenSet c0 (2 ^ r.1.1)).card : ℝ)⁻¹ * ((2 : ℝ) ^ r.1.1)⁻¹ *
        ∑ i ∈ univ.filter (fun i : ι => SCTransport.scIdx d c0 (SCCutsPre.Vc G d W (x i)) = r.1.1),
          ∑ j ∈ range (Bc c0 K * 2 ^ r.1.1 + 1),
            ∑ _u ∈ (rtPre G (a i) (x i) j).filter
              (fun u => prd (a i) u j = r.2.2.1 ∧ vtx (x i) u j = r.2.1), ((d : ℝ)⁻¹) ^ j
    coef := fun r y =>
      if G.Adj r.2.2.1 r.2.1 then
        if r.2.2.2.2 then dartCoef1 G d lam r.2.2.1 r.2.1 r.2.2.2.1.1 y
        else dartCoef0 G d r.2.2.1 r.2.1 r.2.2.2.1.1 y
      else 0
    sc := fun r => r.1.1 }

/-- Verification of (Q6) Case 2 hypotheses for `t42_rows2`. -/
private lemma t42_rows2_props {d : ℕ} (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1)
    {Kth c0 : ℝ} (hc0 : 0 < c0) (hc0h : c0 ≤ 1 / 2) {K R0 mult : ℕ} (hR0_2 : 2 ≤ R0)
    (Pth : List V) {lam : V → ℝ} (hlam : ∀ v, 0 ≤ lam v) (W : V → ℝ)
    {ι : Type} [Fintype ι] [DecidableEq ι] (a x : ι → V)
    (hroot_A : ∀ i, x i ∈ SCTransport.setA G Pth)
    (hmult : ∀ z, (univ.filter (fun i => x i = z)).card ≤ mult)
    (hret : ∀ i, x i ∉ SCTransport.Hset G d Kth (1 / (Rsc G d c0 W (x i) : ℝ))
      (SCTransport.setA G Pth))
    (S : Finset ℕ) (hS_R0 : ∀ k ∈ S, R0 ≤ 2 ^ k) :
    let rows2 := t42_rows2 G d lam c0 K W S a x
    SCPositive.RowsKernel G d 1 rows2 ∧
    (∀ r, rows2.sc r ∈ S) ∧
    (∀ k ∈ S, ∀ z : V, SCPositive.orgScWt rows2 k z ≤
      (2 * (mult : ℝ)) * SCTransport.q4Maj G d c0 (Bc c0 K) (SCCutsPre.cutCharge G d) W
        (SCTransport.retSet G d Kth c0 (SCCutsPre.cutCharge G d) W (SCTransport.setA G Pth) k)
        k z) ∧
    SCTransportB.LenC2 c0 1 ⌈10 / c0⌉₊ rows2 := by
  intro rows2
  refine ⟨?_, fun r => r.1.2, ?_, ?_⟩
  · intro r
    have hk_ge2 : 2 ≤ 2 ^ r.1.1 := le_trans hR0_2 (hS_R0 r.1.1 r.1.2)
    have hM2 : 2 ≤ r.2.2.2.1.1 := (lenSet_mem_props hc0 hc0h hk_ge2 r.2.2.2.1.2).2.2.2.1
    refine ⟨?_, Or.inl rfl, fun y => ?_⟩
    · dsimp only [rows2, t42_rows2]
      refine mul_nonneg (mul_nonneg (mul_nonneg (by split_ifs <;> norm_num) (by positivity))
        (by positivity)) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
          Finset.sum_nonneg fun _ _ => by positivity)
    · simp only [rows2, t42_rows2, one_mul]
      split_ifs with hadj_pz hb
      · exact abs_dartCoef1_le G hd hdeg hlam hadj_pz (by omega) y
      · exact abs_dartCoef0_le G d r.2.2.1 r.2.1 r.2.2.2.1.1 y
      · rw [abs_zero]; exact SCPos0.greenLen_nonneg G d _ _ _
      · rw [abs_zero]; exact SCPos0.greenLen_nonneg G d _ _ _
  · intro k hk z
    have hk_ge2 : 2 ≤ 2 ^ k := le_trans hR0_2 (hS_R0 k hk)
    have hMne := lenSet_nonempty hc0 hc0h hk_ge2
    have hMpos : (0 : ℝ) < (lenSet c0 (2 ^ k)).card := Nat.cast_pos.2 hMne.card_pos
    unfold SCPositive.orgScWt
    have hrew : ∑ r ∈ univ.filter (fun r : Idx2 V S c0 => rows2.org r = z ∧ rows2.sc r = k),
          rows2.wt r =
        ∑ p : V, ∑ M : {M : ℕ // M ∈ lenSet c0 (2 ^ k)}, ∑ b : Bool,
          rows2.wt ⟨⟨k, hk⟩, z, p, M, b⟩ := by
      rw [Finset.sum_filter, Fintype.sum_sigma]
      have h1 : ∀ k' : {k : ℕ // k ∈ S},
          (∑ q : V × V × {M : ℕ // M ∈ lenSet c0 (2 ^ k'.1)} × Bool,
            if q.1 = z ∧ k'.1 = k then rows2.wt ⟨k', q⟩ else 0) =
          if k' = ⟨k, hk⟩ then ∑ p : V, ∑ M : {M : ℕ // M ∈ lenSet c0 (2 ^ k'.1)}, ∑ b : Bool,
            rows2.wt ⟨k', z, p, M, b⟩ else 0 := by
        intro k'
        by_cases hk' : k' = ⟨k, hk⟩
        · subst hk'
          simp only [↓reduceIte, and_true, Fintype.sum_prod_type]
          rw [Finset.sum_eq_single z]
          · simp
          · intro z' _ hne; simp [hne]
          · intro h; exact absurd (Finset.mem_univ z) h
        · have hne : k'.1 ≠ k := fun hc => hk' (Subtype.ext hc)
          simp [hk', hne]
      change ∑ k' : {k : ℕ // k ∈ S},
          (∑ q : V × V × {M : ℕ // M ∈ lenSet c0 (2 ^ k'.1)} × Bool,
            if q.1 = z ∧ k'.1 = k then rows2.wt ⟨k', q⟩ else 0) = _
      simp_rw [h1]
      simp
    rw [hrew]
    have hsum_Mb : ∀ p : V,
        ∑ M : {M : ℕ // M ∈ lenSet c0 (2 ^ k)}, ∑ b : Bool, rows2.wt ⟨⟨k, hk⟩, z, p, M, b⟩ =
        2 * ((if SCCutsPre.Vc G d W z ≤ (d : ℝ) ^ (-((2 : ℝ) ^ k) / (10 * c0)) then 1 else 0) *
          ((2 : ℝ) ^ k)⁻¹ *
          ∑ i ∈ univ.filter (fun i : ι => SCTransport.scIdx d c0 (SCCutsPre.Vc G d W (x i)) = k),
            ∑ j ∈ range (Bc c0 K * 2 ^ k + 1),
              ∑ _u ∈ (rtPre G (a i) (x i) j).filter
                (fun u => prd (a i) u j = p ∧ vtx (x i) u j = z), ((d : ℝ)⁻¹) ^ j) := by
      intro p
      have hcancel : ((lenSet c0 (2 ^ k)).card : ℝ) * ((lenSet c0 (2 ^ k)).card : ℝ)⁻¹ = 1 :=
        mul_inv_cancel₀ hMpos.ne'
      set A := (if SCCutsPre.Vc G d W z ≤ (d : ℝ) ^ (-((2 : ℝ) ^ k) / (10 * c0)) then (1 : ℝ) else 0)
      set B := ((2 : ℝ) ^ k)⁻¹ *
        ∑ i ∈ univ.filter (fun i : ι => SCTransport.scIdx d c0 (SCCutsPre.Vc G d W (x i)) = k),
          ∑ j ∈ range (Bc c0 K * 2 ^ k + 1),
            ∑ _u ∈ (rtPre G (a i) (x i) j).filter
              (fun u => prd (a i) u j = p ∧ vtx (x i) u j = z), ((d : ℝ)⁻¹) ^ j
      have hconst : ∀ (M : {M : ℕ // M ∈ lenSet c0 (2 ^ k)}),
          ∑ b : Bool, rows2.wt ⟨⟨k, hk⟩, z, p, M, b⟩ =
            2 * (((lenSet c0 (2 ^ k)).card : ℝ)⁻¹ * (A * B)) := fun M => by
        rw [Fintype.sum_bool]
        dsimp only [rows2, t42_rows2, A, B]
        ring
      simp_rw [hconst]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
      calc ((lenSet c0 (2 ^ k)).card : ℝ) * (2 * (((lenSet c0 (2 ^ k)).card : ℝ)⁻¹ * (A * B)))
          = (((lenSet c0 (2 ^ k)).card : ℝ) * ((lenSet c0 (2 ^ k)).card : ℝ)⁻¹) * (2 * (A * B)) := by
            ring
        _ = 2 * (A * B) := by rw [hcancel, one_mul]
        _ = _ := by simp only [A, B]; ring
    simp_rw [hsum_Mb, ← Finset.mul_sum]
    have hsum_p : ∑ p : V,
          ∑ i ∈ univ.filter (fun i : ι => SCTransport.scIdx d c0 (SCCutsPre.Vc G d W (x i)) = k),
            ∑ j ∈ range (Bc c0 K * 2 ^ k + 1),
              ∑ _u ∈ (rtPre G (a i) (x i) j).filter
                (fun u => prd (a i) u j = p ∧ vtx (x i) u j = z), ((d : ℝ)⁻¹) ^ j ≤
        (mult : ℝ) *
          ∑ v ∈ SCTransport.retSet G d Kth c0 (SCCutsPre.cutCharge G d) W (SCTransport.setA G Pth) k,
            ∑ j ∈ range (Bc c0 K * 2 ^ k + 1), Walks.greenLen G d j v z := by
      rw [Finset.sum_comm]
      have hi_le : ∀ i ∈ univ.filter (fun i : ι =>
            SCTransport.scIdx d c0 (SCCutsPre.Vc G d W (x i)) = k),
          ∑ p : V, ∑ j ∈ range (Bc c0 K * 2 ^ k + 1),
            ∑ _u ∈ (rtPre G (a i) (x i) j).filter
              (fun u => prd (a i) u j = p ∧ vtx (x i) u j = z), ((d : ℝ)⁻¹) ^ j ≤
          ∑ j ∈ range (Bc c0 K * 2 ^ k + 1), Walks.greenLen G d j (x i) z := by
        intro i _
        rw [Finset.sum_comm]
        refine Finset.sum_le_sum fun j _ => ?_
        have hfib := Finset.sum_fiberwise (s := (rtPre G (a i) (x i) j).filter
          (fun u => vtx (x i) u j = z)) (g := fun u => prd (a i) u j) (f := fun _ => ((d : ℝ)⁻¹) ^ j)
        have hcongr : ∑ p : V, ∑ _u ∈ (rtPre G (a i) (x i) j).filter
              (fun u => prd (a i) u j = p ∧ vtx (x i) u j = z), ((d : ℝ)⁻¹) ^ j =
            ∑ _u ∈ (rtPre G (a i) (x i) j).filter (fun u => vtx (x i) u j = z), ((d : ℝ)⁻¹) ^ j := by
          rw [← hfib]
          refine Finset.sum_congr rfl fun p _ => Finset.sum_congr ?_ fun _ _ => rfl
          ext u; simp only [Finset.mem_filter]; tauto
        rw [hcongr, greenLen_eq_sum_pl G d j (x i) z]
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
        intro u hu
        rw [Finset.mem_filter] at hu ⊢
        obtain ⟨hur, hvtx⟩ := hu
        have hulen := (rtPre_props G hur).2.2.2.1
        have hlast : u.getLastD (x i) = z := by
          rw [getLastD_eq_getElem_of_length (x i) hulen, ← vtx_eq_getElem (by omega), hvtx]
        rw [rtPre, Finset.mem_filter] at hur
        rw [Walks.pl_eq_filter, Finset.mem_filter]
        exact ⟨⟨hur.1, hlast⟩, hur.2.1⟩
      have hmaps : ∀ i ∈ univ.filter (fun i : ι =>
            SCTransport.scIdx d c0 (SCCutsPre.Vc G d W (x i)) = k),
          x i ∈ SCTransport.retSet G d Kth c0 (SCCutsPre.cutCharge G d) W
            (SCTransport.setA G Pth) k := by
        intro i hi
        have hsc : SCTransport.scIdx d c0 (SCCutsPre.Vc G d W (x i)) = k :=
          (Finset.mem_filter.1 hi).2
        unfold SCTransport.retSet SCTransport.srcSet
        rw [Finset.mem_sdiff, Finset.mem_filter]
        refine ⟨⟨hroot_A i, hsc⟩, ?_⟩
        have hret_i := hret i
        have hReq : (1 / (Rsc G d c0 W (x i) : ℝ)) = (1 / 2 : ℝ) ^ k := by
          unfold Rsc; rw [hsc]; push_cast; rw [← one_div_pow]
        rwa [hReq] at hret_i
      calc _ ≤ ∑ i ∈ univ.filter (fun i : ι =>
              SCTransport.scIdx d c0 (SCCutsPre.Vc G d W (x i)) = k),
            ∑ j ∈ range (Bc c0 K * 2 ^ k + 1), Walks.greenLen G d j (x i) z :=
            Finset.sum_le_sum hi_le
        _ = ∑ v ∈ SCTransport.retSet G d Kth c0 (SCCutsPre.cutCharge G d) W
              (SCTransport.setA G Pth) k,
            ∑ i ∈ (univ.filter (fun i : ι =>
              SCTransport.scIdx d c0 (SCCutsPre.Vc G d W (x i)) = k)).filter (fun i => x i = v),
              ∑ j ∈ range (Bc c0 K * 2 ^ k + 1), Walks.greenLen G d j (x i) z :=
            (Finset.sum_fiberwise_of_maps_to hmaps _).symm
        _ ≤ (mult : ℝ) * ∑ v ∈ SCTransport.retSet G d Kth c0 (SCCutsPre.cutCharge G d) W
              (SCTransport.setA G Pth) k,
            ∑ j ∈ range (Bc c0 K * 2 ^ k + 1), Walks.greenLen G d j v z := by
            rw [Finset.mul_sum]
            refine Finset.sum_le_sum fun v _ => ?_
            have hcongr : ∑ i ∈ (univ.filter (fun i : ι =>
                  SCTransport.scIdx d c0 (SCCutsPre.Vc G d W (x i)) = k)).filter (fun i => x i = v),
                  ∑ j ∈ range (Bc c0 K * 2 ^ k + 1), Walks.greenLen G d j (x i) z =
                (((univ.filter (fun i : ι =>
                  SCTransport.scIdx d c0 (SCCutsPre.Vc G d W (x i)) = k)).filter
                  (fun i => x i = v)).card : ℝ) *
                  ∑ j ∈ range (Bc c0 K * 2 ^ k + 1), Walks.greenLen G d j v z := by
              rw [Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.1 hi).2]]
              simp
            rw [hcongr]
            have hsub : (univ.filter (fun i : ι =>
                SCTransport.scIdx d c0 (SCCutsPre.Vc G d W (x i)) = k)).filter (fun i => x i = v) ⊆
                univ.filter (fun i : ι => x i = v) := fun i hi => by
              rw [Finset.mem_filter] at hi ⊢; exact ⟨Finset.mem_univ _, hi.2⟩
            have hcard : (((univ.filter (fun i : ι =>
                SCTransport.scIdx d c0 (SCCutsPre.Vc G d W (x i)) = k)).filter
                (fun i => x i = v)).card : ℝ) ≤ (mult : ℝ) := by
              exact_mod_cast (Finset.card_le_card hsub).trans (hmult v)
            exact mul_le_mul_of_nonneg_right hcard
              (Finset.sum_nonneg fun j _ => SCPos0.greenLen_nonneg G d j v z)
    unfold SCTransport.q4Maj
    by_cases hVz : SCCutsPre.Vc G d W z ≤ (d : ℝ) ^ (-((2 : ℝ) ^ k) / (10 * c0))
    · have hVz' : SCTransport.Vfun G d (SCCutsPre.cutCharge G d) W z ≤
          (d : ℝ) ^ (-((2 : ℝ) ^ k) / (10 * c0)) := hVz
      simp only [if_pos hVz, if_pos hVz', one_mul, mul_one]
      calc 2 * (((2 : ℝ) ^ k)⁻¹ * ∑ p : V, _)
          ≤ 2 * (((2 : ℝ) ^ k)⁻¹ * ((mult : ℝ) *
              ∑ v ∈ SCTransport.retSet G d Kth c0 (SCCutsPre.cutCharge G d) W
                (SCTransport.setA G Pth) k,
                ∑ j ∈ range (Bc c0 K * 2 ^ k + 1), Walks.greenLen G d j v z)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum_p (by positivity)) zero_le_two
        _ = _ := by ring
    · have hVz' : ¬ SCTransport.Vfun G d (SCCutsPre.cutCharge G d) W z ≤
          (d : ℝ) ^ (-((2 : ℝ) ^ k) / (10 * c0)) := hVz
      simp [hVz, hVz']
  · intro r
    have hk_ge2 : 2 ≤ 2 ^ r.1.1 := le_trans hR0_2 (hS_R0 r.1.1 r.1.2)
    have hMp := lenSet_mem_props hc0 hc0h hk_ge2 r.2.2.2.1.2
    have hM_le : (r.2.2.2.1.1 : ℝ) - 1 ≤ (rows2.len r : ℝ) := by
      simp only [rows2, t42_rows2]
      split_ifs
      · rw [Nat.cast_sub (by omega : 1 ≤ r.2.2.2.1.1), Nat.cast_one]
      · linarith
    have hlen_le : (rows2.len r : ℝ) ≤ (r.2.2.2.1.1 : ℝ) := by
      simp only [rows2, t42_rows2]
      split_ifs
      · exact_mod_cast Nat.sub_le r.2.2.2.1.1 1
      · exact le_rfl
    constructor
    · have h25 : 2 * (2 : ℝ) ^ r.1.1 / c0 ≤ 5 * ((2 ^ r.1.1 : ℕ) : ℝ) / c0 := by
        rw [Nat.cast_pow, Nat.cast_ofNat, mul_div_assoc, mul_div_assoc]
        nlinarith [div_nonneg (show (0 : ℝ) ≤ (2 : ℝ) ^ r.1.1 by positivity) hc0.le]
      have hsc_eq : rows2.sc r = r.1.1 := rfl
      rw [hsc_eq, Nat.cast_one]
      linarith [hMp.2.1, hM_le, h25]
    · have hMhi : (r.2.2.2.1.1 : ℝ) ≤ (10 / c0) * (2 : ℝ) ^ r.1.1 := by
        calc (r.2.2.2.1.1 : ℝ) ≤ 10 * ((2 ^ r.1.1 : ℕ) : ℝ) / c0 := hMp.2.2.1
          _ = (10 / c0) * (2 : ℝ) ^ r.1.1 := by rw [Nat.cast_pow, Nat.cast_ofNat]; ring
      have h1 : (rows2.len r : ℝ) ≤ ((⌈10 / c0⌉₊ * 2 ^ r.1.1 : ℕ) : ℝ) := by
        push_cast
        have := mul_le_mul_of_nonneg_right (Nat.le_ceil (10 / c0))
          (show (0 : ℝ) ≤ (2 : ℝ) ^ r.1.1 by positivity)
        linarith
      exact_mod_cast h1

/-- Part 3a helper: single-row bound for later blocks `1 ≤ h < K` (`FD`). -/
private lemma t42_FD_row_bound {d : ℕ} (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1)
    {δ₀ C9 Cs ρ κ C8 c0 : ℝ} (hδ₀ : 0 < δ₀) (hC9 : 0 ≤ C9) (hCs0 : 0 ≤ Cs)
    (hCs : ∀ h : ℕ, 1 ≤ h → |(SCAng.fwd d)^[h] 0 - (SCAng.fwd d)^[h - 1] 0| ≤ Cs / Real.sqrt h)
    (hJ9_2 : ∀ (a : ℝ) (g : Fin d → ℝ), |a| ≤ δ₀ → (∀ w, |g w| ≤ δ₀) →
      |(d : ℝ)⁻¹ * ∑ v, T0D d a g v ^ (2 : ℝ) * Hm d 2 (aNextD d a g v) (g v) -
        Hm d 2 a (Fd d g)| ≤ C9 * (a ^ 2 + ∑ w, g w ^ 2))
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hκ : 0 < κ) (hC8 : 0 ≤ C8)
    (hc0 : 0 < c0) (hc0h : c0 ≤ 1 / 2)
    {K R : ℕ} (hR2 : 2 ≤ R)
    (hR_small : (Cs / (1 - (d : ℝ)⁻¹)) / Real.sqrt R ≤ min δ₀ (1 / 2))
    (hR_H : 2 * (|alphaJ d| + |betaJ d|) * ((Cs / (1 - (d : ℝ)⁻¹)) / Real.sqrt R) ≤ 1 / 2)
    {lam : V → ℝ} (hlam : ∀ v, 0 ≤ lam v) {O : Finset V} {W : V → ℝ}
    {a₀ x : V} (hadj : G.Adj a₀ x)
    (hJ8_at : ∀ θ ∈ parSet c0 K R,
      ∀ t₀ t₁ : ℕ, t₀ ≤ t₁ → t₁ ≤ totLen θ → t₁ - t₀ ≤ Bc c0 K * R →
      ∀ u ∈ rtPre G a₀ x t₁,
      (∀ k < nBat R θ, (batAt R θ k).start < t₁ → chkAt G d c0 W O R θ a₀ x u k) →
      ∀ σ : V → Bool, 0 < SCProb.hcMu G lam σ →
        |∏ s ∈ Ico t₀ t₁, (-stepF G d lam R θ a₀ x u s σ) -
            ∏ s ∈ Ico t₀ t₁, T0Ref d G R θ a₀ x u s σ| ≤
          C8 * (ρ ^ t₀ + (R : ℝ) * Real.exp (-(κ * (R : ℝ)))) *
            ∏ s ∈ Ico t₀ t₁, T0Ref d G R θ a₀ x u s σ)
    {σ : V → Bool} (hσ : 0 < SCProb.hcMu G lam σ) :
    (∑ h ∈ (univ : Finset (Fin K)).filter (fun h => 1 ≤ h.1),
      avgPar c0 K R (fun θ => termOneExtBlk G d lam c0 W O R θ a₀ x h σ)) ^ 2 ≤
      (2 * (K : ℝ) ^ 2 *
        ((2 + 2 * (1 + C8 * (1 + 1 / κ)) ^ 2) *
          (1 + (4 * Real.exp (2 * C9 * ((d : ℝ) + 1) * (Cs / (1 - (d : ℝ)⁻¹)) ^ 2)) ^ nbMax c0)) ^ K) *
      ∑ M ∈ lenSet c0 R, ((lenSet c0 R).card : ℝ)⁻¹ * (R : ℝ)⁻¹ *
        ∑ j ∈ range (Bc c0 K * R + 1),
          ∑ u ∈ (rtPre G a₀ x j).filter
            (fun u => SCCutsPre.Vc G d W (vtx x u j) ≤ (d : ℝ) ^ (-(R : ℝ) / (10 * c0))),
            ((d : ℝ)⁻¹) ^ j *
              ((∑ y, dartCoef0 G d (prd a₀ u j) (vtx x u j) M y *
                  SCPositive.centSpin G lam σ y) ^ 2 +
               (∑ y, dartCoef1 G d lam (prd a₀ u j) (vtx x u j) M y *
                  SCPositive.centSpin G lam σ y) ^ 2) := by
  set C7 := Cs / (1 - (d : ℝ)⁻¹)
  set CW := 1 + C8 * (1 + 1 / κ)
  set Cbat := 4 * Real.exp (2 * C9 * ((d : ℝ) + 1) * C7 ^ 2)
  set Cblk := (2 + 2 * CW ^ 2) * (1 + Cbat ^ nbMax c0)
  set CJm2 := Cblk ^ K
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hCJm2_nn : 0 ≤ CJm2 := by positivity
  have hcs_h := Finset.sum_mul_sq_le_sq_mul_sq
    ((univ : Finset (Fin K)).filter (fun h => 1 ≤ h.1))
    (fun _ => (1 : ℝ))
    (fun h => avgPar c0 K R (fun θ => termOneExtBlk G d lam c0 W O R θ a₀ x h σ))
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs_h
  have hcard_K : (((univ : Finset (Fin K)).filter (fun h => 1 ≤ h.1)).card : ℝ) ≤ (K : ℝ) := by
    have := Finset.card_le_card (Finset.filter_subset (fun h : Fin K => 1 ≤ h.1) univ)
    simpa using (Nat.cast_le (α := ℝ).2 this)
  set Bi : ℝ := ∑ M ∈ lenSet c0 R, ((lenSet c0 R).card : ℝ)⁻¹ * (R : ℝ)⁻¹ *
    ∑ j ∈ range (Bc c0 K * R + 1),
      ∑ u ∈ (rtPre G a₀ x j).filter
        (fun u => SCCutsPre.Vc G d W (vtx x u j) ≤ (d : ℝ) ^ (-(R : ℝ) / (10 * c0))),
        ((d : ℝ)⁻¹) ^ j *
          ((∑ y, dartCoef0 G d (prd a₀ u j) (vtx x u j) M y *
              SCPositive.centSpin G lam σ y) ^ 2 +
           (∑ y, dartCoef1 G d lam (prd a₀ u j) (vtx x u j) M y *
              SCPositive.centSpin G lam σ y) ^ 2)
  have hBi0 : 0 ≤ Bi := Finset.sum_nonneg fun _ _ => mul_nonneg (by positivity)
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      mul_nonneg (by positivity) (add_nonneg (sq_nonneg _) (sq_nonneg _)))
  have hblk_h : ∀ h ∈ (univ : Finset (Fin K)).filter (fun h => 1 ≤ h.1),
      avgPar c0 K R (fun θ => termOneExtBlk G d lam c0 W O R θ a₀ x h σ) ^ 2 ≤
        2 * CJm2 * Bi := by
    intro h hh
    have hh1 : 1 ≤ h.1 := (Finset.mem_filter.1 hh).2
    have hjen := avgPar_sq_le (K := K) hc0 hc0h hR2
      (fun θ => termOneExtBlk G d lam c0 W O R θ a₀ x h σ)
    have htheta : ∀ θ ∈ parSet c0 K R,
        termOneExtBlk G d lam c0 W O R θ a₀ x h σ ^ 2 ≤
          CJm2 * ∑ u ∈ (rtPre G a₀ x (blkStart θ h.1)).filter
            (fun u => SCCutsPre.Vc G d W (vtx x u (blkStart θ h.1)) ≤
              (d : ℝ) ^ (-(R : ℝ) / (10 * c0))),
            ((d : ℝ)⁻¹) ^ (blkStart θ h.1) *
              dartKer G d lam (prd a₀ u (blkStart θ h.1))
                (vtx x u (blkStart θ h.1)) (θ.1 h) σ ^ 2 := by
      intro θ hθ
      unfold termOneExtBlk
      set t_h := blkStart θ h.1
      set k_h := kStart R θ h.1
      have hcs_u := Finset.sum_mul_sq_le_sq_mul_sq (rtPre G a₀ x t_h)
        (fun u => Real.sqrt (((d : ℝ)⁻¹) ^ t_h) *
          (if liveAt G d c0 W O R θ a₀ x u k_h then Jm G d lam R θ a₀ x u h.1 σ else 0))
        (fun u => Real.sqrt (((d : ℝ)⁻¹) ^ t_h) *
          (if liveAt G d c0 W O R θ a₀ x u k_h then
            dartKer G d lam (prd a₀ u t_h) (vtx x u t_h) (θ.1 h) σ else 0))
      have hprod_eq : ∀ u,
          (Real.sqrt (((d : ℝ)⁻¹) ^ t_h) *
            (if liveAt G d c0 W O R θ a₀ x u k_h then Jm G d lam R θ a₀ x u h.1 σ else 0)) *
          (Real.sqrt (((d : ℝ)⁻¹) ^ t_h) *
            (if liveAt G d c0 W O R θ a₀ x u k_h then
              dartKer G d lam (prd a₀ u t_h) (vtx x u t_h) (θ.1 h) σ else 0)) =
          ((d : ℝ)⁻¹) ^ t_h *
            (if liveAt G d c0 W O R θ a₀ x u k_h then
              Jm G d lam R θ a₀ x u h.1 σ *
                dartKer G d lam (prd a₀ u t_h) (vtx x u t_h) (θ.1 h) σ else 0) := by
        intro u
        have hsq := Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ ((d : ℝ)⁻¹) ^ t_h)
        split_ifs
        · calc _ = (Real.sqrt (((d : ℝ)⁻¹) ^ t_h) * Real.sqrt (((d : ℝ)⁻¹) ^ t_h)) *
                (Jm G d lam R θ a₀ x u h.1 σ *
                  dartKer G d lam (prd a₀ u t_h) (vtx x u t_h) (θ.1 h) σ) := by ring
            _ = _ := by rw [hsq]
        · simp
      simp_rw [hprod_eq] at hcs_u
      have hsq1 : ∑ u ∈ rtPre G a₀ x t_h,
            (Real.sqrt (((d : ℝ)⁻¹) ^ t_h) *
              (if liveAt G d c0 W O R θ a₀ x u k_h then
                Jm G d lam R θ a₀ x u h.1 σ else 0)) ^ 2 ≤ CJm2 := by
        have hle1 : ∑ u ∈ rtPre G a₀ x t_h,
              (Real.sqrt (((d : ℝ)⁻¹) ^ t_h) *
                (if liveAt G d c0 W O R θ a₀ x u k_h then
                  Jm G d lam R θ a₀ x u h.1 σ else 0)) ^ 2 ≤
            ∑ u ∈ rtPre G a₀ x t_h, ((d : ℝ)⁻¹) ^ t_h *
              (if okBef G d c0 W O R θ a₀ x u k_h then
                Jm G d lam R θ a₀ x u h.1 σ ^ 2 else 0) := by
          refine Finset.sum_le_sum fun u _ => ?_
          rw [mul_pow, Real.sq_sqrt (by positivity)]
          by_cases hlive : liveAt G d c0 W O R θ a₀ x u k_h
          · have hok : okBef G d c0 W O R θ a₀ x u k_h := fun k' hk' => hlive k' (le_of_lt hk')
            rw [if_pos hlive, if_pos hok]
          · rw [if_neg hlive, sq, mul_zero, mul_zero]
            exact mul_nonneg (by positivity) (by split_ifs <;> [exact sq_nonneg _; exact le_rfl])
        have hJm := Jm_sq_route_bound G hd hdeg hδ₀ hC9 hCs0 hCs hJ9_2 hρ0 hρ1 hκ hC8
          hc0 hc0h hR2 hR_small hR_H hadj hθ (hJ8_at θ hθ) hσ h.1 (le_of_lt h.2)
        have hCblk1 : 1 ≤ Cblk := by
          have h1 : 1 ≤ 2 + 2 * CW ^ 2 := by nlinarith [sq_nonneg CW]
          have h2 : 1 ≤ 1 + Cbat ^ nbMax c0 := by
            have : 0 ≤ Cbat ^ nbMax c0 := by positivity
            linarith
          nlinarith
        exact hle1.trans (hJm.trans (pow_le_pow_right₀ hCblk1 (le_of_lt h.2)))
      have hsq2 : ∑ u ∈ rtPre G a₀ x t_h,
            (Real.sqrt (((d : ℝ)⁻¹) ^ t_h) *
              (if liveAt G d c0 W O R θ a₀ x u k_h then
                dartKer G d lam (prd a₀ u t_h) (vtx x u t_h) (θ.1 h) σ else 0)) ^ 2 ≤
          ∑ u ∈ (rtPre G a₀ x t_h).filter
            (fun u => SCCutsPre.Vc G d W (vtx x u t_h) ≤ (d : ℝ) ^ (-(R : ℝ) / (10 * c0))),
            ((d : ℝ)⁻¹) ^ t_h * dartKer G d lam (prd a₀ u t_h) (vtx x u t_h) (θ.1 h) σ ^ 2 := by
        rw [Finset.sum_filter]
        refine Finset.sum_le_sum fun u _ => ?_
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        by_cases hlive : liveAt G d c0 W O R θ a₀ x u k_h
        · have hchk_h := hlive k_h le_rfl
          have hst_h := (batAt_kStart hc0 hc0h hR2 hθ h).2.2
          have hV_j1 : SCCutsPre.Vc G d W (vtx x u t_h) ≤
              (d : ℝ) ^ (-(3 * Hc c0 * (R : ℝ) / 2)) := by
            have := hchk_h.2.1.1; rwa [hst_h] at this
          have hV_q4 : SCCutsPre.Vc G d W (vtx x u t_h) ≤
              (d : ℝ) ^ (-(R : ℝ) / (10 * c0)) := by
            refine hV_j1.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) ?_)
            unfold Hc
            have hpos : (0 : ℝ) ≤ (R : ℝ) / (10 * c0) := by positivity
            have he1 : -(3 * (1 / (10 * c0)) * (R : ℝ) / 2) =
                -(3 / 2) * ((R : ℝ) / (10 * c0)) := by ring
            have he2 : -(R : ℝ) / (10 * c0) = -1 * ((R : ℝ) / (10 * c0)) := by ring
            rw [he1, he2]; linarith
          rw [if_pos hlive, if_pos hV_q4]
        · rw [if_neg hlive, sq, mul_zero, mul_zero]
          split_ifs <;> [exact mul_nonneg (by positivity) (sq_nonneg _); exact le_rfl]
      exact hcs_u.trans (mul_le_mul hsq1 hsq2
        (Finset.sum_nonneg fun _ _ => sq_nonneg _) hCJm2_nn)
    have havg_bd : avgPar c0 K R (fun θ =>
          termOneExtBlk G d lam c0 W O R θ a₀ x h σ ^ 2) ≤
        CJm2 * avgPar c0 K R (fun θ =>
          ∑ u ∈ (rtPre G a₀ x (blkStart θ h.1)).filter
            (fun u => SCCutsPre.Vc G d W (vtx x u (blkStart θ h.1)) ≤
              (d : ℝ) ^ (-(R : ℝ) / (10 * c0))),
            ((d : ℝ)⁻¹) ^ (blkStart θ h.1) *
              dartKer G d lam (prd a₀ u (blkStart θ h.1))
                (vtx x u (blkStart θ h.1)) (θ.1 h) σ ^ 2) := by
      unfold avgPar
      rw [← mul_assoc, mul_comm CJm2, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (Nat.cast_nonneg _))
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum htheta
    have hpt_prob := avgPar_blkStart_and_len_le hc0 hc0h hR2 hh1
      (F := fun j M => ∑ u ∈ (rtPre G a₀ x j).filter
        (fun u => SCCutsPre.Vc G d W (vtx x u j) ≤ (d : ℝ) ^ (-(R : ℝ) / (10 * c0))),
        ((d : ℝ)⁻¹) ^ j * dartKer G d lam (prd a₀ u j) (vtx x u j) M σ ^ 2)
      (fun j M => Finset.sum_nonneg fun _ _ => mul_nonneg (by positivity) (sq_nonneg _))
    have hker_split : ∀ M ∈ lenSet c0 R, ∀ j ∈ range (Bc c0 K * R + 1),
        ∑ u ∈ (rtPre G a₀ x j).filter
          (fun u => SCCutsPre.Vc G d W (vtx x u j) ≤ (d : ℝ) ^ (-(R : ℝ) / (10 * c0))),
          ((d : ℝ)⁻¹) ^ j * dartKer G d lam (prd a₀ u j) (vtx x u j) M σ ^ 2 ≤
        2 * ∑ u ∈ (rtPre G a₀ x j).filter
          (fun u => SCCutsPre.Vc G d W (vtx x u j) ≤ (d : ℝ) ^ (-(R : ℝ) / (10 * c0))),
          ((d : ℝ)⁻¹) ^ j *
            ((∑ y, dartCoef0 G d (prd a₀ u j) (vtx x u j) M y *
                SCPositive.centSpin G lam σ y) ^ 2 +
             (∑ y, dartCoef1 G d lam (prd a₀ u j) (vtx x u j) M y *
                SCPositive.centSpin G lam σ y) ^ 2) := by
      intro M _ j _
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun u _ => ?_
      rw [dartKer_eq_add G hlam (prd a₀ u j) (vtx x u j) M σ]
      have hsq := sq2_le'
        (∑ y, dartCoef0 G d (prd a₀ u j) (vtx x u j) M y * SCPositive.centSpin G lam σ y)
        (∑ y, dartCoef1 G d lam (prd a₀ u j) (vtx x u j) M y * SCPositive.centSpin G lam σ y)
      have hnn : (0 : ℝ) ≤ ((d : ℝ)⁻¹) ^ j := by positivity
      nlinarith
    have hsum_split : ((lenSet c0 R).card : ℝ)⁻¹ * (R : ℝ)⁻¹ *
          ∑ M ∈ lenSet c0 R, ∑ j ∈ range (Bc c0 K * R + 1),
            ∑ u ∈ (rtPre G a₀ x j).filter
              (fun u => SCCutsPre.Vc G d W (vtx x u j) ≤ (d : ℝ) ^ (-(R : ℝ) / (10 * c0))),
              ((d : ℝ)⁻¹) ^ j * dartKer G d lam (prd a₀ u j) (vtx x u j) M σ ^ 2 ≤
        2 * Bi := by
      simp only [Bi]
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun M hM => ?_
      have h1 := Finset.sum_le_sum (hker_split M hM)
      rw [← Finset.mul_sum] at h1
      have h2 := mul_le_mul_of_nonneg_left h1
        (show (0 : ℝ) ≤ ((lenSet c0 R).card : ℝ)⁻¹ * (R : ℝ)⁻¹ by positivity)
      linarith
    calc avgPar c0 K R (fun θ => termOneExtBlk G d lam c0 W O R θ a₀ x h σ) ^ 2
        ≤ CJm2 * (((lenSet c0 R).card : ℝ)⁻¹ * (R : ℝ)⁻¹ *
            ∑ M ∈ lenSet c0 R, ∑ j ∈ range (Bc c0 K * R + 1),
              ∑ u ∈ (rtPre G a₀ x j).filter
                (fun u => SCCutsPre.Vc G d W (vtx x u j) ≤ (d : ℝ) ^ (-(R : ℝ) / (10 * c0))),
                ((d : ℝ)⁻¹) ^ j * dartKer G d lam (prd a₀ u j) (vtx x u j) M σ ^ 2) :=
          hjen.trans (havg_bd.trans (mul_le_mul_of_nonneg_left hpt_prob hCJm2_nn))
      _ ≤ CJm2 * (2 * Bi) := mul_le_mul_of_nonneg_left hsum_split hCJm2_nn
      _ = 2 * CJm2 * Bi := by ring
  have hsum_h : ∑ h ∈ (univ : Finset (Fin K)).filter (fun h => 1 ≤ h.1),
        avgPar c0 K R (fun θ => termOneExtBlk G d lam c0 W O R θ a₀ x h σ) ^ 2 ≤
      (K : ℝ) * (2 * CJm2 * Bi) := by
    calc _ ≤ ∑ _h ∈ (univ : Finset (Fin K)).filter (fun h => 1 ≤ h.1), (2 * CJm2 * Bi) :=
          Finset.sum_le_sum hblk_h
      _ = (((univ : Finset (Fin K)).filter (fun h => 1 ≤ h.1)).card : ℝ) * (2 * CJm2 * Bi) := by
          simp
      _ ≤ (K : ℝ) * (2 * CJm2 * Bi) := mul_le_mul_of_nonneg_right hcard_K (by positivity)
  calc (∑ h ∈ (univ : Finset (Fin K)).filter (fun h => 1 ≤ h.1),
          avgPar c0 K R (fun θ => termOneExtBlk G d lam c0 W O R θ a₀ x h σ)) ^ 2
      ≤ (((univ : Finset (Fin K)).filter (fun h => 1 ≤ h.1)).card : ℝ) *
          ∑ h ∈ (univ : Finset (Fin K)).filter (fun h => 1 ≤ h.1),
            avgPar c0 K R (fun θ => termOneExtBlk G d lam c0 W O R θ a₀ x h σ) ^ 2 := hcs_h
    _ ≤ (K : ℝ) * ((K : ℝ) * (2 * CJm2 * Bi)) :=
        mul_le_mul hcard_K hsum_h (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)
    _ = 2 * (K : ℝ) ^ 2 * CJm2 * Bi := by ring

/-- Part 3b helper: reindex the summed later-block majorant into `t42_rows2`. -/
private lemma t42_FD_reidx {d : ℕ} (lam : V → ℝ) (c0 : ℝ) (K R0 : ℕ) (W : V → ℝ)
    {ι : Type} [Fintype ι] [DecidableEq ι] (a x : ι → V)
    (hdart : ∀ i, G.Adj (a i) (x i)) (σ : V → Bool) :
    let S : Finset ℕ := (univ.image (fun i : ι =>
      SCTransport.scIdx d c0 (SCCutsPre.Vc G d W (x i)))).filter (fun k => R0 ≤ 2 ^ k)
    let rows2 := t42_rows2 G d lam c0 K W S a x
    ∑ i : ι, (if R0 ≤ Rsc G d c0 W (x i) then
        ∑ M ∈ lenSet c0 (Rsc G d c0 W (x i)),
          ((lenSet c0 (Rsc G d c0 W (x i))).card : ℝ)⁻¹ * ((Rsc G d c0 W (x i) : ℝ))⁻¹ *
          ∑ j ∈ range (Bc c0 K * Rsc G d c0 W (x i) + 1),
            ∑ u ∈ (rtPre G (a i) (x i) j).filter
              (fun u => SCCutsPre.Vc G d W (vtx (x i) u j) ≤
                (d : ℝ) ^ (-(Rsc G d c0 W (x i) : ℝ) / (10 * c0))),
              ((d : ℝ)⁻¹) ^ j *
                ((∑ y, dartCoef0 G d (prd (a i) u j) (vtx (x i) u j) M y *
                    SCPositive.centSpin G lam σ y) ^ 2 +
                 (∑ y, dartCoef1 G d lam (prd (a i) u j) (vtx (x i) u j) M y *
                    SCPositive.centSpin G lam σ y) ^ 2)
      else 0) =
      ∑ r : Idx2 V S c0, rows2.wt r *
        (∑ y, rows2.coef r y * SCPositive.centSpin G lam σ y) ^ 2 := by
  intro S rows2
  set R : ι → ℕ := fun i => Rsc G d c0 W (x i) with hRdef
  rw [← Finset.sum_filter]
  have hmaps : ∀ i ∈ univ.filter (fun i : ι => R0 ≤ R i),
      SCTransport.scIdx d c0 (SCCutsPre.Vc G d W (x i)) ∈ S := by
    intro i hi
    rw [Finset.mem_filter] at hi
    exact Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩,
      by simpa [hRdef, Rsc] using hi.2⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps, Fintype.sum_sigma, ← Finset.sum_coe_sort S]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hflt_eq : (univ.filter (fun i : ι => R0 ≤ R i)).filter
        (fun i => SCTransport.scIdx d c0 (SCCutsPre.Vc G d W (x i)) = k.1) =
      univ.filter (fun i : ι => SCTransport.scIdx d c0 (SCCutsPre.Vc G d W (x i)) = k.1) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hkR0 : R0 ≤ 2 ^ k.1 := (Finset.mem_filter.1 k.2).2
    exact ⟨fun h => h.2, fun h => ⟨by simp [hRdef, Rsc, h, hkR0], h⟩⟩
  rw [hflt_eq]
  have hRi_eq : ∀ i ∈ univ.filter (fun i : ι =>
        SCTransport.scIdx d c0 (SCCutsPre.Vc G d W (x i)) = k.1), R i = 2 ^ k.1 := fun i hi => by
    simp [hRdef, Rsc, (Finset.mem_filter.1 hi).2]
  have hlhs : ∑ i ∈ univ.filter (fun i : ι =>
          SCTransport.scIdx d c0 (SCCutsPre.Vc G d W (x i)) = k.1),
        ∑ M ∈ lenSet c0 (R i), ((lenSet c0 (R i)).card : ℝ)⁻¹ * ((R i : ℝ))⁻¹ *
          ∑ j ∈ range (Bc c0 K * R i + 1),
            ∑ u ∈ (rtPre G (a i) (x i) j).filter
              (fun u => SCCutsPre.Vc G d W (vtx (x i) u j) ≤
                (d : ℝ) ^ (-(R i : ℝ) / (10 * c0))),
              ((d : ℝ)⁻¹) ^ j *
                ((∑ y, dartCoef0 G d (prd (a i) u j) (vtx (x i) u j) M y *
                    SCPositive.centSpin G lam σ y) ^ 2 +
                 (∑ y, dartCoef1 G d lam (prd (a i) u j) (vtx (x i) u j) M y *
                    SCPositive.centSpin G lam σ y) ^ 2) =
      ∑ M : {M : ℕ // M ∈ lenSet c0 (2 ^ k.1)},
        ((lenSet c0 (2 ^ k.1)).card : ℝ)⁻¹ * ((2 : ℝ) ^ k.1)⁻¹ *
          ∑ i ∈ univ.filter (fun i : ι =>
            SCTransport.scIdx d c0 (SCCutsPre.Vc G d W (x i)) = k.1),
            ∑ j ∈ range (Bc c0 K * 2 ^ k.1 + 1),
              ∑ z : V, ∑ p : V,
                (if SCCutsPre.Vc G d W z ≤ (d : ℝ) ^ (-((2 : ℝ) ^ k.1) / (10 * c0))
                  then (1 : ℝ) else 0) *
                (∑ _u ∈ (rtPre G (a i) (x i) j).filter
                  (fun u => prd (a i) u j = p ∧ vtx (x i) u j = z), ((d : ℝ)⁻¹) ^ j) *
                (∑ b : Bool, (∑ y, rows2.coef ⟨k, z, p, M, b⟩ y *
                    SCPositive.centSpin G lam σ y) ^ 2) := by
    have hstep1 : ∑ i ∈ univ.filter (fun i : ι =>
            SCTransport.scIdx d c0 (SCCutsPre.Vc G d W (x i)) = k.1),
          ∑ M ∈ lenSet c0 (R i), ((lenSet c0 (R i)).card : ℝ)⁻¹ * ((R i : ℝ))⁻¹ *
            ∑ j ∈ range (Bc c0 K * R i + 1),
              ∑ u ∈ (rtPre G (a i) (x i) j).filter
                (fun u => SCCutsPre.Vc G d W (vtx (x i) u j) ≤
                  (d : ℝ) ^ (-(R i : ℝ) / (10 * c0))),
                ((d : ℝ)⁻¹) ^ j *
                  ((∑ y, dartCoef0 G d (prd (a i) u j) (vtx (x i) u j) M y *
                      SCPositive.centSpin G lam σ y) ^ 2 +
                   (∑ y, dartCoef1 G d lam (prd (a i) u j) (vtx (x i) u j) M y *
                      SCPositive.centSpin G lam σ y) ^ 2) =
        ∑ i ∈ univ.filter (fun i : ι =>
            SCTransport.scIdx d c0 (SCCutsPre.Vc G d W (x i)) = k.1),
          ∑ M : {M : ℕ // M ∈ lenSet c0 (2 ^ k.1)},
            ((lenSet c0 (2 ^ k.1)).card : ℝ)⁻¹ * ((2 : ℝ) ^ k.1)⁻¹ *
              ∑ j ∈ range (Bc c0 K * 2 ^ k.1 + 1),
                ∑ u ∈ (rtPre G (a i) (x i) j).filter
                  (fun u => SCCutsPre.Vc G d W (vtx (x i) u j) ≤
                    (d : ℝ) ^ (-((2 : ℝ) ^ k.1) / (10 * c0))),
                  ((d : ℝ)⁻¹) ^ j *
                    ((∑ y, dartCoef0 G d (prd (a i) u j) (vtx (x i) u j) M.1 y *
                        SCPositive.centSpin G lam σ y) ^ 2 +
                     (∑ y, dartCoef1 G d lam (prd (a i) u j) (vtx (x i) u j) M.1 y *
                        SCPositive.centSpin G lam σ y) ^ 2) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [hRi_eq i hi, ← Finset.sum_coe_sort (lenSet c0 (2 ^ k.1))]
      simp [Nat.cast_pow]
    rw [hstep1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun M _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_fiberwise (s := (rtPre G (a i) (x i) j).filter
        (fun u => SCCutsPre.Vc G d W (vtx (x i) u j) ≤
          (d : ℝ) ^ (-((2 : ℝ) ^ k.1) / (10 * c0))))
      (g := fun u => vtx (x i) u j)]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [← Finset.sum_fiberwise (g := fun u => prd (a i) u j)]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases hVz : SCCutsPre.Vc G d W z ≤ (d : ℝ) ^ (-((2 : ℝ) ^ k.1) / (10 * c0))
    · rw [if_pos hVz, one_mul]
      have hflt2 : (((rtPre G (a i) (x i) j).filter
          (fun u => SCCutsPre.Vc G d W (vtx (x i) u j) ≤
            (d : ℝ) ^ (-((2 : ℝ) ^ k.1) / (10 * c0)))).filter
          (fun u => vtx (x i) u j = z)).filter (fun u => prd (a i) u j = p) =
          (rtPre G (a i) (x i) j).filter
            (fun u => prd (a i) u j = p ∧ vtx (x i) u j = z) := by
        ext u; simp only [Finset.mem_filter]
        exact ⟨fun ⟨⟨⟨h1, _⟩, h3⟩, h4⟩ => ⟨h1, h4, h3⟩,
          fun ⟨h1, h2, h3⟩ => ⟨⟨⟨h1, h3.symm ▸ hVz⟩, h3⟩, h2⟩⟩
      rw [hflt2, Finset.sum_mul]
      refine Finset.sum_congr rfl fun u hu => ?_
      rw [Finset.mem_filter] at hu
      obtain ⟨hur, hpu, hzu⟩ := hu
      have hadj_pz : G.Adj p z := by
        rw [← hpu, ← hzu]; exact rtPre_adj_prd_vtx G (hdart i) hur le_rfl
      rw [hpu, hzu]
      simp only [Fintype.sum_bool, rows2, t42_rows2, if_pos hadj_pz, ↓reduceIte, Bool.false_eq_true]
      ring
    · rw [if_neg hVz, zero_mul, zero_mul]
      refine Finset.sum_eq_zero fun u hu => ?_
      rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_filter] at hu
      exact absurd (hu.1.2 ▸ hu.1.1.2) hVz
  rw [hlhs]
  simp only [Fintype.sum_prod_type]
  have hswap : ∀ M : {M : ℕ // M ∈ lenSet c0 (2 ^ k.1)},
      ((lenSet c0 (2 ^ k.1)).card : ℝ)⁻¹ * ((2 : ℝ) ^ k.1)⁻¹ *
        ∑ i ∈ univ.filter (fun i : ι =>
          SCTransport.scIdx d c0 (SCCutsPre.Vc G d W (x i)) = k.1),
          ∑ j ∈ range (Bc c0 K * 2 ^ k.1 + 1),
            ∑ z : V, ∑ p : V,
              (if SCCutsPre.Vc G d W z ≤ (d : ℝ) ^ (-((2 : ℝ) ^ k.1) / (10 * c0))
                then (1 : ℝ) else 0) *
              (∑ _u ∈ (rtPre G (a i) (x i) j).filter
                (fun u => prd (a i) u j = p ∧ vtx (x i) u j = z), ((d : ℝ)⁻¹) ^ j) *
              (∑ b : Bool, (∑ y, rows2.coef ⟨k, z, p, M, b⟩ y *
                  SCPositive.centSpin G lam σ y) ^ 2) =
      ∑ z : V, ∑ p : V, ∑ b : Bool,
        rows2.wt ⟨k, z, p, M, b⟩ *
          (∑ y, rows2.coef ⟨k, z, p, M, b⟩ y * SCPositive.centSpin G lam σ y) ^ 2 := by
    intro M
    have h1 : ∀ i, ∑ j ∈ range (Bc c0 K * 2 ^ k.1 + 1), ∑ z : V, ∑ p : V,
          (if SCCutsPre.Vc G d W z ≤ (d : ℝ) ^ (-((2 : ℝ) ^ k.1) / (10 * c0))
            then (1 : ℝ) else 0) *
          (∑ _u ∈ (rtPre G (a i) (x i) j).filter
            (fun u => prd (a i) u j = p ∧ vtx (x i) u j = z), ((d : ℝ)⁻¹) ^ j) *
          (∑ b : Bool, (∑ y, rows2.coef ⟨k, z, p, M, b⟩ y *
              SCPositive.centSpin G lam σ y) ^ 2) =
        ∑ z : V, ∑ p : V, ∑ j ∈ range (Bc c0 K * 2 ^ k.1 + 1),
          (if SCCutsPre.Vc G d W z ≤ (d : ℝ) ^ (-((2 : ℝ) ^ k.1) / (10 * c0))
            then (1 : ℝ) else 0) *
          (∑ _u ∈ (rtPre G (a i) (x i) j).filter
            (fun u => prd (a i) u j = p ∧ vtx (x i) u j = z), ((d : ℝ)⁻¹) ^ j) *
          (∑ b : Bool, (∑ y, rows2.coef ⟨k, z, p, M, b⟩ y *
              SCPositive.centSpin G lam σ y) ^ 2) := fun i => by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z _ => Finset.sum_comm
    simp_rw [h1]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    have hpull_j : ∀ i, ∑ j ∈ range (Bc c0 K * 2 ^ k.1 + 1),
          (if SCCutsPre.Vc G d W z ≤ (d : ℝ) ^ (-((2 : ℝ) ^ k.1) / (10 * c0))
            then (1 : ℝ) else 0) *
          (∑ _u ∈ (rtPre G (a i) (x i) j).filter
            (fun u => prd (a i) u j = p ∧ vtx (x i) u j = z), ((d : ℝ)⁻¹) ^ j) *
          (∑ b : Bool, (∑ y, rows2.coef ⟨k, z, p, M, b⟩ y *
              SCPositive.centSpin G lam σ y) ^ 2) =
        (if SCCutsPre.Vc G d W z ≤ (d : ℝ) ^ (-((2 : ℝ) ^ k.1) / (10 * c0))
            then (1 : ℝ) else 0) *
          (∑ j ∈ range (Bc c0 K * 2 ^ k.1 + 1),
            ∑ _u ∈ (rtPre G (a i) (x i) j).filter
              (fun u => prd (a i) u j = p ∧ vtx (x i) u j = z), ((d : ℝ)⁻¹) ^ j) *
          (∑ b : Bool, (∑ y, rows2.coef ⟨k, z, p, M, b⟩ y *
              SCPositive.centSpin G lam σ y) ^ 2) := fun i => by
      rw [← Finset.sum_mul, ← Finset.mul_sum]
    simp_rw [hpull_j]
    rw [← Finset.sum_mul, ← Finset.mul_sum]
    dsimp only [rows2, t42_rows2]
    simp only [Fintype.sum_bool]
    ring
  simp_rw [hswap]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => Finset.sum_comm

end t42_helpers

/-- **[T42]** (`proof/batches.md:118-124`, §4.2). -/
theorem t42_proof {d : ℕ} (hd : 2 ≤ d) (hP4c : SCCutsPre.P4ChargeStmt d)
    (hQ61 : SCTransportB.TrBQ6C1Stmt d) (hQ62 : SCTransportB.TrBQ6C2Stmt d) (hJ2 : J2Stmt d)
    (hJ8 : J8Stmt d) (hJ9 : J9Stmt d) : T42Stmt d := by
  classical
  intro lamLo Kth Cb mult hlo hKth hCb
  obtain ⟨Ch, hCh, HP4c⟩ := hP4c
  obtain ⟨Csop, hCsop, HSop⟩ := SCTransport.sop_l1 hd
  obtain ⟨CVb, hCVb, HVb⟩ := SCTransport.v_bundle_node hd Ch
  obtain ⟨Cs, hCs0, hCs⟩ := SCAng.sand_width hd
  obtain ⟨δ₀, C9, hδ₀, hC9, hJ9_2⟩ := hJ9 2 two_pos
  obtain ⟨c0_2, hc0_2, HJ2⟩ := hJ2 lamLo Cb hlo hCb
  obtain ⟨c0_8, hc0_8, HJ8⟩ := hJ8 lamLo Cb hlo hCb
  refine ⟨min (min c0_2 c0_8) (1 / 2),
    lt_min (lt_min hc0_2 hc0_8) (by norm_num), fun c0 hc0 hc0s => ?_⟩
  have hc02 : c0 ≤ c0_2 := (hc0s.trans (min_le_left _ _)).trans (min_le_left _ _)
  have hc08 : c0 ≤ c0_8 := (hc0s.trans (min_le_left _ _)).trans (min_le_right _ _)
  have hc0h : c0 ≤ 1 / 2 := hc0s.trans (min_le_right _ _)
  obtain ⟨ρ, κ, hρ0, hρ1, hκ, HJ8K⟩ := HJ8 c0 hc0 hc08
  intro K
  -- Trivial case `K = 0`: `termOne = 0`
  rcases Nat.eq_zero_or_pos K with rfl | hKpos
  · refine ⟨0, fun R0 _ => ⟨0, 1, 0, one_pos, le_rfl, ?_⟩⟩
    intro V _ _ G _ hdeg Pth lam O W ι _ _ a x hset _
    have hlam : ∀ v, 0 ≤ lam v := fun v => by
      rcases hset.lam_ok v with h | h
      · rw [h]
      · exact hlo.le.trans h.1
    have hzero : ∀ σ, (1 : ℝ) * ∑ i, (if R0 ≤ Rsc G d c0 W (x i) then
        avgPar c0 0 (Rsc G d c0 W (x i)) (fun θ =>
          termOne G d lam c0 W O (Rsc G d c0 W (x i)) θ (a i) (x i) σ) else 0) ^ 2 = 0 := by
      intro σ
      have : ∀ i, (if R0 ≤ Rsc G d c0 W (x i) then
          avgPar c0 0 (Rsc G d c0 W (x i)) (fun θ =>
            termOne G d lam c0 W O (Rsc G d c0 W (x i)) θ (a i) (x i) σ) else 0) ^ 2 = 0 := by
        intro i
        split_ifs
        · simp [termOne, avgPar]
        · simp
      simp [this]
    unfold SCPositive.logMGF
    simp only [hzero, Real.exp_zero, mul_one, SCPositive.hcMu_sum_one G hlam, Real.log_one, zero_mul]
    exact le_rfl
  -- Main case `1 ≤ K`
  obtain ⟨CJ2, hCJ2, HJ2K⟩ := HJ2 c0 hc0 hc02 K
  obtain ⟨C8, hC8, HJ8G⟩ := HJ8K K
  set C7 : ℝ := Cs / (1 - (d : ℝ)⁻¹) with hC7def
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hqpos : 0 < 1 - (d : ℝ)⁻¹ := by
    have : (d : ℝ)⁻¹ ≤ 1 / 2 := by
      rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by positivity) hd'
    linarith
  have hC7nn : 0 ≤ C7 := div_nonneg hCs0 hqpos.le
  set M_small : ℝ := max (C7 / min δ₀ (1 / 2)) (4 * (|alphaJ d| + |betaJ d|) * C7)
  set R0s : ℕ := max 2 (⌈M_small ^ 2⌉₊ + 1)
  refine ⟨R0s, fun R0 hR0 => ?_⟩
  have hR0_2 : 2 ≤ R0 := (le_max_left 2 _).trans hR0
  obtain ⟨c1, C1, hc1, hC1, HQ61⟩ := hQ61 (max 1 Kth) (2 * (mult : ℝ)) 1 Ch 2 10
    (le_max_left 1 Kth) (by positivity) zero_le_one hCh
  obtain ⟨Cj, c2, C2, hc2, hC2, HQ62⟩ := hQ62 Kth (2 * (mult : ℝ)) 1 Ch c0 (Bc c0 K) 1
    ⌈10 / c0⌉₊ hKth (by positivity) zero_le_one hCh hc0
  set CW : ℝ := 1 + C8 * (1 + 1 / κ)
  set Cbat : ℝ := 4 * Real.exp (2 * C9 * ((d : ℝ) + 1) * C7 ^ 2)
  set Cblk : ℝ := (2 + 2 * CW ^ 2) * (1 + Cbat ^ nbMax c0)
  set CJm2 : ℝ := Cblk ^ K
  set αR : ℝ := 3 * Real.log (d : ℝ) / (10 * c0)
  set βR : ℝ := (K : ℝ) * (d : ℝ) * C7 * (Bc c0 K : ℝ)
  set Cdiff : ℝ := CJ2 * (2 + C8 * (1 + 1 / κ)) ^ K * Real.exp (βR ^ 2 / (4 * αR))
  set CV : ℝ := (mult : ℝ) * (1 + Csop)
  set C2fac : ℝ := 2 * (K : ℝ) ^ 2 * CJm2
  have hC2fac_nn : 0 ≤ C2fac := by positivity
  set c : ℝ := min (c1 / 12) (c2 / (6 * C2fac + 1)) with hcdef
  have hc : 0 < c := lt_min (by positivity) (by positivity)
  refine ⟨Cj, c, 3 * c * Cdiff ^ 2 * CV + C1 / 2 + C2 / 2, hc, by positivity, ?_⟩
  intro V _ _ G _ hdeg Pth lam O W ι _ _ a x hset hret
  have hcut_bd : ∀ z, 0 ≤ SCCutsPre.cutCharge G d z ∧ SCCutsPre.cutCharge G d z ≤ Ch :=
    (HP4c V G hdeg).1
  have hGcut : ∀ z, ∑ y, Walks.greenFn G d z y * SCCutsPre.cutCharge G d y ≤ Ch :=
    (HP4c V G hdeg).2.1
  have hcut_nn : ∀ z, 0 ≤ SCCutsPre.cutCharge G d z := fun z => (hcut_bd z).1
  have hlam : ∀ v, 0 ≤ lam v := fun v => by
    rcases hset.lam_ok v with h | h
    · rw [h]
    · exact hlo.le.trans h.1
  have hsubcrit : SCPositive.IsSubcrit d lam := fun v => by
    rcases hset.lam_ok v with h | h
    · rw [h]; exact ⟨le_rfl, (lamc_pos hd).le⟩
    · exact ⟨hlo.le.trans h.1, h.2⟩
  have hμ0 := SCPositive.hcMu_nonneg G hlam
  have hμ1 := SCPositive.hcMu_sum_one G hlam
  have hVb := HVb V G hdeg (SCCutsPre.cutCharge G d) hcut_bd hGcut W hset.W_nn
  set R : ι → ℕ := fun i => Rsc G d c0 W (x i) with hRdef
  have hR_small : ∀ {r : ℕ}, R0 ≤ r → C7 / Real.sqrt r ≤ min δ₀ (1 / 2) := by
    intro r hr
    have hr1 : M_small ^ 2 < (r : ℝ) := by
      have h1 : (⌈M_small ^ 2⌉₊ + 1 : ℕ) ≤ r := le_trans (le_max_right 2 _) (hR0.trans hr)
      have h2 : M_small ^ 2 ≤ (⌈M_small ^ 2⌉₊ : ℝ) := Nat.le_ceil _
      have h3 : (⌈M_small ^ 2⌉₊ : ℝ) + 1 ≤ (r : ℝ) := by exact_mod_cast h1
      linarith
    have hM_le : M_small ≤ Real.sqrt r := by
      have hsr := Real.sqrt_le_sqrt hr1.le
      rw [Real.sqrt_sq_eq_abs] at hsr
      exact (le_abs_self _).trans hsr
    have hdm : 0 < min δ₀ (1 / 2) := lt_min hδ₀ (by norm_num)
    have hsr_pos : 0 < Real.sqrt r := Real.sqrt_pos.2 (by exact_mod_cast (by omega : 0 < r))
    rw [div_le_iff₀ hsr_pos]
    have h1 : C7 / min δ₀ (1 / 2) ≤ Real.sqrt r := (le_max_left _ _).trans hM_le
    rw [div_le_iff₀ hdm] at h1
    linarith
  have hR_H : ∀ {r : ℕ}, R0 ≤ r → 2 * (|alphaJ d| + |betaJ d|) * (C7 / Real.sqrt r) ≤ 1 / 2 := by
    intro r hr
    have hr1 : M_small ^ 2 < (r : ℝ) := by
      have h1 : (⌈M_small ^ 2⌉₊ + 1 : ℕ) ≤ r := le_trans (le_max_right 2 _) (hR0.trans hr)
      have h2 : M_small ^ 2 ≤ (⌈M_small ^ 2⌉₊ : ℝ) := Nat.le_ceil _
      have h3 : (⌈M_small ^ 2⌉₊ : ℝ) + 1 ≤ (r : ℝ) := by exact_mod_cast h1
      linarith
    have hM_le : M_small ≤ Real.sqrt r := by
      have hsr := Real.sqrt_le_sqrt hr1.le
      rw [Real.sqrt_sq_eq_abs] at hsr
      exact (le_abs_self _).trans hsr
    have hsr_pos : 0 < Real.sqrt r := Real.sqrt_pos.2 (by exact_mod_cast (by omega : 0 < r))
    have h1 : 4 * (|alphaJ d| + |betaJ d|) * C7 ≤ Real.sqrt r := (le_max_right _ _).trans hM_le
    have h2 : 2 * (|alphaJ d| + |betaJ d|) * (C7 / Real.sqrt r) =
        (4 * (|alphaJ d| + |betaJ d|) * C7) / (2 * Real.sqrt r) := by ring
    rw [h2, div_le_iff₀ (by positivity)]
    linarith
  -- Split each row into `FA`, `FB`, `FD`
  set FA : ι → (V → Bool) → ℝ := fun i σ =>
    if R0 ≤ R i then avgPar c0 K (R i) (fun θ =>
      termOne G d lam c0 W O (R i) θ (a i) (x i) σ -
        termOneExt G d lam c0 W O (R i) θ (a i) (x i) σ) else 0 with hFAdef
  set FB : ι → (V → Bool) → ℝ := fun i σ =>
    if R0 ≤ R i then avgPar c0 K (R i) (fun θ =>
      termOneExtBlk G d lam c0 W O (R i) θ (a i) (x i) ⟨0, hKpos⟩ σ) else 0 with hFBdef
  set FD : ι → (V → Bool) → ℝ := fun i σ =>
    if R0 ≤ R i then ∑ h ∈ (univ : Finset (Fin K)).filter (fun h => 1 ≤ h.1),
      avgPar c0 K (R i) (fun θ =>
        termOneExtBlk G d lam c0 W O (R i) θ (a i) (x i) h σ) else 0 with hFDdef
  have hsplit_row : ∀ i σ,
      (if R0 ≤ R i then avgPar c0 K (R i) (fun θ =>
        termOne G d lam c0 W O (R i) θ (a i) (x i) σ) else 0) = FA i σ + FB i σ + FD i σ := by
    intro i σ
    by_cases hRi : R0 ≤ R i
    · simp only [hFAdef, hFBdef, hFDdef, if_pos hRi]
      have h1 : avgPar c0 K (R i) (fun θ => termOne G d lam c0 W O (R i) θ (a i) (x i) σ) =
          avgPar c0 K (R i) (fun θ => termOne G d lam c0 W O (R i) θ (a i) (x i) σ -
            termOneExt G d lam c0 W O (R i) θ (a i) (x i) σ) +
          avgPar c0 K (R i) (fun θ => termOneExt G d lam c0 W O (R i) θ (a i) (x i) σ) := by
        unfold avgPar; rw [← mul_add, ← Finset.sum_add_distrib]
        congr 1; exact Finset.sum_congr rfl fun _ _ => by ring
      have h2 : avgPar c0 K (R i) (fun θ => termOneExt G d lam c0 W O (R i) θ (a i) (x i) σ) =
          avgPar c0 K (R i) (fun θ =>
            termOneExtBlk G d lam c0 W O (R i) θ (a i) (x i) ⟨0, hKpos⟩ σ) +
          ∑ h ∈ (univ : Finset (Fin K)).filter (fun h => 1 ≤ h.1),
            avgPar c0 K (R i) (fun θ =>
              termOneExtBlk G d lam c0 W O (R i) θ (a i) (x i) h σ) := by
        unfold termOneExt avgPar
        rw [Finset.sum_comm, Finset.mul_sum]
        rw [← Finset.add_sum_erase univ _ (Finset.mem_univ (⟨0, hKpos⟩ : Fin K))]
        congr 1
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext h; simp [Fin.ext_iff]; omega
      linarith
    · simp [hFAdef, hFBdef, hFDdef, if_neg hRi]
  -- Part 1 (`FA`), Part 2 (`FB` / `rows1`), Part 3 (`FD` / `rows2`)
  have hFA_bd : ∀ i σ, 0 < SCProb.hcMu G lam σ →
      FA i σ ^ 2 ≤ Cdiff ^ 2 * SCCutsPre.Vc G d W (x i) := fun i σ hσ =>
    t42_FA_bound G hd hdeg hCs0 hCs hρ0 hρ1 hκ hC8 hCJ2 hc0 hc0h hR0_2
      (fun hr => (hR_small hr).trans (min_le_right _ _)) hlam (hset.row i).dart
      (hVb.1 (x i)).1 (hVb.1 (x i)).2.1 (HJ2K V G hdeg lam O W (a i) (x i) (hset.row i))
      (fun θ hθ t₀ t₁ ht01 ht1 hdiff u₁ hu₁ hchk σ' hσ' =>
        HJ8G V G hdeg lam O W (a i) (x i) (hset.row i) θ hθ t₀ t₁ ht01 ht1 hdiff u₁ hu₁ hchk σ' hσ')
      hσ
  let rows1 := t42_rows1 G d lam c0 W R0 a x
  obtain ⟨hRK1, hOrg1, hLen1, hFB_le_rows1⟩ :=
    t42_rows1_props G hd hdeg hc0 hc0h hKpos hR0_2 Pth hlam O W a x
      (fun i => (hset.row i).dart) hset.root_A hset.mult_le
      (fun z => ⟨(hVb.1 z).1, (hVb.1 z).2.1⟩)
  set S : Finset ℕ := (univ.image (fun i : ι =>
    SCTransport.scIdx d c0 (SCCutsPre.Vc G d W (x i)))).filter (fun k => R0 ≤ 2 ^ k)
  let rows2 := t42_rows2 G d lam c0 K W S a x
  obtain ⟨hRK2, hSc2, hOrg2, hLen2⟩ :=
    t42_rows2_props G hd hdeg hc0 hc0h hR0_2 Pth hlam W a x hset.root_A hset.mult_le hret S
      (fun k hk => (Finset.mem_filter.1 hk).2)
  have hFD_le_rows2 : ∀ σ, 0 < SCProb.hcMu G lam σ →
      ∑ i, FD i σ ^ 2 ≤
        C2fac * ∑ r : Idx2 V S c0, rows2.wt r *
          (∑ y, rows2.coef r y * SCPositive.centSpin G lam σ y) ^ 2 := by
    intro σ hσ
    have hrow_i : ∀ i : ι, FD i σ ^ 2 ≤
        if R0 ≤ R i then
          C2fac * ∑ M ∈ lenSet c0 (R i), ((lenSet c0 (R i)).card : ℝ)⁻¹ * ((R i : ℝ))⁻¹ *
            ∑ j ∈ range (Bc c0 K * R i + 1),
              ∑ u ∈ (rtPre G (a i) (x i) j).filter
                (fun u => SCCutsPre.Vc G d W (vtx (x i) u j) ≤
                  (d : ℝ) ^ (-(R i : ℝ) / (10 * c0))),
                ((d : ℝ)⁻¹) ^ j *
                  ((∑ y, dartCoef0 G d (prd (a i) u j) (vtx (x i) u j) M y *
                      SCPositive.centSpin G lam σ y) ^ 2 +
                   (∑ y, dartCoef1 G d lam (prd (a i) u j) (vtx (x i) u j) M y *
                      SCPositive.centSpin G lam σ y) ^ 2)
        else 0 := by
      intro i
      by_cases hRi : R0 ≤ R i
      · simp only [hFDdef, if_pos hRi]
        exact t42_FD_row_bound G hd hdeg hδ₀ hC9 hCs0 hCs hJ9_2 hρ0 hρ1 hκ hC8 hc0 hc0h
          (le_trans hR0_2 hRi) (hR_small hRi) (hR_H hRi) hlam (hset.row i).dart
          (fun θ hθ t₀ t₁ ht01 ht1 hdiff u₁ hu₁ hchk σ' hσ' =>
            HJ8G V G hdeg lam O W (a i) (x i) (hset.row i) θ hθ t₀ t₁ ht01 ht1 hdiff u₁ hu₁ hchk σ' hσ')
          hσ
      · simp [hFDdef, if_neg hRi]
    calc ∑ i, FD i σ ^ 2
        ≤ ∑ i, (if R0 ≤ R i then
            C2fac * ∑ M ∈ lenSet c0 (R i), ((lenSet c0 (R i)).card : ℝ)⁻¹ * ((R i : ℝ))⁻¹ *
              ∑ j ∈ range (Bc c0 K * R i + 1),
                ∑ u ∈ (rtPre G (a i) (x i) j).filter
                  (fun u => SCCutsPre.Vc G d W (vtx (x i) u j) ≤
                    (d : ℝ) ^ (-(R i : ℝ) / (10 * c0))),
                  ((d : ℝ)⁻¹) ^ j *
                    ((∑ y, dartCoef0 G d (prd (a i) u j) (vtx (x i) u j) M y *
                        SCPositive.centSpin G lam σ y) ^ 2 +
                     (∑ y, dartCoef1 G d lam (prd (a i) u j) (vtx (x i) u j) M y *
                        SCPositive.centSpin G lam σ y) ^ 2)
          else 0) := Finset.sum_le_sum fun i _ => hrow_i i
      _ = C2fac * ∑ i, (if R0 ≤ R i then
            ∑ M ∈ lenSet c0 (R i), ((lenSet c0 (R i)).card : ℝ)⁻¹ * ((R i : ℝ))⁻¹ *
              ∑ j ∈ range (Bc c0 K * R i + 1),
                ∑ u ∈ (rtPre G (a i) (x i) j).filter
                  (fun u => SCCutsPre.Vc G d W (vtx (x i) u j) ≤
                    (d : ℝ) ^ (-(R i : ℝ) / (10 * c0))),
                  ((d : ℝ)⁻¹) ^ j *
                    ((∑ y, dartCoef0 G d (prd (a i) u j) (vtx (x i) u j) M y *
                        SCPositive.centSpin G lam σ y) ^ 2 +
                     (∑ y, dartCoef1 G d lam (prd (a i) u j) (vtx (x i) u j) M y *
                        SCPositive.centSpin G lam σ y) ^ 2)
          else 0) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => by split_ifs <;> ring
      _ = C2fac * ∑ r : Idx2 V S c0, rows2.wt r *
            (∑ y, rows2.coef r y * SCPositive.centSpin G lam σ y) ^ 2 := by
          rw [t42_FD_reidx G lam c0 K R0 W a x (fun i => (hset.row i).dart) σ]
  -- Part 4: Combine via log-MGF calculus, `sum_Vc_le`, and (Q6) cases 1 & 2
  set Z : ℝ := zBat G d Kth c0 Cj Pth + ∑ z, W z with hZdef
  have hSV := sum_Vc_le G hd hdeg hcut_nn hCsop (HSop V G hdeg) Pth W hset.W_nn Kth c0 Cj mult x
    hset.root_A hset.mult_le
  have hQ1 := HQ61 V G hdeg (SCCutsPre.cutCharge G d) W hcut_bd hGcut hset.W_nn Pth
    (Idx1 ι R c0 R0) rows1 hRK1 hOrg1 hLen1 lam hsubcrit
  have hQ2 := HQ62 V G hdeg (SCCutsPre.cutCharge G d) W hcut_bd hGcut hset.W_nn Pth S
    (Idx2 V S c0) rows2 hRK2 hSc2 hOrg2 hLen2 lam hsubcrit
  have hZ1 : SCTransportB.zTB1 G d (max 1 Kth) (SCCutsPre.cutCharge G d) Pth + ∑ z, W z ≤ Z := by
    have := zTB1_le_zBat G hd hdeg hcut_nn Kth c0 Cj Pth
    linarith
  have hZ2 : SCTransportB.zTB2 G d Kth c0 Cj (SCCutsPre.cutCharge G d) Pth + ∑ z, W z ≤ Z := by
    have := zTB2_le_zBat G hd hdeg hcut_nn Kth c0 Cj Pth
    linarith
  set Q1X : (V → Bool) → ℝ := fun σ => ∑ r : Idx1 ι R c0 R0, rows1.wt r *
    (∑ y, rows1.coef r y * SCPositive.centSpin G lam σ y) ^ 2
  set Q2X : (V → Bool) → ℝ := fun σ => ∑ r : Idx2 V S c0, rows2.wt r *
    (∑ y, rows2.coef r y * SCPositive.centSpin G lam σ y) ^ 2
  have hQ1X0 : ∀ σ, 0 ≤ Q1X σ := fun σ =>
    Finset.sum_nonneg fun r _ => mul_nonneg (hRK1 r).1 (sq_nonneg _)
  have hQ2X0 : ∀ σ, 0 ≤ Q2X σ := fun σ =>
    Finset.sum_nonneg fun r _ => mul_nonneg (hRK2 r).1 (sq_nonneg _)
  have hpt : ∀ σ, 0 < SCProb.hcMu G lam σ →
      c * ∑ i, (if R0 ≤ R i then avgPar c0 K (R i) (fun θ =>
          termOne G d lam c0 W O (R i) θ (a i) (x i) σ) else 0) ^ 2 ≤
        3 * c * Cdiff ^ 2 * CV * Z + (6 * c * Q1X σ + 3 * c * C2fac * Q2X σ) := by
    intro σ hσ
    have h1 : ∑ i, (if R0 ≤ R i then avgPar c0 K (R i) (fun θ =>
          termOne G d lam c0 W O (R i) θ (a i) (x i) σ) else 0) ^ 2 ≤
        3 * ∑ i, FA i σ ^ 2 + 3 * ∑ i, FB i σ ^ 2 + 3 * ∑ i, FD i σ ^ 2 := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun i _ => by rw [hsplit_row i σ]; exact sq3_le' _ _ _
    have h2 : ∑ i, FA i σ ^ 2 ≤ Cdiff ^ 2 * CV * Z := by
      calc ∑ i, FA i σ ^ 2 ≤ ∑ i, Cdiff ^ 2 * SCCutsPre.Vc G d W (x i) :=
            Finset.sum_le_sum fun i _ => hFA_bd i σ hσ
        _ = Cdiff ^ 2 * ∑ i, SCCutsPre.Vc G d W (x i) := by rw [Finset.mul_sum]
        _ ≤ Cdiff ^ 2 * (CV * Z) := mul_le_mul_of_nonneg_left hSV (by positivity)
        _ = Cdiff ^ 2 * CV * Z := by ring
    have h3 : ∑ i, FB i σ ^ 2 ≤ 2 * Q1X σ := hFB_le_rows1 σ
    have h4 : ∑ i, FD i σ ^ 2 ≤ C2fac * Q2X σ := hFD_le_rows2 σ hσ
    have hsum : ∑ i, (if R0 ≤ R i then avgPar c0 K (R i) (fun θ =>
          termOne G d lam c0 W O (R i) θ (a i) (x i) σ) else 0) ^ 2 ≤
        3 * (Cdiff ^ 2 * CV * Z) + 3 * (2 * Q1X σ) + 3 * (C2fac * Q2X σ) := by
      linarith [h1, h2, h3, h4]
    calc c * ∑ i, (if R0 ≤ R i then avgPar c0 K (R i) (fun θ =>
            termOne G d lam c0 W O (R i) θ (a i) (x i) σ) else 0) ^ 2
        ≤ c * (3 * (Cdiff ^ 2 * CV * Z) + 3 * (2 * Q1X σ) + 3 * (C2fac * Q2X σ)) :=
          mul_le_mul_of_nonneg_left hsum hc.le
      _ = 3 * c * Cdiff ^ 2 * CV * Z + (6 * c * Q1X σ + 3 * c * C2fac * Q2X σ) := by ring
  unfold SCPositive.logMGF
  calc Real.log (∑ σ, SCProb.hcMu G lam σ * Real.exp (c * ∑ i,
        (if R0 ≤ R i then avgPar c0 K (R i) (fun θ =>
          termOne G d lam c0 W O (R i) θ (a i) (x i) σ) else 0) ^ 2))
      ≤ Real.log (∑ σ, SCProb.hcMu G lam σ * Real.exp (3 * c * Cdiff ^ 2 * CV * Z +
          (6 * c * Q1X σ + 3 * c * C2fac * Q2X σ))) :=
        logMGF_mono_supp hμ0 hμ1 hpt
    _ = 3 * c * Cdiff ^ 2 * CV * Z + Real.log (∑ σ, SCProb.hcMu G lam σ *
          Real.exp (6 * c * Q1X σ + 3 * c * C2fac * Q2X σ)) :=
        logMGF_add_const hμ0 hμ1 _ _
    _ ≤ 3 * c * Cdiff ^ 2 * CV * Z +
          ((1 / 2) * Real.log (∑ σ, SCProb.hcMu G lam σ * Real.exp (2 * (6 * c * Q1X σ))) +
           (1 / 2) * Real.log (∑ σ, SCProb.hcMu G lam σ *
             Real.exp (2 * (3 * c * C2fac * Q2X σ)))) := by
        gcongr; exact logMGF_add_half hμ0 hμ1 _ _
    _ ≤ 3 * c * Cdiff ^ 2 * CV * Z + ((1 / 2) * (C1 * Z) + (1 / 2) * (C2 * Z)) := by
        gcongr
        · have e : ∀ σ, 2 * (6 * c * Q1X σ) = (12 * c) * Q1X σ := fun σ => by ring
          simp only [e]
          refine (logMGF_scale hμ0 hμ1 hQ1X0 (c := 12 * c) (c' := c1) ?_).trans
            (hQ1.trans (mul_le_mul_of_nonneg_left hZ1 hC1))
          rw [hcdef]; linarith [min_le_left (c1 / 12) (c2 / (6 * C2fac + 1))]
        · have e : ∀ σ, 2 * (3 * c * C2fac * Q2X σ) = (6 * C2fac * c) * Q2X σ := fun σ => by ring
          simp only [e]
          refine (logMGF_scale hμ0 hμ1 hQ2X0 (c := 6 * C2fac * c) (c' := c2) ?_).trans
            (hQ2.trans (mul_le_mul_of_nonneg_left hZ2 hC2))
          have hc_le : c ≤ c2 / (6 * C2fac + 1) := by
            rw [hcdef]; exact min_le_right _ _
          have hpos : 0 < 6 * C2fac + 1 := by linarith
          calc 6 * C2fac * c ≤ 6 * C2fac * (c2 / (6 * C2fac + 1)) :=
                mul_le_mul_of_nonneg_left hc_le (by positivity)
            _ ≤ (6 * C2fac + 1) * (c2 / (6 * C2fac + 1)) :=
                mul_le_mul_of_nonneg_right (by linarith) (div_nonneg hc2.le hpos.le)
            _ = c2 := mul_div_cancel₀ c2 hpos.ne'
    _ = (3 * c * Cdiff ^ 2 * CV + C1 / 2 + C2 / 2) * Z := by ring

end CritFPTAS.SCBatches.N
