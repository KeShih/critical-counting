import CritFPTAS.SCLargeDefs
import CritFPTAS.SCHeatFinal
import CritFPTAS.SCTransportFinal
import CritFPTAS.scclkrowsN_rdn_term

/-!
# SC-LARGE node [L6] (`lg_l6`): PROVED

Proves `lg_l6_proof` (frozen statement `SCLargeNodes.lean:64`, `LgL6Stmt d` in `SCLargeDefs.lean:432`),
formalizing `proof/large.md` §3 ((L5), (L6), and Hölder over scales).
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.SCLarge

open Finset Walks SCPositive

namespace LgL6Aux

/-! ## Section 1: Elementary log-moment, Hölder, and charge helpers -/

lemma sum_mu_exp_pos {Ω : Type*} [Fintype Ω] {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω)
    (hμ1 : ∑ ω, μ ω = 1) (F : Ω → ℝ) : 0 < ∑ ω, μ ω * Real.exp (F ω) := by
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
    linarith

/-- Generalized Hölder inequality for `logMGF` via weighted AM-GM. -/
lemma logMGF_sum_le {Ω : Type*} [Fintype Ω] {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω)
    (hμ1 : ∑ ω, μ ω = 1) {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (p : ι → ℝ) (hp : ∀ i ∈ S, 0 ≤ p i) (hp1 : ∑ i ∈ S, p i ≤ 1)
    (Y : ι → Ω → ℝ) :
    Real.log (∑ ω, μ ω * Real.exp (∑ i ∈ S, p i * Y i ω)) ≤
      ∑ i ∈ S, p i * Real.log (∑ ω, μ ω * Real.exp (Y i ω)) := by
  set Z : ι → ℝ := fun i => ∑ ω, μ ω * Real.exp (Y i ω)
  have hZpos : ∀ i, 0 < Z i := fun i => sum_mu_exp_pos hμ hμ1 (Y i)
  set S' : Finset (Option ι) := insert none (S.image some)
  set w : Option ι → ℝ := fun x => x.elim (1 - ∑ i ∈ S, p i) p
  have hw0 : ∀ x ∈ S', 0 ≤ w x := by
    intro x hx
    rcases Finset.mem_insert.1 hx with rfl | hx'
    · simp only [w, Option.elim]; linarith
    · rcases Finset.mem_image.1 hx' with ⟨i, hi, rfl⟩
      exact hp i hi
  have hnone : (none : Option ι) ∉ S.image some := by simp
  have hw1 : ∑ x ∈ S', w x = 1 := by
    rw [Finset.sum_insert hnone, Finset.sum_image (fun a _ b _ h => Option.some.inj h)]
    simp [w]
  have hpt : ∀ ω : Ω,
      Real.exp (∑ i ∈ S, p i * Y i ω) / ∏ i ∈ S, Z i ^ p i ≤
        (1 - ∑ i ∈ S, p i) + ∑ i ∈ S, p i * (Real.exp (Y i ω) / Z i) := by
    intro ω
    set z : Option ι → ℝ := fun x => x.elim 1 (fun i => Real.exp (Y i ω) / Z i)
    have hz0 : ∀ x ∈ S', 0 ≤ z x := by
      intro x hx
      rcases Finset.mem_insert.1 hx with rfl | hx'
      · simp [z]
      · rcases Finset.mem_image.1 hx' with ⟨i, _, rfl⟩
        exact div_nonneg (Real.exp_pos _).le (hZpos i).le
    have ham := Real.geom_mean_le_arith_mean_weighted S' w z hw0 hw1 hz0
    have hlhs : ∏ x ∈ S', z x ^ w x =
        Real.exp (∑ i ∈ S, p i * Y i ω) / ∏ i ∈ S, Z i ^ p i := by
      rw [Finset.prod_insert hnone, Finset.prod_image (fun a _ b _ h => Option.some.inj h)]
      simp only [z, w, Option.elim, Real.one_rpow, one_mul]
      rw [Real.exp_sum, ← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [Real.div_rpow (Real.exp_pos _).le (hZpos i).le, ← Real.exp_mul, mul_comm (Y i ω)]
    have hrhs : ∑ x ∈ S', w x * z x =
        (1 - ∑ i ∈ S, p i) + ∑ i ∈ S, p i * (Real.exp (Y i ω) / Z i) := by
      rw [Finset.sum_insert hnone, Finset.sum_image (fun a _ b _ h => Option.some.inj h)]
      simp [w, z]
    rwa [hlhs, hrhs] at ham
  have hPpos : 0 < ∏ i ∈ S, Z i ^ p i :=
    Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (hZpos i) _
  have hsum_le : (∑ ω, μ ω * Real.exp (∑ i ∈ S, p i * Y i ω)) / (∏ i ∈ S, Z i ^ p i) ≤ 1 := by
    calc (∑ ω, μ ω * Real.exp (∑ i ∈ S, p i * Y i ω)) / (∏ i ∈ S, Z i ^ p i)
        = ∑ ω, μ ω * (Real.exp (∑ i ∈ S, p i * Y i ω) / ∏ i ∈ S, Z i ^ p i) := by
          rw [Finset.sum_div]; exact Finset.sum_congr rfl fun ω _ => mul_div_assoc _ _ _
      _ ≤ ∑ ω, μ ω * ((1 - ∑ i ∈ S, p i) + ∑ i ∈ S, p i * (Real.exp (Y i ω) / Z i)) :=
          Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hpt ω) (hμ ω)
      _ = (1 - ∑ i ∈ S, p i) * (∑ ω, μ ω) +
            ∑ i ∈ S, p i * ((∑ ω, μ ω * Real.exp (Y i ω)) / Z i) := by
          rw [Finset.sum_congr rfl fun ω _ => mul_add _ _ _, Finset.sum_add_distrib]
          congr 1
          · rw [← Finset.sum_mul]; ring
          · simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_div, Finset.mul_sum]
            exact Finset.sum_congr rfl fun ω _ => by ring
      _ = (1 - ∑ i ∈ S, p i) * 1 + ∑ i ∈ S, p i * 1 := by
          rw [hμ1]
          congr 1
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [div_self (hZpos i).ne']
      _ = 1 := by ring
  have hE_le : ∑ ω, μ ω * Real.exp (∑ i ∈ S, p i * Y i ω) ≤ ∏ i ∈ S, Z i ^ p i :=
    (div_le_one hPpos).1 hsum_le
  have hEpos := sum_mu_exp_pos hμ hμ1 (fun ω => ∑ i ∈ S, p i * Y i ω)
  calc Real.log (∑ ω, μ ω * Real.exp (∑ i ∈ S, p i * Y i ω))
      ≤ Real.log (∏ i ∈ S, Z i ^ p i) := Real.log_le_log hEpos hE_le
    _ = ∑ i ∈ S, Real.log (Z i ^ p i) :=
        Real.log_prod fun i _ => (Real.rpow_pos_of_pos (hZpos i) _).ne'
    _ = ∑ i ∈ S, p i * Real.log (Z i) :=
        Finset.sum_congr rfl fun i _ => Real.log_rpow (hZpos i) _

lemma fullBall_mono_aux {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {d : ℕ} {x : V} {l l' : ℕ}
    (h : SCCutsPre.FullBall G d x l) (hl : l' ≤ l) : SCCutsPre.FullBall G d x l' :=
  ⟨fun γ hγ hlen => h.1 γ hγ (hlen.trans hl),
    fun γ hγ γ' hγ' h1 h2 he => h.2 γ hγ γ' hγ' (h1.trans (by omega)) (h2.trans (by omega)) he⟩

lemma thetaDy_nonneg_aux {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (d : ℕ) (K : ℝ) (A : Finset V) : 0 ≤ SCTransport.thetaDy G d K A :=
  tsum_nonneg fun _ => by positivity

lemma V0_nonneg_aux {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (d : ℕ) {h : V → ℝ} (hh : ∀ x, 0 ≤ h x) (x : V) :
    0 ≤ SCTransport.V0 G d h x := by
  unfold SCTransport.V0 SCTransport.Sop
  refine le_min zero_le_one (Finset.sum_nonneg fun l _ => mul_nonneg (by positivity)
    (Finset.sum_nonneg fun y _ => mul_nonneg (SCPos0.greenLen_nonneg G d l x y) ?_))
  have := SCPos0.posE_nonneg G d y
  have : (0 : ℝ) ≤ (Fintype.card V : ℝ)⁻¹ := inv_nonneg.2 (Nat.cast_nonneg _)
  linarith [hh y]

lemma one_le_zL_aux {d : ℕ} (hd : 2 ≤ d) {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hdeg : ∀ v, G.degree v ≤ d + 1)
    (K : ℝ) {h : V → ℝ} (hh : ∀ x, 0 ≤ h x) (P : List V) : 1 ≤ zL G d K h P := by
  obtain ⟨_, _, _, HN⟩ := SCPathCount.n1a hd
  have e1 := (HN V G hdeg).1 P
  have e2 := thetaDy_nonneg_aux G d K (SCTransport.setA G P)
  have e3 : 0 ≤ ∑ v ∈ SCTransport.setA G P, SCTransport.V0 G d h v :=
    Finset.sum_nonneg fun v _ => V0_nonneg_aux G d hh v
  unfold zL; linarith

lemma charge_scale_bound {d : ℕ} (hd : 2 ≤ d) (B : ℕ) (K C₂ Ch c₀ : ℝ)
    (hK : 0 < K) (hC₂ : 0 ≤ C₂) (hCh : 0 ≤ Ch) (hc₀ : 0 < c₀) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        (∀ v, G.degree v ≤ d + 1) → ∀ h W : V → ℝ, (∀ x, 0 ≤ h x ∧ h x ≤ Ch) →
        (∀ x, ∑ y, greenFn G d x y * h y ≤ Ch) → (∀ x, 0 ≤ W x) →
        ∀ (P : List V) (ι : Type) [Fintype ι] [DecidableEq ι] (R : LgRows ι V),
          LgQ4 G d K C₂ c₀ B h W (SCTransport.setA G P) R → ∀ k : ℕ,
            ∑ i ∈ univ.filter (fun i => R.sc i = k), R.wt i ≤
              C * (d : ℝ) ^ ((2 : ℝ) ^ (k + 1) / c₀) * (zL G d K h P + ∑ x, W x) := by
  obtain ⟨Cl, hCl, Hl⟩ := SCTransport.sop_l1 hd
  obtain ⟨Cv, hCv, Hv⟩ := SCTransport.v_bundle hd Ch
  refine ⟨2 * C₂ * ((B : ℝ) + 1) * (1 + Cl), by positivity, ?_⟩
  intro V _ _ G _ hdeg h W hh hGh hW P ι _ _ R hQ k
  set A := SCTransport.setA G P
  set S := SCTransport.retSet G d K c₀ h W A k
  set D := (d : ℝ) ^ ((2 : ℝ) ^ (k + 1) / c₀)
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hd1 : 1 ≤ d := by omega
  have hD0 : 0 ≤ D := (Real.rpow_pos_of_pos hd0 _).le
  have hVb := (Hv V G hdeg h hh hGh W hW).1
  have hfib : ∑ i ∈ univ.filter (fun i => R.sc i = k), R.wt i =
      ∑ z, ∑ i ∈ univ.filter (fun i => R.org i = z ∧ R.sc i = k), R.wt i := by
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hk : R.sc i = k <;> simp [hk]
  have s1 : ∑ i ∈ univ.filter (fun i => R.sc i = k), R.wt i ≤
      C₂ * ∑ z, SCTransport.q4Maj G d c₀ B h W S k z := by
    rw [hfib, Finset.mul_sum]
    exact Finset.sum_le_sum fun z _ => hQ.2 k z
  have s2 : ∑ z, SCTransport.q4Maj G d c₀ B h W S k z ≤ 2 * ((B : ℝ) + 1) * (S.card : ℝ) := by
    have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    have hrow : ∀ x j, ∑ z, greenLen G d j x z ≤ 2 := fun x j =>
      SCClkRows.NP.rdn_term_rowsum_greenLen G d hd1 hdeg j x
    have hq : ∀ z, SCTransport.q4Maj G d c₀ B h W S k z ≤
        ((2 : ℝ) ^ k)⁻¹ * ∑ x ∈ S, ∑ j ∈ range (B * 2 ^ k + 1), greenLen G d j x z := by
      intro z; unfold SCTransport.q4Maj
      have hs : 0 ≤ ∑ x ∈ S, ∑ j ∈ range (B * 2 ^ k + 1), greenLen G d j x z :=
        Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun j _ => SCPos0.greenLen_nonneg G d j x z
      have hi : (if SCTransport.Vfun G d h W z ≤ (d : ℝ) ^ (-((2 : ℝ) ^ k) / (10 * c₀)) then
          (1 : ℝ) else 0) ≤ 1 := by split_ifs <;> norm_num
      have hinv : 0 ≤ ((2 : ℝ) ^ k)⁻¹ := inv_nonneg.2 h2k.le
      calc ((2 : ℝ) ^ k)⁻¹ * (if SCTransport.Vfun G d h W z ≤
              (d : ℝ) ^ (-((2 : ℝ) ^ k) / (10 * c₀)) then (1 : ℝ) else 0) *
            ∑ x ∈ S, ∑ j ∈ range (B * 2 ^ k + 1), greenLen G d j x z
          ≤ ((2 : ℝ) ^ k)⁻¹ * 1 * ∑ x ∈ S, ∑ j ∈ range (B * 2 ^ k + 1), greenLen G d j x z := by
            gcongr
        _ = _ := by ring
    calc ∑ z, SCTransport.q4Maj G d c₀ B h W S k z
        ≤ ∑ z, ((2 : ℝ) ^ k)⁻¹ * ∑ x ∈ S, ∑ j ∈ range (B * 2 ^ k + 1), greenLen G d j x z :=
          Finset.sum_le_sum fun z _ => hq z
      _ = ((2 : ℝ) ^ k)⁻¹ * ∑ x ∈ S, ∑ j ∈ range (B * 2 ^ k + 1), ∑ z, greenLen G d j x z := by
          rw [← Finset.mul_sum]; congr 1; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun x _ => Finset.sum_comm
      _ ≤ ((2 : ℝ) ^ k)⁻¹ * ∑ x ∈ S, ∑ j ∈ range (B * 2 ^ k + 1), (2 : ℝ) := by
          gcongr with x _ j _; exact hrow x j
      _ = ((2 : ℝ) ^ k)⁻¹ * ((S.card : ℝ) * (((B : ℝ) * 2 ^ k + 1) * 2)) := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
      _ ≤ 2 * ((B : ℝ) + 1) * (S.card : ℝ) := by
          have hc : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
          have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
          have h3 : ((2 : ℝ) ^ k)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1
          have e : ((2 : ℝ) ^ k)⁻¹ * ((S.card : ℝ) * (((B : ℝ) * 2 ^ k + 1) * 2)) =
              2 * (S.card : ℝ) * ((B : ℝ) + ((2 : ℝ) ^ k)⁻¹) := by field_simp
          rw [e]; nlinarith
  have s3 : (S.card : ℝ) ≤ D * ∑ x ∈ A, SCTransport.Vfun G d h W x := by
    have hsub : S ⊆ SCTransport.srcSet G d c₀ h W A k := Finset.sdiff_subset
    have hsubA : SCTransport.srcSet G d c₀ h W A k ⊆ A := Finset.filter_subset _ _
    calc (S.card : ℝ) ≤ (SCTransport.srcSet G d c₀ h W A k).card := by
          exact_mod_cast Finset.card_le_card hsub
      _ = ∑ _x ∈ SCTransport.srcSet G d c₀ h W A k, (1 : ℝ) := by simp
      _ ≤ ∑ x ∈ SCTransport.srcSet G d c₀ h W A k, D * SCTransport.Vfun G d h W x := by
          refine Finset.sum_le_sum fun x hx => ?_
          have hk : SCTransport.scIdx d c₀ (SCTransport.Vfun G d h W x) = k :=
            (Finset.mem_filter.1 hx).2
          have hsb := (SCTransport.scale_bounds hd hc₀ (hVb x).1 (hVb x).2.1).1
          rw [hk] at hsb
          have e : -(2 * (2 : ℝ) ^ k) / c₀ = -((2 : ℝ) ^ (k + 1) / c₀) := by rw [pow_succ]; ring
          rw [e, Real.rpow_neg hd0.le] at hsb
          have hp : 0 < D := Real.rpow_pos_of_pos hd0 _
          have := (inv_lt_iff_one_lt_mul₀' hp).1 hsb
          linarith
      _ ≤ ∑ x ∈ A, D * SCTransport.Vfun G d h W x :=
          Finset.sum_le_sum_of_subset_of_nonneg hsubA fun x _ _ => mul_nonneg hD0 (hVb x).1.le
      _ = D * ∑ x ∈ A, SCTransport.Vfun G d h W x := by rw [Finset.mul_sum]
  have s4 : ∑ x ∈ A, SCTransport.Vfun G d h W x ≤ zL G d K h P + Cl * ∑ x, W x := by
    have hSop := fun x => SCTransport.vb_Sop_nonneg G d hW x
    have e1 : ∑ x ∈ A, SCTransport.Vfun G d h W x ≤
        ∑ x ∈ A, SCTransport.V0 G d h x + ∑ x ∈ A, SCTransport.Sop G d W x := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun x _ => min_le_right _ _
    have e2 : ∑ x ∈ A, SCTransport.Sop G d W x ≤ ∑ x, SCTransport.Sop G d W x :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun x _ _ => hSop x
    have e3 := Hl V G hdeg W hW
    obtain ⟨_, _, _, HN⟩ := SCPathCount.n1a hd
    have e4 := (HN V G hdeg).1 P
    have e5 := thetaDy_nonneg_aux G d K A
    have e6 : ∑ x ∈ A, SCTransport.V0 G d h x ≤ zL G d K h P := by unfold zL; linarith
    linarith
  have hW0 : 0 ≤ ∑ x, W x := Finset.sum_nonneg fun x _ => hW x
  have hz : 1 ≤ zL G d K h P := one_le_zL_aux hd G hdeg K (fun x => (hh x).1) P
  have hB : (0 : ℝ) ≤ 2 * ((B : ℝ) + 1) := by positivity
  calc ∑ i ∈ univ.filter (fun i => R.sc i = k), R.wt i
      ≤ C₂ * (2 * ((B : ℝ) + 1) * (S.card : ℝ)) := s1.trans (mul_le_mul_of_nonneg_left s2 hC₂)
    _ ≤ C₂ * (2 * ((B : ℝ) + 1) * (D * (zL G d K h P + Cl * ∑ x, W x))) := by
        gcongr; exact s3.trans (mul_le_mul_of_nonneg_left s4 hD0)
    _ ≤ C₂ * (2 * ((B : ℝ) + 1) * (D * ((1 + Cl) * (zL G d K h P + ∑ x, W x)))) := by
        gcongr; nlinarith
    _ = 2 * C₂ * ((B : ℝ) + 1) * (1 + Cl) * D * (zL G d K h P + ∑ x, W x) := by ring

lemma geom_half_sum_le (S : Finset ℕ) : ∑ k ∈ S, ((1 / 2 : ℝ) ^ (k + 1)) ≤ 1 := by
  by_cases hS : S.Nonempty
  · set N := S.max' hS + 1
    have hsub : S ⊆ range N := fun k hk =>
      Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.le_max' S k hk))
    have hle : ∑ k ∈ S, ((1 / 2 : ℝ) ^ (k + 1)) ≤ ∑ k ∈ range N, ((1 / 2 : ℝ) ^ (k + 1)) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    have hval : ∀ n : ℕ, ∑ k ∈ range n, ((1 / 2 : ℝ) ^ (k + 1)) = 1 - (1 / 2 : ℝ) ^ n := by
      intro n
      induction n with
      | zero => simp
      | succ n ih => rw [Finset.sum_range_succ, ih]; ring
    rw [hval] at hle
    have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ N := by positivity
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty.1 hS]; simp

lemma geom_half_sum_le_two (S : Finset ℕ) : ∑ k ∈ S, ((1 / 2 : ℝ) ^ k) ≤ 2 := by
  have h := geom_half_sum_le S
  have e : ∑ k ∈ S, ((1 / 2 : ℝ) ^ (k + 1)) = (1 / 2 : ℝ) * ∑ k ∈ S, ((1 / 2 : ℝ) ^ k) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [pow_succ]; ring
  rw [e] at h; linarith

lemma exp_sub_one_le_mul_exp {x : ℝ} (hx : 0 ≤ x) : Real.exp x - 1 ≤ x * Real.exp x := by
  have h := Real.add_one_le_exp (-x)
  have hpos := Real.exp_pos x
  have hmul := mul_le_mul_of_nonneg_right h hpos.le
  rw [add_mul, one_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero] at hmul
  linarith

lemma log_two_le_one : Real.log 2 ≤ 1 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  have := Real.add_one_le_exp (1 : ℝ)
  linarith

lemma nat_le_two_pow (k : ℕ) : (k : ℝ) ≤ (2 : ℝ) ^ k := by
  have h : k ≤ 2 ^ k := Nat.le_of_lt (Nat.lt_two_pow_self)
  exact_mod_cast h

lemma exp_neg_nat_le_half_pow (k : ℕ) : Real.exp (-(k : ℝ)) ≤ (1 / 2 : ℝ) ^ k := by
  have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h1 : Real.exp (-1) ≤ (1 / 2 : ℝ) := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by norm_num) he
  have e : Real.exp (-(k : ℝ)) = (Real.exp (-1)) ^ k := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  rw [e]
  exact pow_le_pow_left₀ (Real.exp_pos _).le h1 k

/-! ## Section 2: Forward tree presentation and `[FWD-FLIP]` via `SCHeat.heat_H13_eps` -/

lemma getLastD_eq_getLast {α : Type*} : ∀ {l : List α} (hl : l ≠ []) (d : α),
    l.getLastD d = l.getLast hl
  | [x], _, _ => rfl
  | a :: b :: t, _, _ => by
      rw [List.getLastD_cons, getLastD_eq_getLast (List.cons_ne_nil b t) a]
      rfl

section FwdFlip

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ)

/-- Bijection of `Fin d` onto `(G.neighborFinset v).erase u` when its cardinality is `d`. -/
def nextVert (u v : V) (i : Fin d) : V :=
  if h : ((G.neighborFinset v).erase u).card = d then
    ((Fintype.equivFinOfCardEq ((Fintype.card_coe _).trans h)).symm i).1
  else v

lemma nextVert_mem {u v : V} (h : ((G.neighborFinset v).erase u).card = d) (i : Fin d) :
    nextVert G d u v i ∈ (G.neighborFinset v).erase u := by
  unfold nextVert; rw [dif_pos h]
  exact ((Fintype.equivFinOfCardEq ((Fintype.card_coe _).trans h)).symm i).2

lemma nextVert_inj {u v : V} (h : ((G.neighborFinset v).erase u).card = d) :
    Function.Injective (nextVert G d u v) := by
  intro i j hij
  unfold nextVert at hij
  rw [dif_pos h, dif_pos h] at hij
  exact (Fintype.equivFinOfCardEq ((Fintype.card_coe _).trans h)).symm.injective (Subtype.ext hij)

lemma nextVert_surj {u v : V} (h : ((G.neighborFinset v).erase u).card = d)
    {w : V} (hw : w ∈ (G.neighborFinset v).erase u) : ∃ i : Fin d, nextVert G d u v i = w := by
  set e := Fintype.equivFinOfCardEq ((Fintype.card_coe _).trans h)
  refine ⟨e ⟨w, hw⟩, ?_⟩
  unfold nextVert; rw [dif_pos h]
  exact congrArg Subtype.val (e.symm_apply_apply ⟨w, hw⟩)

lemma card_erase_neighbor {u v : V} (hadj : G.Adj u v) (hdeg : G.degree v = d + 1) :
    ((G.neighborFinset v).erase u).card = d := by
  have hm : u ∈ G.neighborFinset v := (SimpleGraph.mem_neighborFinset G v u).2 hadj.symm
  rw [Finset.card_erase_of_mem hm, SimpleGraph.card_neighborFinset_eq_degree, hdeg]; omega

/-- Endpoint pair `(prev, curr)` reached by following word `γ` from dart `u → v`. -/
def stepPair : V → V → List (Fin d) → V × V
  | u, v, [] => (u, v)
  | u, v, i :: rest => stepPair v (nextVert G d u v i) rest

/-- Vertex path from `v` (starting at `v`) along word `γ` with excluded predecessor `u`. -/
def vpath : V → V → List (Fin d) → List V
  | _, v, [] => [v]
  | u, v, i :: rest => v :: vpath v (nextVert G d u v i) rest

lemma stepPair_append (u v : V) (γ₁ γ₂ : List (Fin d)) :
    stepPair G d u v (γ₁ ++ γ₂) =
      stepPair G d (stepPair G d u v γ₁).1 (stepPair G d u v γ₁).2 γ₂ := by
  induction γ₁ generalizing u v with
  | nil => rfl
  | cons i rest ih => exact ih v (nextVert G d u v i)

lemma stepPair_snoc (u v : V) (γ : List (Fin d)) (i : Fin d) :
    stepPair G d u v (γ ++ [i]) =
      ((stepPair G d u v γ).2, nextVert G d (stepPair G d u v γ).1 (stepPair G d u v γ).2 i) := by
  rw [stepPair_append]; rfl

lemma vpath_length (u v : V) (γ : List (Fin d)) :
    (vpath G d u v γ).length = γ.length + 1 := by
  induction γ generalizing u v with
  | nil => rfl
  | cons i rest ih => simp [vpath, ih]

lemma vpath_head? (u v : V) (γ : List (Fin d)) :
    (vpath G d u v γ).head? = some v := by
  cases γ <;> rfl

lemma vpath_getLastD (u v : V) (γ : List (Fin d)) :
    (vpath G d u v γ).getLastD v = (stepPair G d u v γ).2 := by
  induction γ generalizing u v with
  | nil => rfl
  | cons i rest ih =>
    have hne : vpath G d v (nextVert G d u v i) rest ≠ [] := by cases rest <;> simp [vpath]
    simp only [vpath, stepPair, List.getLastD_cons]
    rw [getLastD_eq_getLast hne v, ← getLastD_eq_getLast hne (nextVert G d u v i), ih]

lemma vpath_snoc (u v : V) (γ : List (Fin d)) (i : Fin d) :
    vpath G d u v (γ ++ [i]) =
      vpath G d u v γ ++ [nextVert G d (stepPair G d u v γ).1 (stepPair G d u v γ).2 i] := by
  induction γ generalizing u v with
  | nil => rfl
  | cons j rest ih => simp [vpath, stepPair, ih]

lemma vpath_props {a z : V} {s : ℕ} (hadj : G.Adj a z)
    (hball : SCCutsPre.FullBall G d z s) :
    ∀ γ : List (Fin d), γ.length ≤ s →
      vpath G d a z γ ∈ Walks.pfrom G z ∧
      a ∉ vpath G d a z γ ∧
      G.Adj (stepPair G d a z γ).1 (stepPair G d a z γ).2 ∧
      (γ ≠ [] → (vpath G d a z γ).dropLast.getLastD z = (stepPair G d a z γ).1) := by
  intro γ
  refine List.reverseRecOn γ ?_ ?_
  · intro _
    refine ⟨mem_pfrom.2 ⟨rfl, List.nodup_singleton z, List.isChain_singleton z⟩,
      by simp [vpath, hadj.ne], hadj, fun h => absurd rfl h⟩
  · intro γ i ih hlen
    have hlen' : γ.length < s := by simp at hlen; omega
    obtain ⟨hp, ha, hprev_adj, hdrop⟩ := ih hlen'.le
    set u := (stepPair G d a z γ).1 with hu_def
    set v := (stepPair G d a z γ).2 with hv_def
    have hdeg : G.degree v = d + 1 := by
      rw [hv_def, ← vpath_getLastD G d a z γ]
      exact hball.1 _ hp (by rw [vpath_length]; omega)
    have hcard : ((G.neighborFinset v).erase u).card = d := card_erase_neighbor G d hprev_adj hdeg
    set w := nextVert G d u v i with hw_def
    have hw_mem : w ∈ (G.neighborFinset v).erase u := nextVert_mem G d hcard i
    have hw_ne_u : w ≠ u := (Finset.mem_erase.1 hw_mem).1
    have hvw : G.Adj v w := (SimpleGraph.mem_neighborFinset G v w).1 (Finset.mem_erase.1 hw_mem).2
    have hp_m := mem_pfrom.1 hp
    -- Show `w ∉ vpath G d a z γ`
    have hw_not_mem : w ∉ vpath G d a z γ := by
      intro hwm
      obtain ⟨A, B, hAB⟩ := List.append_of_mem hwm
      have hBne : B ≠ [] := by
        intro hB
        subst hB
        have hl : (vpath G d a z γ).getLastD z = w := by rw [hAB]; simp
        rw [vpath_getLastD, ← hv_def] at hl
        exact hvw.ne hl
      have hBl : B.getLast hBne = v := by
        have hl : (vpath G d a z γ).getLastD z = v := vpath_getLastD G d a z γ
        rw [hAB] at hl
        have hne_all : A ++ w :: B ≠ [] := by simp
        have h1 : (A ++ w :: B).getLastD z = (A ++ w :: B).getLast hne_all :=
          getLastD_eq_getLast hne_all z
        have h2 : (A ++ w :: B).getLast hne_all = B.getLast hBne := by
          simp [List.getLast_append_of_ne_nil, hBne]
        rw [h1, h2] at hl; exact hl
      have hvB : v ∈ B := by rw [← hBl]; exact List.getLast_mem hBne
      have hnd := hp_m.2.1
      rw [hAB] at hnd
      have hnd_eq : A ++ w :: B = (A ++ [w]) ++ B := by simp
      rw [hnd_eq] at hnd
      have hv_not_Aw : v ∉ A ++ [w] := fun h => (List.nodup_append.1 hnd).2.2 v h v hvB rfl
      have hAw_nd : (A ++ [w]).Nodup := (List.nodup_append.1 hnd).1
      have hq_nd : (A ++ [w, v]).Nodup := by
        rw [show A ++ [w, v] = (A ++ [w]) ++ [v] by simp]
        exact List.nodup_append.2 ⟨hAw_nd, List.nodup_singleton v, fun x hx y hy => by
          rw [List.mem_singleton.1 hy]; exact fun h => hv_not_Aw (h ▸ hx)⟩
      have hAw_ch : (A ++ [w]).IsChain G.Adj := by
        have hc := hp_m.2.2; rw [hAB, hnd_eq] at hc
        exact hc.prefix ⟨B, rfl⟩
      have hq_ch : (A ++ [w, v]).IsChain G.Adj := by
        rw [show A ++ [w, v] = (A ++ [w]) ++ [v] by simp]
        refine List.IsChain.append hAw_ch (List.isChain_singleton v) fun x hx y hy => ?_
        simp only [List.getLast?_concat, Option.mem_def, Option.some.injEq] at hx
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
        rw [← hx, ← hy]; exact hvw.symm
      have hq_head : (A ++ [w, v]).head? = some z := by
        have hh := hp_m.1; rw [hAB] at hh
        cases A with
        | nil => simpa using hh
        | cons a0 A' => simpa using hh
      have hq_p : A ++ [w, v] ∈ Walks.pfrom G z := mem_pfrom.2 ⟨hq_head, hq_nd, hq_ch⟩
      have hq_len : (A ++ [w, v]).length ≤ s + 1 := by
        have hpl : (vpath G d a z γ).length = γ.length + 1 := vpath_length G d a z γ
        rw [hAB] at hpl
        have hBpos : 1 ≤ B.length := List.length_pos_of_ne_nil hBne
        simp only [List.length_append, List.length_cons, List.length_nil] at hpl ⊢
        omega
      have hq_last : (A ++ [w, v]).getLastD z = (vpath G d a z γ).getLastD z := by
        rw [vpath_getLastD]
        have : (A ++ [w, v]).getLastD z = v := by
          rw [show A ++ [w, v] = (A ++ [w]) ++ [v] by simp, List.getLastD_concat]
        exact this
      have heq := hball.2 _ hq_p _ hp hq_len (by rw [vpath_length]; omega) hq_last
      rw [hAB] at heq
      have hB_eq : [v] = B := by
        have := List.append_cancel_left heq
        exact List.cons.inj this |>.2
      have hγne : γ ≠ [] := by
        intro h0; subst h0; simp [vpath] at hAB
        have := congrArg List.length hAB; rw [← hB_eq] at this; simp at this
      have hdl : (vpath G d a z γ).dropLast = A ++ [w] := by
        rw [hAB, ← hB_eq, show A ++ [w, v] = (A ++ [w]) ++ [v] by simp, List.dropLast_concat]
      have hwu : w = u := by
        have h1 := hdrop hγne
        rw [hdl, List.getLastD_concat] at h1
        exact h1
      exact hw_ne_u hwu
    -- Show `a ∉ vpath G d a z (γ ++ [i])`
    have hw_ne_a : w ≠ a := by
      intro hwa
      have hqa_nd : (vpath G d a z γ ++ [a]).Nodup :=
        List.nodup_append.2 ⟨hp_m.2.1, List.nodup_singleton a, fun x hx y hy => by
          rw [List.mem_singleton.1 hy]; exact fun h => ha (h ▸ hx)⟩
      have hqa_ch : (vpath G d a z γ ++ [a]).IsChain G.Adj := by
        refine List.IsChain.append hp_m.2.2 (List.isChain_singleton a) fun x hx y hy => ?_
        have hne : vpath G d a z γ ≠ [] := by cases γ <;> simp [vpath]
        have hx' : x = v := by
          rw [List.getLast?_eq_some_getLast hne, Option.mem_def, Option.some.injEq] at hx
          have hl := vpath_getLastD G d a z γ
          rw [getLastD_eq_getLast hne z] at hl
          exact hx.symm.trans hl
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
        rw [hx', ← hy, ← hwa]; exact hvw
      have hqa_head : (vpath G d a z γ ++ [a]).head? = some z := by
        have hne : vpath G d a z γ ≠ [] := by cases γ <;> simp [vpath]
        rw [List.head?_append_of_ne_nil _ hne]; exact hp_m.1
      have hqa_p : vpath G d a z γ ++ [a] ∈ Walks.pfrom G z := mem_pfrom.2 ⟨hqa_head, hqa_nd, hqa_ch⟩
      have hza_p : [z, a] ∈ Walks.pfrom G z :=
        mem_pfrom.2 ⟨rfl, by simp [hadj.symm.ne],
          List.isChain_cons_cons.2 ⟨hadj.symm, List.isChain_singleton a⟩⟩
      have heq := hball.2 _ hqa_p _ hza_p (by simp [vpath_length]; omega) (by simp; omega)
        (by rw [List.getLastD_concat]; rfl)
      have hlen1 := congrArg List.length heq
      simp only [List.length_append, List.length_cons, List.length_nil, vpath_length] at hlen1
      have hγ0 : γ = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hγ0
      exact hw_ne_u hwa
    -- Assemble the four conjuncts for `γ ++ [i]`
    have hp_snoc : vpath G d a z (γ ++ [i]) ∈ Walks.pfrom G z := by
      rw [vpath_snoc, ← hu_def, ← hv_def, ← hw_def]
      refine mem_pfrom.2 ⟨?_, ?_, ?_⟩
      · have hne : vpath G d a z γ ≠ [] := by cases γ <;> simp [vpath]
        rw [List.head?_append_of_ne_nil _ hne]; exact hp_m.1
      · exact List.nodup_append.2 ⟨hp_m.2.1, List.nodup_singleton w, fun x hx y hy => by
          rw [List.mem_singleton.1 hy]; exact fun h => hw_not_mem (h ▸ hx)⟩
      · refine List.IsChain.append hp_m.2.2 (List.isChain_singleton w) fun x hx y hy => ?_
        have hne : vpath G d a z γ ≠ [] := by cases γ <;> simp [vpath]
        have hx' : x = v := by
          rw [List.getLast?_eq_some_getLast hne, Option.mem_def, Option.some.injEq] at hx
          have hl := vpath_getLastD G d a z γ
          rw [getLastD_eq_getLast hne z] at hl
          exact hx.symm.trans hl
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
        rw [hx', ← hy]; exact hvw
    refine ⟨hp_snoc, ?_, ?_, ?_⟩
    · rw [vpath_snoc, ← hu_def, ← hv_def, ← hw_def]; simp [ha, hw_ne_a.symm]
    · rw [stepPair_snoc, ← hu_def, ← hv_def, ← hw_def]; exact hvw
    · intro _
      rw [vpath_snoc, List.dropLast_concat, vpath_getLastD, stepPair_snoc]

lemma vpath_inj_on_short {a z : V} {s : ℕ} (hadj : G.Adj a z)
    (hball : SCCutsPre.FullBall G d z s) :
    ∀ (γ γ' : List (Fin d)), γ.length ≤ s → γ'.length ≤ s →
      vpath G d a z γ = vpath G d a z γ' → γ = γ' := by
  intro γ
  refine List.reverseRecOn γ ?_ ?_
  · intro γ' _ _ h
    have := congrArg List.length h
    simp only [vpath_length, List.length_nil] at this
    exact (List.eq_nil_of_length_eq_zero (by omega)).symm
  · intro γ i ih γ' h1 h2 heq
    have hγ'_ne : γ' ≠ [] := by
      intro h0; subst h0
      have := congrArg List.length heq
      simp [vpath_length] at this
    obtain ⟨γ'₁, j, hγ'_eq⟩ : ∃ γ'₁ j, γ'₁ ++ [j] = γ' :=
      ⟨γ'.dropLast, γ'.getLast hγ'_ne, List.dropLast_append_getLast hγ'_ne⟩
    subst hγ'_eq
    rw [vpath_snoc, vpath_snoc] at heq
    have hpair := List.append_inj_left' heq (by simp)
    have hlast : nextVert G d (stepPair G d a z γ).1 (stepPair G d a z γ).2 i =
        nextVert G d (stepPair G d a z γ'₁).1 (stepPair G d a z γ'₁).2 j := by
      have := List.append_inj_right' heq (by simp)
      exact List.cons.inj this |>.1
    have hγeq : γ = γ'₁ := ih γ'₁ (by simp at h1; omega) (by simp at h2; omega) hpair
    subst hγeq
    have hpr := vpath_props G d hadj hball γ (by simp at h1; omega)
    have hdeg : G.degree (stepPair G d a z γ).2 = d + 1 := by
      rw [← vpath_getLastD G d a z γ]
      exact hball.1 _ hpr.1 (by rw [vpath_length]; simp at h1; omega)
    have hcard := card_erase_neighbor G d hpr.2.2.1 hdeg
    have hij := nextVert_inj G d hcard hlast
    rw [hij]

lemma lab_inj_on_short {a z : V} {s : ℕ} (hadj : G.Adj a z)
    (hball : SCCutsPre.FullBall G d z s) {γ γ' : List (Fin d)}
    (h1 : γ.length ≤ s) (h2 : γ'.length ≤ s)
    (heq : (stepPair G d a z γ).2 = (stepPair G d a z γ').2) : γ = γ' := by
  have p1 := (vpath_props G d hadj hball γ h1).1
  have p2 := (vpath_props G d hadj hball γ' h2).1
  have hl : (vpath G d a z γ).getLastD z = (vpath G d a z γ').getLastD z := by
    rw [vpath_getLastD, vpath_getLastD, heq]
  have hv := hball.2 _ p1 _ p2 (by rw [vpath_length]; omega) (by rw [vpath_length]; omega) hl
  exact vpath_inj_on_short G d hadj hball γ γ' h1 h2 hv

/-- All words over `Fin d` of length `k`. -/
def wordsLen (k : ℕ) : Finset (List (Fin d)) :=
  univ.image (List.ofFn : (Fin k → Fin d) → List (Fin d))

lemma mem_wordsLen {k : ℕ} {γ : List (Fin d)} : γ ∈ wordsLen d k ↔ γ.length = k := by
  unfold wordsLen
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨f, rfl⟩; simp
  · intro h
    refine ⟨fun i => γ.get (i.cast h.symm), ?_⟩
    apply List.ext_get (by simp [h])
    intro n h1 h2; simp

lemma card_wordsLen (k : ℕ) : (wordsLen d k).card = d ^ k := by
  unfold wordsLen
  rw [Finset.card_image_of_injective _ List.ofFn_injective, Finset.card_univ,
    Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]

lemma fwdPath_of_word {a z : V} {s : ℕ} (hadj : G.Adj a z)
    (hball : SCCutsPre.FullBall G d z s) {γ : List (Fin d)} (hlen : γ.length ≤ s) :
    a :: vpath G d a z γ ∈ fwdPaths G a z γ.length := by
  obtain ⟨hp, ha, -, -⟩ := vpath_props G d hadj hball γ hlen
  obtain ⟨hh, hnd, hch⟩ := mem_pfrom.1 hp
  unfold fwdPaths
  refine Finset.mem_filter.2 ⟨mem_pfrom.2 ⟨rfl, List.nodup_cons.2 ⟨ha, hnd⟩, ?_⟩, ?_, ?_⟩
  · cases hvp : vpath G d a z γ with
    | nil => simp [hvp] at hh
    | cons x rest =>
      rw [hvp] at hh hch
      simp only [List.head?_cons, Option.some.injEq] at hh
      subst hh
      exact List.isChain_cons_cons.2 ⟨hadj, hch⟩
  · simp [vpath_length]
  · cases hvp : vpath G d a z γ with
    | nil => simp [hvp] at hh
    | cons x rest =>
      rw [hvp] at hh
      simp only [List.head?_cons, Option.some.injEq] at hh
      subst hh; rfl

lemma word_of_fwdPath {a z : V} {s : ℕ} (hadj : G.Adj a z)
    (hball : SCCutsPre.FullBall G d z s) :
    ∀ k ≤ s, ∀ p ∈ fwdPaths G a z k,
      ∃ γ : List (Fin d), γ.length = k ∧ a :: vpath G d a z γ = p := by
  intro k
  induction k with
  | zero =>
    intro _ p hp
    obtain ⟨hp', hlen, h1⟩ := Finset.mem_filter.1 hp
    obtain ⟨h0, -, -⟩ := mem_pfrom.1 hp'
    rcases p with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, rest⟩⟩⟩
    · simp at hlen
    · simp at hlen
    · simp only [List.head?_cons, Option.some.injEq] at h0
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at h1
      subst h0; subst h1
      exact ⟨[], rfl, rfl⟩
    · simp at hlen
  | succ k ih =>
    intro hk p hp
    obtain ⟨hp', hlen, h1⟩ := Finset.mem_filter.1 hp
    obtain ⟨h0, hnd, hch⟩ := mem_pfrom.1 hp'
    have hp_ne : p ≠ [] := by intro h; rw [h] at hlen; simp at hlen
    set p' := p.dropLast
    set w := p.getLast hp_ne
    have hsplit : p' ++ [w] = p := List.dropLast_append_getLast hp_ne
    have hp'_len : p'.length = k + 2 := by rw [List.length_dropLast]; omega
    have hp'_ne : p' ≠ [] := by intro h; rw [h] at hp'_len; simp at hp'_len
    have hp'_p : p' ∈ Walks.pfrom G a := by
      refine mem_pfrom.2 ⟨?_, ?_, ?_⟩
      · rw [← hsplit, List.head?_append_of_ne_nil _ hp'_ne] at h0; exact h0
      · rw [← hsplit] at hnd; exact (List.nodup_append.1 hnd).1
      · rw [← hsplit] at hch; exact hch.prefix ⟨[w], rfl⟩
    have hp'_1 : p'[1]? = some z := by
      rw [← hsplit, List.getElem?_append_left (by omega)] at h1; exact h1
    have hp'_fwd : p' ∈ fwdPaths G a z k := Finset.mem_filter.2 ⟨hp'_p, hp'_len, hp'_1⟩
    obtain ⟨γ, hγlen, hγeq⟩ := ih (by omega) p' hp'_fwd
    have hpr := vpath_props G d hadj hball γ (by omega)
    set u := (stepPair G d a z γ).1 with hu_def
    set v := (stepPair G d a z γ).2 with hv_def
    have hdeg : G.degree v = d + 1 := by
      rw [hv_def, ← vpath_getLastD G d a z γ]
      exact hball.1 _ hpr.1 (by rw [vpath_length]; omega)
    have hcard := card_erase_neighbor G d hpr.2.2.1 hdeg
    have hvw : G.Adj v w := by
      rw [← hsplit] at hch
      have hlast_p' : p'.getLast? = some v := by
        rw [← hγeq]
        have hne : vpath G d a z γ ≠ [] := by cases γ <;> simp [vpath]
        rw [List.getLast?_cons_of_ne_nil hne, List.getLast?_eq_some_getLast hne]
        congr 1
        have hl := vpath_getLastD G d a z γ
        rw [getLastD_eq_getLast hne z] at hl
        exact hl
      exact List.isChain_append.1 hch |>.2.2 v hlast_p' w (by simp)
    have hu_mem : u ∈ p' := by
      rw [← hγeq]
      by_cases hγ0 : γ = []
      · subst hγ0; simp [u, stepPair]
      · have hne_dl : (vpath G d a z γ).dropLast ≠ [] := by
          have : 2 ≤ (vpath G d a z γ).length := by
            rw [vpath_length]; have := List.length_pos_of_ne_nil hγ0; omega
          have : 0 < (vpath G d a z γ).dropLast.length := by rw [List.length_dropLast]; omega
          exact List.ne_nil_of_length_pos this
        have h1 := hpr.2.2.2 hγ0
        rw [getLastD_eq_getLast hne_dl z] at h1
        have h2 : u ∈ (vpath G d a z γ).dropLast := by
          rw [← h1]; exact List.getLast_mem hne_dl
        exact List.mem_cons_of_mem a (List.dropLast_subset _ h2)
    have hw_ne_u : w ≠ u := by
      rw [← hsplit] at hnd
      intro hwu
      exact (List.nodup_append.1 hnd).2.2 u hu_mem w (List.mem_singleton_self w) hwu.symm
    have hw_mem : w ∈ (G.neighborFinset v).erase u :=
      Finset.mem_erase.2 ⟨hw_ne_u, (SimpleGraph.mem_neighborFinset G v w).2 hvw⟩
    obtain ⟨i, hi⟩ := nextVert_surj G d hcard hw_mem
    refine ⟨γ ++ [i], by simp [hγlen], ?_⟩
    rw [vpath_snoc, ← List.cons_append, hγeq, hi, hsplit]

lemma fwdLeaves_eq_image {a z : V} {s : ℕ} (hadj : G.Adj a z)
    (hball : SCCutsPre.FullBall G d z s) :
    fwdLeaves G a z s = (wordsLen d s).image (fun γ => (stepPair G d a z γ).2) := by
  ext y
  simp only [fwdLeaves, Finset.mem_image]
  constructor
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨γ, hlen, rfl⟩ := word_of_fwdPath G d hadj hball s le_rfl p hp
    refine ⟨γ, (mem_wordsLen d).2 hlen, ?_⟩
    have hne : vpath G d a z γ ≠ [] := by cases γ <;> simp [vpath]
    rw [List.getLastD_cons, ← vpath_getLastD G d a z γ, getLastD_eq_getLast hne a,
      getLastD_eq_getLast hne z]
  · rintro ⟨γ, hγ, rfl⟩
    have hlen := (mem_wordsLen d).1 hγ
    refine ⟨a :: vpath G d a z γ, ?_, ?_⟩
    · rw [← hlen]; exact fwdPath_of_word G d hadj hball (by omega)
    · have hne : vpath G d a z γ ≠ [] := by cases γ <;> simp [vpath]
      rw [List.getLastD_cons, ← vpath_getLastD G d a z γ, getLastD_eq_getLast hne a,
        getLastD_eq_getLast hne z]

lemma card_fwdLeaves {a z : V} {s : ℕ} (hadj : G.Adj a z)
    (hball : SCCutsPre.FullBall G d z s) :
    (fwdLeaves G a z s).card = d ^ s := by
  rw [fwdLeaves_eq_image G d hadj hball, Finset.card_image_of_injOn, card_wordsLen]
  intro γ₁ h₁ γ₂ h₂ heq
  exact lab_inj_on_short G d hadj hball ((mem_wordsLen d).1 h₁).le ((mem_wordsLen d).1 h₂).le heq

lemma sum_leafL_eq_one {ι : Type} [Fintype ι] [DecidableEq ι] (hd : 2 ≤ d)
    (R : LgRows ι V) (sD : ℕ → ℕ) {i : ι}
    (hadj : G.Adj (R.tl i) (R.hd i))
    (hball : SCCutsPre.FullBall G d (R.hd i) (sD (R.sc i))) :
    ∑ y, leafL G d R sD i y = 1 := by
  unfold leafL
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
    Finset.sum_const, nsmul_eq_mul, card_fwdLeaves G d hadj hball]
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  rw [Nat.cast_pow, inv_pow, mul_inv_cancel₀ (pow_ne_zero _ hd0)]

/-- All words of length `< s` (interior of the full forward `PinTree`). -/
def wordsLt (s : ℕ) : Finset (List (Fin d)) :=
  (range s).biUnion (wordsLen d)

lemma mem_wordsLt {s : ℕ} {γ : List (Fin d)} : γ ∈ wordsLt d s ↔ γ.length < s := by
  unfold wordsLt
  simp [mem_wordsLen]

/-- On `FullBall G d z s` (`s ≥ 1`), the forward `PinTree` prediction equals `fwdOcc`. -/
lemma predObs_eq_fwdOcc (hd : 2 ≤ d) {a z : V} {s : ℕ} (hs : 1 ≤ s) (hadj : G.Adj a z)
    (hball : SCCutsPre.FullBall G d z s) (τ : V → Bool) :
    SCHeat.predObs (wordsLt d s) (wordsLen d s) (fun γ => (stepPair G d a z γ).2)
      (fun _ => lamc d) τ 1 (fun _ => 0) = fwdOcc G d τ s a z := by
  set S := wordsLt d s
  set P := wordsLen d s
  set lab : List (Fin d) → V := fun γ => (stepPair G d a z γ).2
  set T := SCHeat.pinS S P lab τ
  have hl0 : ∀ v ∈ T, 0 ≤ lamc d := fun _ _ => (lamc_pos hd).le
  have hmain : ∀ n : ℕ, 1 ≤ n → ∀ γ : List (Fin d), γ.length + n = s →
      SCHeat.occMsg T (fun _ => lamc d) γ =
        fwdOcc G d τ n (stepPair G d a z γ).1 (stepPair G d a z γ).2 := by
    intro n
    induction n with
    | zero => intro h0; omega
    | succ m ih =>
      intro _ γ hlen
      set u := (stepPair G d a z γ).1 with hu_def
      set v := (stepPair G d a z γ).2 with hv_def
      have hpr := vpath_props G d hadj hball γ (by omega)
      have hdeg : G.degree v = d + 1 := by
        rw [hv_def, ← vpath_getLastD G d a z γ]
        exact hball.1 _ hpr.1 (by rw [vpath_length]; omega)
      have hcard : ((G.neighborFinset v).erase u).card = d :=
        card_erase_neighbor G d hpr.2.2.1 hdeg
      have hγS : γ ∈ S := (mem_wordsLt d).2 (by omega)
      rw [SCHeat.tree_rec T (fun _ => lamc d) hl0 γ]
      cases m with
      | zero =>
        -- `γ.length = s - 1`, so children `γ ++ [i]` are pins in `P`
        have hchild_not_T : ∀ i : Fin d, γ ++ [i] ∉ T := by
          intro i hi
          have h1 : γ ++ [i] ∈ S := (Finset.mem_filter.1 hi).1
          have h2 := (mem_wordsLt d).1 h1
          simp at h2; omega
        have hchild_zero : ∀ i : Fin d, SCHeat.occMsg T (fun _ => lamc d) (γ ++ [i]) = 0 := by
          intro i
          rw [SCHeat.tree_rec T (fun _ => lamc d) hl0 (γ ++ [i]), if_neg (hchild_not_T i)]
        have hT_iff : γ ∈ T ↔ ∀ i : Fin d, τ (nextVert G d u v i) = false := by
          simp only [T, SCHeat.pinS, Finset.mem_filter, hγS, true_and]
          constructor
          · intro h i
            have hiP : γ ++ [i] ∈ P := (mem_wordsLen d).2 (by simp; omega)
            have hdl : (γ ++ [i]).dropLast = γ := by simp
            have := h (γ ++ [i]) hiP hdl
            simpa [lab, stepPair_snoc, u, v] using this
          · intro h δ hδP hdl
            have hδlen := (mem_wordsLen d).1 hδP
            have hδne : δ ≠ [] := by intro h0; rw [h0] at hδlen; simp at hδlen; omega
            have hδeq : δ.dropLast ++ [δ.getLast hδne] = δ := List.dropLast_append_getLast hδne
            rw [← hδeq, hdl]
            simpa [lab, stepPair_snoc, u, v] using h (δ.getLast hδne)
        by_cases hall : ∀ i : Fin d, τ (nextVert G d u v i) = false
        · rw [if_pos (hT_iff.2 hall)]
          have hprod : ∏ w ∈ (G.neighborFinset v).erase u, (1 - spinR τ w) = 1 := by
            refine Finset.prod_eq_one fun w hw => ?_
            obtain ⟨i, rfl⟩ := nextVert_surj G d hcard hw
            simp [spinR, hall i]
          simp [SCRP.parOcc, hchild_zero, fwdOcc, hprod]
        · rw [if_neg (fun h => hall (hT_iff.1 h))]
          push Not at hall
          obtain ⟨i₀, hi₀⟩ := hall
          have htrue : τ (nextVert G d u v i₀) = true := by
            cases h : τ (nextVert G d u v i₀)
            · exact absurd h hi₀
            · rfl
          have hprod : ∏ w ∈ (G.neighborFinset v).erase u, (1 - spinR τ w) = 0 :=
            Finset.prod_eq_zero (nextVert_mem G d hcard i₀) (by simp [spinR, htrue])
          simp [fwdOcc, hprod]
      | succ m' =>
        -- `γ.length + m' + 2 = s`, so no pin has `dropLast = γ`, hence `γ ∈ T`
        have hγT : γ ∈ T := by
          refine Finset.mem_filter.2 ⟨hγS, fun δ hδP hdl => ?_⟩
          have hδlen := (mem_wordsLen d).1 hδP
          have := congrArg List.length hdl
          rw [List.length_dropLast, hδlen] at this
          omega
        rw [if_pos hγT]
        have hih : ∀ i : Fin d, SCHeat.occMsg T (fun _ => lamc d) (γ ++ [i]) =
            fwdOcc G d τ (m' + 1) v (nextVert G d u v i) := by
          intro i
          have h1 := ih (by omega) (γ ++ [i]) (by simp; omega)
          simpa [stepPair_snoc, u, v] using h1
        have hprod : ∏ i : Fin d, (1 - SCHeat.occMsg T (fun _ => lamc d) (γ ++ [i])) =
            ∏ w ∈ (G.neighborFinset v).erase u, (1 - fwdOcc G d τ (m' + 1) v w) := by
          refine Finset.prod_bij (fun i _ => nextVert G d u v i)
            (fun i _ => nextVert_mem G d hcard i)
            (fun i _ j _ hij => nextVert_inj G d hcard hij)
            (fun w hw => by obtain ⟨i, hi⟩ := nextVert_surj G d hcard hw; exact ⟨i, mem_univ i, hi⟩)
            (fun i _ => by rw [hih i])
        simp only [SCRP.parOcc, fwdOcc, hprod]
  have h1 := hmain s hs [] (by simp)
  unfold SCHeat.predObs
  rw [SCHeat.hcE_linObs]
  simp only [one_mul, zero_mul, Finset.sum_const_zero, add_zero, ← SCHeat.occMsg_nil]
  simpa [stepPair] using h1

/-- Masking a set `D` of spins to `false`. -/
def maskD (D : Finset V) (σ : V → Bool) : V → Bool :=
  fun y => if y ∈ D then false else σ y

lemma maskD_flip_mem {D : Finset V} {σ : V → Bool} {y : V} (hy : y ∈ D) :
    maskD D (SCProb.flipAt σ y) = maskD D σ := by
  funext x
  unfold maskD SCProb.flipAt
  by_cases hxy : x = y
  · subst hxy; simp [hy]
  · simp [hxy]

lemma maskD_flip_not_mem {D : Finset V} {σ : V → Bool} {y : V} (hy : y ∉ D) :
    maskD D (SCProb.flipAt σ y) = SCProb.flipAt (maskD D σ) y := by
  funext x
  unfold maskD SCProb.flipAt
  by_cases hxy : x = y
  · subst hxy; simp [hy]
  · simp [hxy]

lemma fwdOcc_flip_le {ε C : ℝ} {a z : V} {s : ℕ}
    (hflip : ∀ (σ : V → Bool) (y : V),
      |fwdOcc G d (Function.update σ y true) s a z -
          fwdOcc G d (Function.update σ y false) s a z| ≤
        if y ∈ fwdLeaves G a z s then C * (d : ℝ) ^ (-(1 - ε) * (s : ℝ)) else 0)
    (σ : V → Bool) (y : V) :
    |fwdOcc G d σ s a z - fwdOcc G d (SCProb.flipAt σ y) s a z| ≤
      if y ∈ fwdLeaves G a z s then C * (d : ℝ) ^ (-(1 - ε) * (s : ℝ)) else 0 := by
  have heq_f : SCProb.flipAt σ y = Function.update σ y (!σ y) := by
    funext x; unfold SCProb.flipAt Function.update; split_ifs <;> simp_all
  rw [heq_f]
  cases hσy : σ y
  · have h1 : σ = Function.update σ y false := by
      funext x; by_cases h : x = y <;> simp [Function.update, h, hσy]
    simp only [Bool.not_false]
    rw [abs_sub_comm]
    calc |fwdOcc G d (Function.update σ y true) s a z - fwdOcc G d σ s a z|
        = |fwdOcc G d (Function.update σ y true) s a z -
            fwdOcc G d (Function.update σ y false) s a z| := by rw [← h1]
      _ ≤ _ := hflip σ y
  · have h1 : σ = Function.update σ y true := by
      funext x; by_cases h : x = y <;> simp [Function.update, h, hσy]
    simp only [Bool.not_true]
    calc |fwdOcc G d σ s a z - fwdOcc G d (Function.update σ y false) s a z|
        = |fwdOcc G d (Function.update σ y true) s a z -
            fwdOcc G d (Function.update σ y false) s a z| := by rw [← h1]
      _ ≤ _ := hflip σ y

/-- Telescoping: masking spins in `D` to `false` changes `fwdOcc` by at most the sum of leaf flips. -/
lemma fwdOcc_mask_diff_le {ε C : ℝ} {a z : V} {s : ℕ}
    (hflip : ∀ (σ : V → Bool) (y : V),
      |fwdOcc G d (Function.update σ y true) s a z -
          fwdOcc G d (Function.update σ y false) s a z| ≤
        if y ∈ fwdLeaves G a z s then C * (d : ℝ) ^ (-(1 - ε) * (s : ℝ)) else 0)
    (D : Finset V) (σ : V → Bool) :
    |fwdOcc G d σ s a z - fwdOcc G d (maskD D σ) s a z| ≤
      ∑ y ∈ D, if y ∈ fwdLeaves G a z s then C * (d : ℝ) ^ (-(1 - ε) * (s : ℝ)) else 0 := by
  classical
  induction D using Finset.induction_on with
  | empty =>
    have : maskD ∅ σ = σ := by funext x; simp [maskD]
    rw [this]; simp
  | insert y D' hy ih =>
    rw [Finset.sum_insert hy]
    have hstep : maskD (insert y D') σ = Function.update (maskD D' σ) y false := by
      funext x; unfold maskD Function.update
      by_cases hxy : x = y
      · subst hxy; simp
      · simp [hxy]
    have hdiff : |fwdOcc G d (maskD D' σ) s a z - fwdOcc G d (maskD (insert y D') σ) s a z| ≤
        if y ∈ fwdLeaves G a z s then C * (d : ℝ) ^ (-(1 - ε) * (s : ℝ)) else 0 := by
      rw [hstep]
      cases hval : maskD D' σ y
      · have : Function.update (maskD D' σ) y false = maskD D' σ := by
          funext x; by_cases h : x = y <;> simp [Function.update, h, hval]
        rw [this, sub_self, abs_zero]
        split_ifs
        · exact le_trans (abs_nonneg _) (by simpa [if_pos ‹_›] using hflip σ y)
        · exact le_rfl
      · have h1 : maskD D' σ = Function.update (maskD D' σ) y true := by
          funext x; by_cases h : x = y <;> simp [Function.update, h, hval]
        calc |fwdOcc G d (maskD D' σ) s a z -
              fwdOcc G d (Function.update (maskD D' σ) y false) s a z|
            = |fwdOcc G d (Function.update (maskD D' σ) y true) s a z -
                fwdOcc G d (Function.update (maskD D' σ) y false) s a z| := by rw [← h1]
          _ ≤ _ := hflip (maskD D' σ) y
    calc |fwdOcc G d σ s a z - fwdOcc G d (maskD (insert y D') σ) s a z|
        ≤ |fwdOcc G d σ s a z - fwdOcc G d (maskD D' σ) s a z| +
            |fwdOcc G d (maskD D' σ) s a z - fwdOcc G d (maskD (insert y D') σ) s a z| :=
          abs_sub_le _ _ _
      _ ≤ (∑ x ∈ D', if x ∈ fwdLeaves G a z s then C * (d : ℝ) ^ (-(1 - ε) * (s : ℝ)) else 0) +
            (if y ∈ fwdLeaves G a z s then C * (d : ℝ) ^ (-(1 - ε) * (s : ℝ)) else 0) :=
          add_le_add ih hdiff
      _ = _ := add_comm _ _

end FwdFlip

/-- **[FWD-FLIP]**: deterministic leaf flip bound for `fwdOcc` on a full tree ball. -/
theorem fwd_flip_bound {d : ℕ} (hd : 2 ≤ d) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 1 ≤ C ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        (∀ v, G.degree v ≤ d + 1) → ∀ (a z : V) (s : ℕ), G.Adj a z →
          SCCutsPre.FullBall G d z s → ∀ (σ : V → Bool) (y : V),
            |fwdOcc G d (Function.update σ y true) s a z -
                fwdOcc G d (Function.update σ y false) s a z| ≤
              if y ∈ fwdLeaves G a z s then C * (d : ℝ) ^ (-(1 - ε) * (s : ℝ)) else 0 := by
  intro ε hε
  obtain ⟨C₀, hC₀, h13⟩ := SCHeat.heat_H13_eps hd (lamc_pos hd) 1 le_rfl 1 ε hε
  refine ⟨max C₀ 1, le_max_right _ _, fun V _ _ G _ hdeg a z s hadj hball σ y => ?_⟩
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · have hleaf : y ∈ fwdLeaves G a z 0 ↔ y = z := by
      rw [fwdLeaves_eq_image G d hadj hball]
      simp only [Finset.mem_image, mem_wordsLen, List.length_eq_zero_iff]
      constructor
      · rintro ⟨_, rfl, rfl⟩; rfl
      · rintro rfl; exact ⟨[], rfl, rfl⟩
    by_cases hyz : y = z
    · subst hyz
      rw [if_pos (hleaf.2 rfl)]
      simp only [fwdOcc, spinR, Function.update_self, ↓reduceIte, Bool.false_eq_true, sub_zero,
        abs_one, Nat.cast_zero, mul_zero, Real.rpow_zero, mul_one]
      exact le_max_right _ _
    · rw [if_neg (fun h => hyz (hleaf.1 h))]
      simp [fwdOcc, spinR, Function.update_of_ne (Ne.symm hyz)]
  · set S := wordsLt d s
    set P := wordsLen d s
    set lab : List (Fin d) → V := fun γ => (stepPair G d a z γ).2
    have hPT : SCHeat.PinTree d (lamc d) S P (fun _ => lamc d) := {
      root_mem := (mem_wordsLt d).2 hs
      card_le := by simp
      disj := Finset.disjoint_left.2 fun γ hS hP => by
        have h1 := (mem_wordsLt d).1 hS; have h2 := (mem_wordsLen d).1 hP; omega
      pin_par := fun γ hγ => by
        have hlen := (mem_wordsLen d).1 hγ
        refine ⟨by intro h; rw [h] at hlen; simp at hlen; omega,
          (mem_wordsLt d).2 (by rw [List.length_dropLast, hlen]; omega)⟩
      branch := fun _ _ => (Finset.card_le_univ _).trans (by simp)
      lam_lo := fun _ _ => le_rfl
      lam_hi := fun _ _ => le_rfl }
    have hbal : SCHeat.IsBalanced 1 S P := by
      intro v _ γ hγ γ' hγ' _ _
      rw [(mem_wordsLen d).1 hγ, (mem_wordsLen d).1 hγ', one_mul]
    have hmult : SCHeat.MultBound 1 P lab := by
      intro w
      refine Finset.card_le_one.2 fun γ₁ h₁ γ₂ h₂ => ?_
      have h1 := Finset.mem_filter.1 h₁
      have h2 := Finset.mem_filter.1 h₂
      exact lab_inj_on_short G d hadj hball ((mem_wordsLen d).1 h1.1).le
        ((mem_wordsLen d).1 h2.1).le (h1.2.trans h2.2.symm)
    have hcrit : SCHeat.IsCritReg d S P (fun _ => lamc d) := by
      refine ⟨fun _ _ _ => rfl, fun v hv => ?_⟩
      have hvlen := (mem_wordsLt d).1 hv
      have hall : univ.filter (fun i : Fin d => v ++ [i] ∈ S ∪ P) = univ := by
        ext i
        simp only [S, P, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, Finset.mem_union,
          mem_wordsLt, mem_wordsLen, List.length_append, List.length_singleton]
        omega
      rw [hall]; simp
    have hbound := h13 (Fin d) V S P lab (fun _ => lamc d) hPT hbal hmult hcrit 1 (fun _ => 0)
      (by simp) σ y
    rw [predObs_eq_fwdOcc G d hd hs hadj hball, predObs_eq_fwdOcc G d hd hs hadj hball] at hbound
    refine hbound.trans ?_
    by_cases hy : y ∈ fwdLeaves G a z s
    · rw [if_pos hy]
      have hcard1 : (P.filter (fun γ => lab γ = y)).card ≤ 1 := hmult y
      have hle : ∑ γ ∈ P.filter (fun γ => lab γ = y), C₀ * (d : ℝ) ^ (-(1 - ε) * γ.length) ≤
          ∑ _γ ∈ P.filter (fun γ => lab γ = y), max C₀ 1 * (d : ℝ) ^ (-(1 - ε) * (s : ℝ)) := by
        refine Finset.sum_le_sum fun γ hγ => ?_
        rw [(mem_wordsLen d).1 (Finset.mem_filter.1 hγ).1]
        exact mul_le_mul_of_nonneg_right (le_max_left _ _)
          (Real.rpow_nonneg (Nat.cast_nonneg d) _)
      refine hle.trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      have hcard1' : ((P.filter (fun γ => lab γ = y)).card : ℝ) ≤ 1 := by exact_mod_cast hcard1
      have hnn : 0 ≤ max C₀ 1 * (d : ℝ) ^ (-(1 - ε) * (s : ℝ)) :=
        mul_nonneg (le_max_of_le_right zero_le_one) (Real.rpow_nonneg (Nat.cast_nonneg d) _)
      nlinarith
    · rw [if_neg hy]
      have hemp : P.filter (fun γ => lab γ = y) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro γ hγ hlab
        apply hy
        rw [fwdLeaves_eq_image G d hadj hball]
        exact Finset.mem_image.2 ⟨γ, hγ, hlab⟩
      rw [hemp, Finset.sum_empty]

/-! ## Section 3: Independent Bernoulli selection on `I_out.powerset` -/

section BernSel

variable {ι : Type*} [DecidableEq ι]

/-- Product Bernoulli probability of selecting subset `T ⊆ U` with probabilities `w`. -/
def bernP (U : Finset ι) (w : ι → ℝ) (T : Finset ι) : ℝ :=
  (∏ i ∈ T, w i) * (∏ i ∈ U \ T, (1 - w i))

lemma bernP_nonneg {U : Finset ι} {w : ι → ℝ} (hw : ∀ i ∈ U, 0 ≤ w i ∧ w i ≤ 1)
    {T : Finset ι} (hT : T ⊆ U) : 0 ≤ bernP U w T := by
  unfold bernP
  exact mul_nonneg
    (Finset.prod_nonneg fun i hi => (hw i (hT hi)).1)
    (Finset.prod_nonneg fun i hi => by linarith [(hw i (Finset.sdiff_subset hi)).2])

/-- Product identity: `∑_{T ⊆ U} bernP U w T * (∏_{i ∈ T} f i) = ∏_{i ∈ U} (w i * f i + (1 - w i))`. -/
lemma bernP_sum_prod (U : Finset ι) (w f : ι → ℝ) :
    ∑ T ∈ U.powerset, bernP U w T * (∏ i ∈ T, f i) =
      ∏ i ∈ U, (w i * f i + (1 - w i)) := by
  rw [Finset.prod_add]
  refine Finset.sum_congr rfl fun T _ => ?_
  unfold bernP
  rw [Finset.prod_mul_distrib]; ring

lemma bernP_sum_one (U : Finset ι) (w : ι → ℝ) :
    ∑ T ∈ U.powerset, bernP U w T = 1 := by
  have h := bernP_sum_prod U w (fun _ => 1)
  simp only [Finset.prod_const_one, mul_one, add_sub_cancel] at h
  exact h

/-- Conditioning `bernP` on `i₀ ∈ T` (`T = insert i₀ T'`, `T' ⊆ U.erase i₀`). -/
lemma bernP_insert {U : Finset ι} {w : ι → ℝ} {i₀ : ι} (hi₀ : i₀ ∈ U)
    {T' : Finset ι} (hT' : T' ⊆ U.erase i₀) :
    bernP U w (insert i₀ T') = w i₀ * bernP (U.erase i₀) w T' := by
  have hnot : i₀ ∉ T' := fun h => (Finset.mem_erase.1 (hT' h)).1 rfl
  have hsdiff : U \ insert i₀ T' = U.erase i₀ \ T' := by
    ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]; tauto
  unfold bernP
  rw [Finset.prod_insert hnot, hsdiff]; ring

lemma sum_powerset_mem (U : Finset ι) {i₀ : ι} (hi₀ : i₀ ∈ U) (g : Finset ι → ℝ) :
    ∑ T ∈ U.powerset.filter (fun T => i₀ ∈ T), g T =
      ∑ T' ∈ (U.erase i₀).powerset, g (insert i₀ T') := by
  refine Finset.sum_bij (fun T _ => T.erase i₀) ?_ ?_ ?_ ?_
  · intro T hT
    obtain ⟨hTU, hmem⟩ := Finset.mem_filter.1 hT
    exact Finset.mem_powerset.2 (Finset.erase_subset_erase i₀ (Finset.mem_powerset.1 hTU))
  · intro T₁ h₁ T₂ h₂ heq
    have hm1 := (Finset.mem_filter.1 h₁).2
    have hm2 := (Finset.mem_filter.1 h₂).2
    rw [← Finset.insert_erase hm1, ← Finset.insert_erase hm2, heq]
  · intro T' hT'
    have hsub := Finset.mem_powerset.1 hT'
    have hnot : i₀ ∉ T' := fun h => (Finset.mem_erase.1 (hsub h)).1 rfl
    refine ⟨insert i₀ T', Finset.mem_filter.2 ⟨Finset.mem_powerset.2
      (Finset.insert_subset_iff.2 ⟨hi₀, hsub.trans (Finset.erase_subset _ _)⟩),
      Finset.mem_insert_self _ _⟩, Finset.erase_insert hnot⟩
  · intro T hT
    rw [Finset.insert_erase (Finset.mem_filter.1 hT).2]

/-- MGF of `|(T ∩ M)|` under `bernP U w`: at most `exp((e^a - 1) ∑_{j ∈ M} w j)`. -/
lemma bernP_exp_card_inter_le {U M : Finset ι} (hMU : M ⊆ U) {w : ι → ℝ}
    (hw : ∀ i ∈ U, 0 ≤ w i ∧ w i ≤ 1) (a : ℝ) :
    ∑ T ∈ U.powerset, bernP U w T * Real.exp (a * ((T ∩ M).card : ℝ)) ≤
      Real.exp ((Real.exp a - 1) * ∑ j ∈ M, w j) := by
  have heq : ∀ T ∈ U.powerset, Real.exp (a * ((T ∩ M).card : ℝ)) =
      ∏ i ∈ T, (if i ∈ M then Real.exp a else 1) := by
    intro T _
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const,
      ← Real.exp_nat_mul]
    have hfil : T.filter (fun i => i ∈ M) = T ∩ M := by ext x; simp
    rw [hfil, mul_comm]
  calc ∑ T ∈ U.powerset, bernP U w T * Real.exp (a * ((T ∩ M).card : ℝ))
      = ∑ T ∈ U.powerset, bernP U w T * ∏ i ∈ T, (if i ∈ M then Real.exp a else 1) :=
        Finset.sum_congr rfl fun T hT => by rw [heq T hT]
    _ = ∏ i ∈ U, (w i * (if i ∈ M then Real.exp a else 1) + (1 - w i)) :=
        bernP_sum_prod U w _
    _ = ∏ i ∈ U, (1 + (if i ∈ M then (Real.exp a - 1) * w i else 0)) := by
        refine Finset.prod_congr rfl fun i _ => ?_
        split_ifs <;> ring
    _ ≤ ∏ i ∈ U, Real.exp (if i ∈ M then (Real.exp a - 1) * w i else 0) := by
        refine Finset.prod_le_prod₀ (fun i hi => ?_) (fun i _ => ?_)
        · split_ifs
          · have := hw i hi; have := Real.exp_pos a; nlinarith
          · norm_num
        · linarith [Real.add_one_le_exp (if i ∈ M then (Real.exp a - 1) * w i else 0)]
    _ = Real.exp (∑ i ∈ U, if i ∈ M then (Real.exp a - 1) * w i else 0) :=
        (Real.exp_sum _ _).symm
    _ = Real.exp ((Real.exp a - 1) * ∑ j ∈ M, w j) := by
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 hMU,
          ← Finset.mul_sum]

/-- Chernoff tail bound for `|(T ∩ M)|` at parameter `1`: if `2 * ∑_{j ∈ M} w j ≤ t / 2`, then
`Pr(|T ∩ M| > t) ≤ exp(-t / 2)`. -/
lemma bernP_tail_inter_le {U M : Finset ι} (hMU : M ⊆ U) {w : ι → ℝ}
    (hw : ∀ i ∈ U, 0 ≤ w i ∧ w i ≤ 1) {t : ℝ}
    (hmu : 2 * ∑ j ∈ M, w j ≤ t / 2) :
    ∑ T ∈ U.powerset.filter (fun T => t < ((T ∩ M).card : ℝ)), bernP U w T ≤
      Real.exp (-(t / 2)) := by
  have he1 : Real.exp (1 : ℝ) - 1 ≤ 2 := by
    have := Real.exp_one_lt_d9
    linarith
  have hsum_nn : 0 ≤ ∑ j ∈ M, w j := Finset.sum_nonneg fun j hj => (hw j (hMU hj)).1
  have hmarkov : Real.exp t *
      ∑ T ∈ U.powerset.filter (fun T => t < ((T ∩ M).card : ℝ)), bernP U w T ≤
      ∑ T ∈ U.powerset, bernP U w T * Real.exp (1 * ((T ∩ M).card : ℝ)) := by
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum fun T hT => ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun T hT _ =>
        mul_nonneg (bernP_nonneg hw (Finset.mem_powerset.1 hT)) (Real.exp_pos _).le)
    have hT' := Finset.mem_filter.1 hT
    rw [one_mul, mul_comm (Real.exp t)]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hT'.2.le)
      (bernP_nonneg hw (Finset.mem_powerset.1 hT'.1))
  have hmgf := bernP_exp_card_inter_le hMU hw 1
  have hcomb : Real.exp t *
      ∑ T ∈ U.powerset.filter (fun T => t < ((T ∩ M).card : ℝ)), bernP U w T ≤
      Real.exp (t / 2) := by
    refine (hmarkov.trans hmgf).trans (Real.exp_le_exp.2 ?_)
    nlinarith
  have hpos := Real.exp_pos t
  have := (le_div_iff₀' hpos).2 hcomb
  rwa [← Real.exp_sub, show t / 2 - t = -(t / 2) by ring] at this

end BernSel

/-! ## Section 4: (L5) and (L6) at one scale -/

/-- Exact expansion `exp(v * ∑_{i ∈ S} 1_{E i}) = ∑_{J ⊆ S} (e^v - 1)^|J| ∏_{i ∈ J} 1_{E i}`. -/
lemma exp_mul_sum_ind {ι : Type*} [DecidableEq ι] (S : Finset ι) (E : ι → Prop) [DecidablePred E]
    (v : ℝ) :
    Real.exp (v * ∑ i ∈ S, if E i then (1 : ℝ) else 0) =
      ∑ J ∈ S.powerset, (Real.exp v - 1) ^ J.card *
        if ∀ i ∈ J, E i then (1 : ℝ) else 0 := by
  rw [Finset.mul_sum, Real.exp_sum]
  have hterm : ∀ i ∈ S, Real.exp (v * if E i then (1 : ℝ) else 0) =
      (if E i then Real.exp v - 1 else 0) + 1 := by
    intro i _; split_ifs <;> simp
  rw [Finset.prod_congr rfl hterm, Finset.prod_add]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [Finset.prod_const_one, mul_one]
  by_cases hJ : ∀ i ∈ J, E i
  · rw [if_pos hJ, mul_one]
    calc ∏ i ∈ J, (if E i then Real.exp v - 1 else 0)
        = ∏ _i ∈ J, (Real.exp v - 1) := Finset.prod_congr rfl fun i hi => if_pos (hJ i hi)
      _ = (Real.exp v - 1) ^ J.card := by simp
  · rw [if_neg hJ, mul_zero]
    push Not at hJ
    obtain ⟨i₀, hi₀, hnot⟩ := hJ
    exact Finset.prod_eq_zero hi₀ (if_neg hnot)

/-- From (L5) to the MGF bound on a fixed good set `S`. -/
lemma mgf_good_set_le {Ω : Type*} [Fintype Ω] {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω)
    {ι : Type*} [DecidableEq ι] (S : Finset ι) (E : ι → Ω → Prop) [∀ i, DecidablePred (E i)]
    {M v : ℝ} (hv0 : 0 ≤ v) (hvM : v ≤ M / 2)
    (hL5 : ∀ J ⊆ S, ∑ ω ∈ univ.filter (fun ω => ∀ i ∈ J, E i ω), μ ω ≤
      Real.exp (-(M * (J.card : ℝ)))) :
    ∑ ω, μ ω * Real.exp (v * ∑ i ∈ S, if E i ω then (1 : ℝ) else 0) ≤
      Real.exp (v * Real.exp (-(M / 2)) * (S.card : ℝ)) := by
  have hev0 : 0 ≤ Real.exp v - 1 := by linarith [Real.one_le_exp hv0]
  have hexp : ∀ ω, Real.exp (v * ∑ i ∈ S, if E i ω then (1 : ℝ) else 0) =
      ∑ J ∈ S.powerset, (Real.exp v - 1) ^ J.card * if ∀ i ∈ J, E i ω then (1 : ℝ) else 0 :=
    fun ω => exp_mul_sum_ind S (fun i => E i ω) v
  have hswap : ∑ ω, μ ω * Real.exp (v * ∑ i ∈ S, if E i ω then (1 : ℝ) else 0) =
      ∑ J ∈ S.powerset, (Real.exp v - 1) ^ J.card *
        ∑ ω ∈ univ.filter (fun ω => ∀ i ∈ J, E i ω), μ ω := by
    simp_rw [hexp, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun ω _ => ?_
    split_ifs <;> ring
  rw [hswap]
  have h1 : ∑ J ∈ S.powerset, (Real.exp v - 1) ^ J.card *
      ∑ ω ∈ univ.filter (fun ω => ∀ i ∈ J, E i ω), μ ω ≤
      ∑ J ∈ S.powerset, ((Real.exp v - 1) * Real.exp (-M)) ^ J.card := by
    refine Finset.sum_le_sum fun J hJ => ?_
    have hJS := Finset.mem_powerset.1 hJ
    calc (Real.exp v - 1) ^ J.card * ∑ ω ∈ univ.filter (fun ω => ∀ i ∈ J, E i ω), μ ω
        ≤ (Real.exp v - 1) ^ J.card * Real.exp (-(M * (J.card : ℝ))) :=
          mul_le_mul_of_nonneg_left (hL5 J hJS) (pow_nonneg hev0 _)
      _ = ((Real.exp v - 1) * Real.exp (-M)) ^ J.card := by
          rw [mul_pow, ← Real.exp_nat_mul]; congr 2; ring
  have hprod : ∑ J ∈ S.powerset, ((Real.exp v - 1) * Real.exp (-M)) ^ J.card =
      (1 + (Real.exp v - 1) * Real.exp (-M)) ^ S.card := by
    have h := Finset.prod_add (fun _ : ι => (Real.exp v - 1) * Real.exp (-M)) (fun _ => (1 : ℝ)) S
    simp only [Finset.prod_const, one_pow, mul_one, add_comm] at h
    exact h.symm
  have hsmall : (Real.exp v - 1) * Real.exp (-M) ≤ v * Real.exp (-(M / 2)) := by
    calc (Real.exp v - 1) * Real.exp (-M)
        ≤ (v * Real.exp v) * Real.exp (-M) :=
          mul_le_mul_of_nonneg_right (exp_sub_one_le_mul_exp hv0) (Real.exp_pos _).le
      _ = v * Real.exp (v - M) := by rw [mul_assoc, ← Real.exp_add, sub_eq_add_neg]
      _ ≤ v * Real.exp (-(M / 2)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) hv0
  calc ∑ J ∈ S.powerset, (Real.exp v - 1) ^ J.card *
        ∑ ω ∈ univ.filter (fun ω => ∀ i ∈ J, E i ω), μ ω
      ≤ (1 + (Real.exp v - 1) * Real.exp (-M)) ^ S.card := h1.trans_eq hprod
    _ ≤ (Real.exp ((Real.exp v - 1) * Real.exp (-M))) ^ S.card := by
        refine pow_le_pow_left₀ (by positivity) ?_ _
        linarith [Real.add_one_le_exp ((Real.exp v - 1) * Real.exp (-M))]
    _ = Real.exp ((Real.exp v - 1) * Real.exp (-M) * (S.card : ℝ)) := by
        rw [← Real.exp_nat_mul]; congr 1; ring
    _ ≤ Real.exp (v * Real.exp (-(M / 2)) * (S.card : ℝ)) := by
        refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hsmall (Nat.cast_nonneg _))

/-- Markov + (F10)(II) union bound over signs for (L5) on a fixed set `J`. -/
lemma l5_prob_bound {d : ℕ} (hd : 2 ≤ d)
    {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v ≤ d + 1) {lam : V → ℝ} (hlam : IsSubcrit d lam)
    {CNL : ℝ} (hCNL : 0 ≤ CNL)
    (hNL_inst : ∀ (B : (V → Bool) → ℝ) (h : V → ℝ), (∀ x, 0 ≤ h x) → IsFlipBound G lam B h →
      centLogMGF (SCProb.hcMu G lam) B ≤ CNL * ∑ x, h x ^ ((4 : ℝ) / 3))
    {ι : Type} [Fintype ι] [DecidableEq ι] (J : Finset ι)
    (F Ftilde : ι → (V → Bool) → ℝ) (h : V → ℝ) (hh0 : ∀ x, 0 ≤ h x)
    {eη θ M : ℝ} (heη : 0 < eη) (hθ : 0 < θ)
    (happrox : ∀ i ∈ J, ∀ σ, |F i σ - Ftilde i σ| ≤ eη / 4)
    (hmean : ∀ i ∈ J, |expect (SCProb.hcMu G lam) (Ftilde i)| ≤ eη / 8)
    (hflip : ∀ (τ : {i // i ∈ J} → Bool) (σ : V → Bool) (x : V),
      |(∑ i : {i // i ∈ J}, (if τ i then (1 : ℝ) else -1) * Ftilde i.1 σ) -
        (∑ i : {i // i ∈ J}, (if τ i then (1 : ℝ) else -1) * Ftilde i.1 (SCProb.flipAt σ x))| ≤ h x)
    (hnl_bd : CNL * θ ^ ((4 : ℝ) / 3) * (∑ x, h x ^ ((4 : ℝ) / 3)) ≤ (J.card : ℝ))
    (hM_bd : Real.log 2 + 1 - (1 / 2) * θ * eη ≤ -M) :
    ∑ σ ∈ univ.filter (fun σ => ∀ i ∈ J, eη ≤ |F i σ|), SCProb.hcMu G lam σ ≤
      Real.exp (-(M * (J.card : ℝ))) := by
  have hlam0 : ∀ x, 0 ≤ lam x := fun x => (hlam x).1
  have hμ := hcMu_nonneg G hlam0
  have hμ1 := hcMu_sum_one G hlam0
  set sg : Bool → ℝ := fun b => if b then 1 else -1
  -- Every configuration in the exceedance event satisfies the centered sum bound for some sign vector
  have hcover : ∀ σ, (∀ i ∈ J, eη ≤ |F i σ|) →
      ∃ τ : {i // i ∈ J} → Bool,
        (1 / 2) * eη * (J.card : ℝ) ≤
          (∑ i : {i // i ∈ J}, sg (τ i) * Ftilde i.1 σ) -
            expect (SCProb.hcMu G lam) (fun σ' => ∑ i : {i // i ∈ J}, sg (τ i) * Ftilde i.1 σ') := by
    intro σ hσ
    let τ : {i // i ∈ J} → Bool :=
      fun i => decide (0 ≤ Ftilde i.1 σ - expect (SCProb.hcMu G lam) (Ftilde i.1))
    refine ⟨τ, ?_⟩
    have hexp_lin : expect (SCProb.hcMu G lam)
        (fun σ' => ∑ i : {i // i ∈ J}, sg (τ i) * Ftilde i.1 σ') =
        ∑ i : {i // i ∈ J}, sg (τ i) * expect (SCProb.hcMu G lam) (Ftilde i.1) := by
      unfold SCPositive.expect
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun σ' _ => by ring
    rw [hexp_lin, ← Finset.sum_sub_distrib]
    have hterm : ∀ i : {i // i ∈ J},
        (1 / 2) * eη ≤ sg (τ i) * Ftilde i.1 σ - sg (τ i) * expect (SCProb.hcMu G lam) (Ftilde i.1) := by
      intro i
      rw [← mul_sub]
      have habs : sg (τ i) * (Ftilde i.1 σ - expect (SCProb.hcMu G lam) (Ftilde i.1)) =
          |Ftilde i.1 σ - expect (SCProb.hcMu G lam) (Ftilde i.1)| := by
        simp only [τ, sg]
        by_cases h0 : 0 ≤ Ftilde i.1 σ - expect (SCProb.hcMu G lam) (Ftilde i.1)
        · simp [h0, abs_of_nonneg h0]
        · push Not at h0
          simp [not_le.2 h0, abs_of_neg h0]
      rw [habs]
      have h1 := hσ i.1 i.2
      have h2 := happrox i.1 i.2 σ
      have h3 := hmean i.1 i.2
      have htri1 : |F i.1 σ| ≤ |F i.1 σ - Ftilde i.1 σ| + |Ftilde i.1 σ| := by
        have := abs_add_le (F i.1 σ - Ftilde i.1 σ) (Ftilde i.1 σ); simpa using this
      have htri2 : |Ftilde i.1 σ| ≤ |Ftilde i.1 σ - expect (SCProb.hcMu G lam) (Ftilde i.1)| +
          |expect (SCProb.hcMu G lam) (Ftilde i.1)| := by
        have := abs_add_le (Ftilde i.1 σ - expect (SCProb.hcMu G lam) (Ftilde i.1))
          (expect (SCProb.hcMu G lam) (Ftilde i.1)); simpa using this
      linarith
    calc (1 / 2) * eη * (J.card : ℝ)
        = ∑ _i : {i // i ∈ J}, ((1 / 2) * eη) := by simp [mul_comm]
      _ ≤ ∑ i : {i // i ∈ J},
          (sg (τ i) * Ftilde i.1 σ - sg (τ i) * expect (SCProb.hcMu G lam) (Ftilde i.1)) :=
        Finset.sum_le_sum fun i _ => hterm i
  -- Bound each sign event by Markov + (F10)(II)
  have hsign : ∀ τ : {i // i ∈ J} → Bool,
      ∑ σ ∈ univ.filter (fun σ => (1 / 2) * eη * (J.card : ℝ) ≤
        (∑ i : {i // i ∈ J}, sg (τ i) * Ftilde i.1 σ) -
          expect (SCProb.hcMu G lam) (fun σ' => ∑ i : {i // i ∈ J}, sg (τ i) * Ftilde i.1 σ')),
        SCProb.hcMu G lam σ ≤
        Real.exp ((1 - (1 / 2) * θ * eη) * (J.card : ℝ)) := by
    intro τ
    set Fτ : (V → Bool) → ℝ := fun σ => ∑ i : {i // i ∈ J}, sg (τ i) * Ftilde i.1 σ
    set B : (V → Bool) → ℝ := fun σ => θ * Fτ σ
    have hEB : expect (SCProb.hcMu G lam) B = θ * expect (SCProb.hcMu G lam) Fτ := by
      unfold SCPositive.expect B; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun σ _ => by ring
    have hfb : IsFlipBound G lam B (fun x => θ * h x) := by
      intro σ x _ _
      simp only [B, ← mul_sub, abs_mul, abs_of_pos hθ]
      exact mul_le_mul_of_nonneg_left (hflip τ σ x) hθ.le
    have hcl := hNL_inst B (fun x => θ * h x) (fun x => mul_nonneg hθ.le (hh0 x)) hfb
    have hrpow : CNL * ∑ x, (θ * h x) ^ ((4 : ℝ) / 3) ≤ (J.card : ℝ) := by
      have e : ∑ x, (θ * h x) ^ ((4 : ℝ) / 3) = θ ^ ((4 : ℝ) / 3) * ∑ x, h x ^ ((4 : ℝ) / 3) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun x _ => Real.mul_rpow hθ.le (hh0 x)
      rw [e, ← mul_assoc]; exact hnl_bd
    have hmgf : ∑ σ, SCProb.hcMu G lam σ * Real.exp (B σ - expect (SCProb.hcMu G lam) B) ≤
        Real.exp (J.card : ℝ) := by
      have hpos := sum_mu_exp_pos hμ hμ1 (fun σ => B σ - expect (SCProb.hcMu G lam) B)
      exact (Real.log_le_iff_le_exp hpos).1 (hcl.trans hrpow)
    set t : ℝ := (1 / 2) * θ * eη * (J.card : ℝ)
    have hmark : Real.exp t *
        ∑ σ ∈ univ.filter (fun σ => (1 / 2) * eη * (J.card : ℝ) ≤ Fτ σ - expect (SCProb.hcMu G lam) Fτ),
          SCProb.hcMu G lam σ ≤ Real.exp (J.card : ℝ) := by
      rw [Finset.mul_sum]
      refine (Finset.sum_le_sum fun σ hσ => ?_).trans
        ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun σ _ _ =>
          mul_nonneg (hμ σ) (Real.exp_pos _).le).trans hmgf)
      have hσ' := (Finset.mem_filter.1 hσ).2
      rw [mul_comm (Real.exp t)]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (hμ σ)
      rw [hEB]
      show (1 / 2) * θ * eη * (J.card : ℝ) ≤ θ * Fτ σ - θ * expect (SCProb.hcMu G lam) Fτ
      rw [← mul_sub]
      calc (1 / 2) * θ * eη * (J.card : ℝ) = θ * ((1 / 2) * eη * (J.card : ℝ)) := by ring
        _ ≤ θ * (Fτ σ - expect (SCProb.hcMu G lam) Fτ) := mul_le_mul_of_nonneg_left hσ' hθ.le
    have hpos := Real.exp_pos t
    have hdiv := (le_div_iff₀' hpos).2 hmark
    rwa [← Real.exp_sub, show (J.card : ℝ) - t = (1 - (1 / 2) * θ * eη) * (J.card : ℝ) by
      simp only [t]; ring] at hdiv
  -- Union bound over all `2^|J|` sign vectors `τ`
  have hunion : ∑ σ ∈ univ.filter (fun σ => ∀ i ∈ J, eη ≤ |F i σ|), SCProb.hcMu G lam σ ≤
      ∑ τ : {i // i ∈ J} → Bool,
        ∑ σ ∈ univ.filter (fun σ => (1 / 2) * eη * (J.card : ℝ) ≤
          (∑ i : {i // i ∈ J}, sg (τ i) * Ftilde i.1 σ) -
            expect (SCProb.hcMu G lam) (fun σ' => ∑ i : {i // i ∈ J}, sg (τ i) * Ftilde i.1 σ')),
          SCProb.hcMu G lam σ := by
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun σ _ => ?_
    by_cases hσ : ∀ i ∈ J, eη ≤ |F i σ|
    · rw [if_pos hσ]
      obtain ⟨τ₀, hτ₀⟩ := hcover σ hσ
      calc SCProb.hcMu G lam σ
          = if (1 / 2) * eη * (J.card : ℝ) ≤
              (∑ i : {i // i ∈ J}, sg (τ₀ i) * Ftilde i.1 σ) -
                expect (SCProb.hcMu G lam) (fun σ' => ∑ i : {i // i ∈ J}, sg (τ₀ i) * Ftilde i.1 σ')
            then SCProb.hcMu G lam σ else 0 := (if_pos hτ₀).symm
        _ ≤ ∑ τ : {i // i ∈ J} → Bool,
              if (1 / 2) * eη * (J.card : ℝ) ≤
                (∑ i : {i // i ∈ J}, sg (τ i) * Ftilde i.1 σ) -
                  expect (SCProb.hcMu G lam) (fun σ' => ∑ i : {i // i ∈ J}, sg (τ i) * Ftilde i.1 σ')
              then SCProb.hcMu G lam σ else 0 :=
            Finset.single_le_sum
              (f := fun τ : {i // i ∈ J} → Bool =>
                if (1 / 2) * eη * (J.card : ℝ) ≤
                  (∑ i : {i // i ∈ J}, sg (τ i) * Ftilde i.1 σ) -
                    expect (SCProb.hcMu G lam) (fun σ' => ∑ i : {i // i ∈ J}, sg (τ i) * Ftilde i.1 σ')
                then SCProb.hcMu G lam σ else 0)
              (fun τ _ => by split_ifs <;> linarith [hμ σ]) (Finset.mem_univ τ₀)
    · rw [if_neg hσ]
      exact Finset.sum_nonneg fun τ _ => by split_ifs <;> linarith [hμ σ]
  calc ∑ σ ∈ univ.filter (fun σ => ∀ i ∈ J, eη ≤ |F i σ|), SCProb.hcMu G lam σ
      ≤ ∑ _τ : {i // i ∈ J} → Bool, Real.exp ((1 - (1 / 2) * θ * eη) * (J.card : ℝ)) :=
        hunion.trans (Finset.sum_le_sum fun τ _ => hsign τ)
    _ = ((2 : ℝ) ^ J.card) * Real.exp ((1 - (1 / 2) * θ * eη) * (J.card : ℝ)) := by
        simp
    _ = Real.exp ((Real.log 2 + 1 - (1 / 2) * θ * eη) * (J.card : ℝ)) := by
        have h2 : (2 : ℝ) ^ J.card = Real.exp (Real.log 2 * (J.card : ℝ)) := by
          rw [mul_comm, Real.exp_nat_mul, Real.exp_log (by norm_num)]
        rw [h2, ← Real.exp_add]; congr 1; ring
    _ ≤ Real.exp (-(M * (J.card : ℝ))) := by
        refine Real.exp_le_exp.2 ?_
        have hc : (0 : ℝ) ≤ J.card := Nat.cast_nonneg _
        nlinarith

/-- One-scale (L6) bound under the concrete threshold hypotheses for scale `k`. -/
lemma l6_one_scale {d : ℕ} (hd : 2 ≤ d)
    {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v ≤ d + 1)
    {lamLo κ Cbias ω η b₀ ε Cff CL3 CNL : ℝ} {Cs : ℕ}
    (hω0 : 0 < ω) (hη0 : 0 < η) (hb₀ : 0 < b₀) (hε0 : 0 < ε)
    (hCff : 1 ≤ Cff) (hCL3 : 0 ≤ CL3) (hCNL : 0 ≤ CNL)
    (hff : ∀ (a z : V) (s : ℕ), G.Adj a z → SCCutsPre.FullBall G d z s →
      ∀ (σ : V → Bool) (y : V),
        |fwdOcc G d (Function.update σ y true) s a z -
            fwdOcc G d (Function.update σ y false) s a z| ≤
          if y ∈ fwdLeaves G a z s then Cff * (d : ℝ) ^ (-(1 - ε) * (s : ℝ)) else 0)
    (hNL_inst : ∀ (lam : V → ℝ), IsSubcrit d lam →
      ∀ (B : (V → Bool) → ℝ) (h : V → ℝ), (∀ x, 0 ≤ h x) → IsFlipBound G lam B h →
        centLogMGF (SCProb.hcMu G lam) B ≤ CNL * ∑ x, h x ^ ((4 : ℝ) / 3))
    {lam : V → ℝ} (hlam : SCCutsPre.LamOK d lamLo lam) (hlo : 0 < lamLo)
    {ι : Type} [Fintype ι] [DecidableEq ι] (R : LgRows ι V) (sD : ℕ → ℕ)
    (hw0 : ∀ i, 0 ≤ R.wt i)
    (hGeom : LgGeom G d Cs R sD)
    (k : ℕ)
    -- Per-scale consequences of the thresholds on `k`:
    (hw1 : ∀ i, R.sc i = k → R.wt i ≤ 1)
    (hL3_row : ∀ i, R.sc i = k → 0 < R.wt i →
      expect (SCProb.hcMu G lam) (fun σ => |R.F G d sD σ i|) ≤
        Real.exp (-(η * (2 : ℝ) ^ k)) / 16)
    (happrox_k : ∀ s : ℕ, s ≤ 3 * 2 ^ k + Cs →
      Cff * (d : ℝ) ^ (ε * (s : ℝ)) * Real.exp (-(ω * (2 : ℝ) ^ k)) ≤
        Real.exp (-(η * (2 : ℝ) ^ k)) / 16)
    (hchern_k : ∀ s : ℕ, 2 ^ k ≤ s + Cs → s ≤ 3 * 2 ^ k + Cs →
      4 ≤ (d : ℝ) ^ s * Real.exp (-(ω / 2 * (2 : ℝ) ^ k)) ∧
      8 ≤ Real.exp (ω / 2 * (2 : ℝ) ^ k) ∧
      (d : ℝ) ^ s * Real.exp (-((d : ℝ) ^ s * Real.exp (-(ω / 2 * (2 : ℝ) ^ k)) / 4)) ≤ 1 / 2)
    (hnl_k : ∀ s : ℕ, s ≤ 3 * 2 ^ k + Cs →
      CNL * (Real.exp (9 / 100 * ω * (2 : ℝ) ^ k)) ^ ((4 : ℝ) / 3) *
        ((Cff * (d : ℝ) ^ (ε * (s : ℝ))) ^ ((4 : ℝ) / 3) * Real.exp (-(ω * (2 : ℝ) ^ k / 6))) ≤ 1)
    (hM_k : Real.log 2 + 1 - (1 / 2) * Real.exp (9 / 100 * ω * (2 : ℝ) ^ k) *
        Real.exp (-(η * (2 : ℝ) ^ k)) ≤ -Real.exp (b₀ * (2 : ℝ) ^ k))
    {u : ℝ} (hu0 : 0 ≤ u) (hu : u ≤ Real.exp (b₀ * (2 : ℝ) ^ k) / 4) :
    logMGF (SCProb.hcMu G lam) (fun σ => u *
      ∑ i ∈ univ.filter (fun i => i ∉ Iset G d ω R sD ∧ R.sc i = k),
        R.wt i * excInd G d η R sD σ i) ≤
      6 * u * Real.exp (-(Real.exp (b₀ * (2 : ℝ) ^ k) / 2)) *
        ∑ i ∈ univ.filter (fun i => R.sc i = k), R.wt i := by
  have hlam_sub : IsSubcrit d lam := fun x => by
    rcases hlam x with h0 | ⟨h1, h2⟩
    · rw [h0]; exact ⟨le_rfl, (lamc_pos hd).le⟩
    · exact ⟨by linarith, h2⟩
  have hlam0 : ∀ x, 0 ≤ lam x := fun x => (hlam_sub x).1
  have hμ := hcMu_nonneg G hlam0
  have hμ1 := hcMu_sum_one G hlam0
  set I_out := univ.filter (fun i : ι => i ∉ Iset G d ω R sD ∧ R.sc i = k ∧ 0 < R.wt i)
  -- Dropping zero-weight rows does not change the sum
  have hsum_eq : ∀ σ,
      ∑ i ∈ univ.filter (fun i => i ∉ Iset G d ω R sD ∧ R.sc i = k),
        R.wt i * excInd G d η R sD σ i =
      ∑ i ∈ I_out, R.wt i * excInd G d η R sD σ i := by
    intro σ
    symm
    refine Finset.sum_subset (fun i hi => by
      simp only [I_out, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact ⟨hi.1, hi.2.1⟩) ?_
    intro i hi hni
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    simp only [I_out, Finset.mem_filter, Finset.mem_univ, true_and, not_and] at hni
    have hle0 : R.wt i ≤ 0 := not_lt.1 (hni hi.1 hi.2)
    have h0 : R.wt i = 0 := le_antisymm hle0 (hw0 i)
    simp [h0]
  unfold logMGF
  simp_rw [hsum_eq]
  -- Empty case is immediate
  by_cases hIemp : I_out = ∅
  · rw [hIemp]
    simp only [Finset.sum_empty, mul_zero, Real.exp_zero, mul_one, hμ1, Real.log_one]
    have hwt_nn : 0 ≤ ∑ i ∈ univ.filter (fun i => R.sc i = k), R.wt i :=
      Finset.sum_nonneg fun i _ => hw0 i
    positivity
  -- Nonempty case: extract common depth `s = sD k` bounds
  obtain ⟨i_wit, hi_wit⟩ := Finset.nonempty_iff_ne_empty.2 hIemp
  have hi_wit_f := (Finset.mem_filter.1 hi_wit).2
  have hgeom_wit := hGeom i_wit hi_wit_f.2.2
  rw [hi_wit_f.2.1] at hgeom_wit
  set s := sD k
  have hs_lo : 2 ^ k ≤ s + Cs := hgeom_wit.2.2.1
  have hs_hi : s ≤ 3 * 2 ^ k + Cs := hgeom_wit.2.2.2.1
  set RK : ℝ := (2 : ℝ) ^ k
  set DR := Dset G d ω R sD k
  set M := Real.exp (b₀ * RK)
  have hMpos : 0 < M := Real.exp_pos _
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  -- Every `i ∈ I_out` has full ball of radius `s`, weights in `(0, 1]`, and `∑_y L_{iy} = 1`
  have hw_I : ∀ i ∈ I_out, 0 ≤ R.wt i ∧ R.wt i ≤ 1 := fun i hi =>
    ⟨hw0 i, hw1 i (Finset.mem_filter.1 hi).2.2.1⟩
  have hball_I : ∀ i ∈ I_out, SCCutsPre.FullBall G d (R.hd i) s := fun i hi => by
    have hfi := (Finset.mem_filter.1 hi).2
    have hg := hGeom i hfi.2.2
    rw [hfi.2.1] at hg
    exact fullBall_mono_aux hg.2.2.2.2 (by omega)
  have hadj_I : ∀ i ∈ I_out, G.Adj (R.tl i) (R.hd i) := fun i hi =>
    (hGeom i (Finset.mem_filter.1 hi).2.2.2).1
  -- Good subset `goodS T ⊆ T`
  let goodS : Finset ι → Finset ι := fun T =>
    T.filter (fun i => ∀ y ∈ fwdLeaves G (R.tl i) (R.hd i) s \ DR,
      ∑ j ∈ T, leafL G d R sD j y ≤ Real.exp (-(ω / 2 * RK)))
  have hgood_sub : ∀ T, goodS T ⊆ T := fun T => Finset.filter_subset _ _
  -- Property A: column sum on `goodS T` off `DR` is `≤ exp(-ω R / 2)` for `T ⊆ I_out`
  have hcol_good' : ∀ T ⊆ I_out, ∀ y : V, y ∉ DR →
      ∑ j ∈ goodS T, leafL G d R sD j y ≤ Real.exp (-(ω / 2 * RK)) := by
    intro T hTU y hyDR
    by_cases hex : ∃ i ∈ goodS T, y ∈ fwdLeaves G (R.tl i) (R.hd i) s
    · obtain ⟨i, hi, hyi⟩ := hex
      have hcond := (Finset.mem_filter.1 hi).2 y (Finset.mem_sdiff.2 ⟨hyi, hyDR⟩)
      refine (Finset.sum_le_sum_of_subset_of_nonneg (hgood_sub T) fun j _ _ => ?_).trans hcond
      unfold leafL; split_ifs <;> positivity
    · push Not at hex
      have hz : ∑ j ∈ goodS T, leafL G d R sD j y = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        have hjU := hTU (hgood_sub T hj)
        have hjsc : R.sc j = k := (Finset.mem_filter.1 hjU).2.2.1
        unfold leafL; rw [hjsc]; exact if_neg (hex j hj)
      rw [hz]; exact (Real.exp_pos _).le
  -- Property B: `Pr(i₀ ∈ goodS T) ≥ R.wt i₀ / 2` for every `i₀ ∈ I_out`
  have hsel_prob : ∀ i₀ ∈ I_out,
      R.wt i₀ / 2 ≤ ∑ T ∈ I_out.powerset.filter (fun T => i₀ ∈ goodS T), bernP I_out R.wt T := by
    intro i₀ hi₀
    have hsub_mem : I_out.powerset.filter (fun T => i₀ ∈ goodS T) ⊆
        I_out.powerset.filter (fun T => i₀ ∈ T) := fun T hT => by
      have h := Finset.mem_filter.1 hT
      exact Finset.mem_filter.2 ⟨h.1, hgood_sub T h.2⟩
    have hrewrite : ∑ T ∈ I_out.powerset.filter (fun T => i₀ ∈ goodS T), bernP I_out R.wt T =
        R.wt i₀ * ∑ T' ∈ (I_out.erase i₀).powerset.filter (fun T' => i₀ ∈ goodS (insert i₀ T')),
          bernP (I_out.erase i₀) R.wt T' := by
      have h1 : ∑ T ∈ I_out.powerset.filter (fun T => i₀ ∈ goodS T), bernP I_out R.wt T =
          ∑ T ∈ I_out.powerset.filter (fun T => i₀ ∈ T),
            if i₀ ∈ goodS T then bernP I_out R.wt T else 0 := by
        rw [← Finset.sum_filter, Finset.filter_filter]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext T; simp only [Finset.mem_filter]; exact ⟨fun ⟨h1, h2⟩ => ⟨h1, hgood_sub T h2, h2⟩,
          fun ⟨h1, _, h2⟩ => ⟨h1, h2⟩⟩
      rw [h1, sum_powerset_mem I_out hi₀, Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun T' hT' => ?_
      have hbi := bernP_insert (w := R.wt) hi₀ (Finset.mem_powerset.1 hT')
      split_ifs <;> simp [hbi]
    rw [hrewrite]
    -- Complement bound: `Pr_{T'}(i₀ ∉ goodS (insert i₀ T')) ≤ 1/2`
    set U' := I_out.erase i₀
    have hw_U' : ∀ j ∈ U', 0 ≤ R.wt j ∧ R.wt j ≤ 1 := fun j hj =>
      hw_I j (Finset.erase_subset _ _ hj)
    have hcomp : ∑ T' ∈ U'.powerset.filter (fun T' => i₀ ∈ goodS (insert i₀ T')),
        bernP U' R.wt T' +
        ∑ T' ∈ U'.powerset.filter (fun T' => i₀ ∉ goodS (insert i₀ T')),
          bernP U' R.wt T' = 1 := by
      rw [Finset.sum_filter_add_sum_filter_not, bernP_sum_one]
    -- Union bound over `y ∈ fwdLeaves_{i₀} \ DR`
    set A_k := (d : ℝ) ^ s * Real.exp (-(ω / 2 * RK))
    obtain ⟨hA4, hexp8, hch_bd⟩ := hchern_k s hs_lo hs_hi
    have hbad_y : ∀ y ∈ fwdLeaves G (R.tl i₀) (R.hd i₀) s \ DR,
        ∑ T' ∈ U'.powerset.filter (fun T' =>
          Real.exp (-(ω / 2 * RK)) < ∑ j ∈ insert i₀ T', leafL G d R sD j y),
          bernP U' R.wt T' ≤ Real.exp (-(A_k / 4)) := by
      intro y hy
      have hy_leaf : y ∈ fwdLeaves G (R.tl i₀) (R.hd i₀) s := (Finset.mem_sdiff.1 hy).1
      have hy_not_DR : y ∉ DR := (Finset.mem_sdiff.1 hy).2
      have hcol_le : colW G d R sD k y ≤ Real.exp (-(ω * RK)) := by
        by_contra hlt; push Not at hlt
        exact hy_not_DR (Finset.mem_filter.2 ⟨Finset.mem_univ y, hlt⟩)
      set My := U'.filter (fun j => y ∈ fwdLeaves G (R.tl j) (R.hd j) s)
      have hMy_sub : My ⊆ U' := Finset.filter_subset _ _
      have hmean_My : ∑ j ∈ My, R.wt j ≤ (d : ℝ) ^ s * Real.exp (-(ω * RK)) := by
        have hds_pos : (0 : ℝ) < (d : ℝ) ^ s := pow_pos hd0 s
        have h1 : ((d : ℝ)⁻¹) ^ s * ∑ j ∈ My, R.wt j ≤ colW G d R sD k y := by
          rw [Finset.mul_sum]
          have hsub_sc : My ⊆ univ.filter (fun j => R.sc j = k) := fun j hj => by
            have hjU := Finset.erase_subset _ _ (Finset.mem_filter.1 hj).1
            exact Finset.mem_filter.2 ⟨Finset.mem_univ j, (Finset.mem_filter.1 hjU).2.2.1⟩
          unfold colW
          refine (Finset.sum_le_sum fun j hj => ?_).trans
            (Finset.sum_le_sum_of_subset_of_nonneg hsub_sc fun j _ _ => ?_)
          · have hjl := (Finset.mem_filter.1 hj).2
            have hjsc : R.sc j = k :=
              (Finset.mem_filter.1 (Finset.erase_subset _ _ (Finset.mem_filter.1 hj).1)).2.2.1
            unfold leafL; rw [hjsc, if_pos hjl]; ring_nf; exact le_rfl
          · unfold leafL
            split_ifs
            · exact mul_nonneg (hw0 j) (by positivity)
            · simp
        have h2 := h1.trans hcol_le
        rw [inv_pow] at h2
        calc ∑ j ∈ My, R.wt j = (d : ℝ) ^ s * (((d : ℝ) ^ s)⁻¹ * ∑ j ∈ My, R.wt j) := by
              field_simp
          _ ≤ (d : ℝ) ^ s * Real.exp (-(ω * RK)) := mul_le_mul_of_nonneg_left h2 hds_pos.le
      set t := A_k - 1
      have ht_half : A_k / 2 ≤ t := by linarith
      have hmu_le : 2 * ∑ j ∈ My, R.wt j ≤ t / 2 := by
        have hmul : (d : ℝ) ^ s * Real.exp (-(ω * RK)) = A_k * Real.exp (-(ω / 2 * RK)) := by
          simp only [A_k, mul_assoc, ← Real.exp_add]; congr 2; ring
        rw [hmul] at hmean_My
        have hexp_inv : Real.exp (-(ω / 2 * RK)) ≤ 1 / 8 := by
          rw [Real.exp_neg, one_div]; exact inv_anti₀ (by norm_num) hexp8
        have hA0 : 0 ≤ A_k := by positivity
        nlinarith
      -- Rewrite the event `∑_{j ∈ insert i₀ T'} L_{jy} > exp(-ωR/2)` as `|(T' ∩ My)| > t`
      have hev_sub : U'.powerset.filter (fun T' =>
          Real.exp (-(ω / 2 * RK)) < ∑ j ∈ insert i₀ T', leafL G d R sD j y) ⊆
          U'.powerset.filter (fun T' => t < ((T' ∩ My).card : ℝ)) := by
        intro T' hT'
        obtain ⟨hT'p, hgt⟩ := Finset.mem_filter.1 hT'
        refine Finset.mem_filter.2 ⟨hT'p, ?_⟩
        have hT'sub := Finset.mem_powerset.1 hT'p
        have hnot_i0 : i₀ ∉ T' := fun h => (Finset.mem_erase.1 (hT'sub h)).1 rfl
        have hi0_sc : R.sc i₀ = k := (Finset.mem_filter.1 hi₀).2.2.1
        have hsum_val : ∑ j ∈ insert i₀ T', leafL G d R sD j y =
            ((d : ℝ)⁻¹) ^ s * (1 + ((T' ∩ My).card : ℝ)) := by
          rw [Finset.sum_insert hnot_i0]
          have h1 : leafL G d R sD i₀ y = ((d : ℝ)⁻¹) ^ s := by
            unfold leafL; rw [hi0_sc, if_pos hy_leaf]
          have h2 : ∑ j ∈ T', leafL G d R sD j y = ((d : ℝ)⁻¹) ^ s * ((T' ∩ My).card : ℝ) := by
            have hcongr : ∀ j ∈ T', leafL G d R sD j y =
                if j ∈ My then ((d : ℝ)⁻¹) ^ s else 0 := by
              intro j hj
              have hjU' := hT'sub hj
              have hjsc : R.sc j = k :=
                (Finset.mem_filter.1 (Finset.erase_subset _ _ hjU')).2.2.1
              unfold leafL; rw [hjsc]
              have : j ∈ My ↔ y ∈ fwdLeaves G (R.tl j) (R.hd j) s := by simp [My, hjU']
              simp [this, s]
            rw [Finset.sum_congr rfl hcongr, ← Finset.sum_filter,
              Finset.filter_mem_eq_inter, Finset.sum_const, nsmul_eq_mul, mul_comm]
          rw [h1, h2]; ring
        rw [hsum_val, inv_pow] at hgt
        have hds_pos : (0 : ℝ) < (d : ℝ) ^ s := pow_pos hd0 s
        have hmul := mul_lt_mul_of_pos_left hgt hds_pos
        rw [← mul_assoc, mul_inv_cancel₀ hds_pos.ne', one_mul] at hmul
        linarith
      refine (Finset.sum_le_sum_of_subset_of_nonneg hev_sub fun T' hT' _ =>
        bernP_nonneg hw_U' (Finset.mem_powerset.1 (Finset.mem_filter.1 hT').1)).trans ?_
      exact (bernP_tail_inter_le hMy_sub hw_U' hmu_le).trans
        (Real.exp_le_exp.2 (by linarith))
    have hbad_tot : ∑ T' ∈ U'.powerset.filter (fun T' => i₀ ∉ goodS (insert i₀ T')),
        bernP U' R.wt T' ≤ 1 / 2 := by
      have hunion : ∑ T' ∈ U'.powerset.filter (fun T' => i₀ ∉ goodS (insert i₀ T')),
          bernP U' R.wt T' ≤
          ∑ y ∈ fwdLeaves G (R.tl i₀) (R.hd i₀) s \ DR,
            ∑ T' ∈ U'.powerset.filter (fun T' =>
              Real.exp (-(ω / 2 * RK)) < ∑ j ∈ insert i₀ T', leafL G d R sD j y),
              bernP U' R.wt T' := by
        simp_rw [Finset.sum_filter]
        rw [Finset.sum_comm]
        refine Finset.sum_le_sum fun T' hT' => ?_
        by_cases hbad : i₀ ∉ goodS (insert i₀ T')
        · rw [if_pos hbad]
          have hex : ∃ y ∈ fwdLeaves G (R.tl i₀) (R.hd i₀) s \ DR,
              Real.exp (-(ω / 2 * RK)) < ∑ j ∈ insert i₀ T', leafL G d R sD j y := by
            simp only [goodS, Finset.mem_filter, Finset.mem_insert_self, true_and, not_forall,
              not_le] at hbad
            simpa using hbad
          obtain ⟨y₀, hy₀, hgt⟩ := hex
          calc bernP U' R.wt T'
              = if Real.exp (-(ω / 2 * RK)) < ∑ j ∈ insert i₀ T', leafL G d R sD j y₀
                then bernP U' R.wt T' else 0 := (if_pos hgt).symm
            _ ≤ ∑ y ∈ fwdLeaves G (R.tl i₀) (R.hd i₀) s \ DR,
                  if Real.exp (-(ω / 2 * RK)) < ∑ j ∈ insert i₀ T', leafL G d R sD j y
                  then bernP U' R.wt T' else 0 :=
                Finset.single_le_sum
                  (f := fun y =>
                    if Real.exp (-(ω / 2 * RK)) < ∑ j ∈ insert i₀ T', leafL G d R sD j y
                    then bernP U' R.wt T' else 0)
                  (fun y _ => by
                    split_ifs <;> linarith [bernP_nonneg hw_U' (Finset.mem_powerset.1 hT')]) hy₀
        · rw [if_neg hbad]
          exact Finset.sum_nonneg fun y _ => by
            split_ifs <;> linarith [bernP_nonneg hw_U' (Finset.mem_powerset.1 hT')]
      have hcard_le : ((fwdLeaves G (R.tl i₀) (R.hd i₀) s \ DR).card : ℝ) ≤ (d : ℝ) ^ s := by
        have h1 : (fwdLeaves G (R.tl i₀) (R.hd i₀) s \ DR).card ≤
            (fwdLeaves G (R.tl i₀) (R.hd i₀) s).card := Finset.card_le_card Finset.sdiff_subset
        rw [card_fwdLeaves G d (hadj_I i₀ hi₀) (hball_I i₀ hi₀)] at h1
        exact_mod_cast h1
      calc ∑ T' ∈ U'.powerset.filter (fun T' => i₀ ∉ goodS (insert i₀ T')), bernP U' R.wt T'
          ≤ ∑ _y ∈ fwdLeaves G (R.tl i₀) (R.hd i₀) s \ DR, Real.exp (-(A_k / 4)) :=
            hunion.trans (Finset.sum_le_sum fun y hy => hbad_y y hy)
        _ = ((fwdLeaves G (R.tl i₀) (R.hd i₀) s \ DR).card : ℝ) * Real.exp (-(A_k / 4)) := by
            simp
        _ ≤ (d : ℝ) ^ s * Real.exp (-(A_k / 4)) :=
            mul_le_mul_of_nonneg_right hcard_le (Real.exp_pos _).le
        _ ≤ 1 / 2 := hch_bd
    have hgood_ge : 1 / 2 ≤ ∑ T' ∈ U'.powerset.filter (fun T' => i₀ ∈ goodS (insert i₀ T')),
        bernP U' R.wt T' := by linarith
    have hw0i := (hw_I i₀ hi₀).1
    nlinarith
  -- Step (L5) for any `T ⊆ I_out` and `J ⊆ goodS T`
  let Ftilde : ι → (V → Bool) → ℝ := fun i σ => R.F G d sD (maskD DR σ) i
  have hL5_all : ∀ T ⊆ I_out, ∀ J ⊆ goodS T,
      ∑ σ ∈ univ.filter (fun σ => ∀ i ∈ J, Real.exp (-(η * RK)) ≤ |R.F G d sD σ i|),
        SCProb.hcMu G lam σ ≤ Real.exp (-(M * (J.card : ℝ))) := by
    intro T hTU J hJT
    have hJU : J ⊆ I_out := hJT.trans ((hgood_sub T).trans hTU)
    -- Deterministic flip bound `h_J(y)`
    set hJ : V → ℝ := fun y =>
      if y ∈ DR then 0 else Cff * (d : ℝ) ^ (ε * (s : ℝ)) * ∑ i ∈ J, leafL G d R sD i y
    have hhJ0 : ∀ y, 0 ≤ hJ y := fun y => by
      simp only [hJ]; split_ifs
      · exact le_rfl
      · refine mul_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg hd0.le _))
          (Finset.sum_nonneg fun i _ => ?_)
        unfold leafL; split_ifs <;> positivity
    -- Check `|F_i σ - Ftilde i σ| ≤ exp(-η R) / 16 ≤ exp(-η R) / 4`
    have happ_J : ∀ i ∈ J, ∀ σ, |R.F G d sD σ i - Ftilde i σ| ≤ Real.exp (-(η * RK)) / 16 := by
      intro i hi σ
      have hiU := hJU hi
      have hfi := (Finset.mem_filter.1 hiU).2
      have hisc : R.sc i = k := hfi.2.1
      have hi_not_I : i ∉ Iset G d ω R sD := hfi.1
      have hsum_DR : ∑ y ∈ DR, leafL G d R sD i y ≤ Real.exp (-(ω * RK)) := by
        by_contra hgt; push Not at hgt
        apply hi_not_I
        refine Finset.mem_filter.2 ⟨Finset.mem_univ i, ?_⟩
        simpa [DR, RK, hisc] using hgt
      have hsub_eq : R.F G d sD σ i - Ftilde i σ =
          -(fwdOcc G d σ s (R.tl i) (R.hd i) - fwdOcc G d (maskD DR σ) s (R.tl i) (R.hd i)) := by
        simp only [Ftilde, LgRows.F, fwdF, hisc, s]; ring
      rw [hsub_eq, abs_neg]
      have htele := fwdOcc_mask_diff_le G d (hff (R.tl i) (R.hd i) s (hadj_I i hiU) (hball_I i hiU))
        DR σ
      have hrpow_eq : (d : ℝ) ^ (-(1 - ε) * (s : ℝ)) =
          (d : ℝ) ^ (ε * (s : ℝ)) * ((d : ℝ)⁻¹) ^ s := by
        rw [show -(1 - ε) * (s : ℝ) = ε * (s : ℝ) + -(s : ℝ) by ring,
          Real.rpow_add hd0, Real.rpow_neg hd0.le, Real.rpow_natCast, inv_pow]
      have hsum_rew : (∑ y ∈ DR, if y ∈ fwdLeaves G (R.tl i) (R.hd i) s
            then Cff * (d : ℝ) ^ (-(1 - ε) * (s : ℝ)) else 0) =
          Cff * (d : ℝ) ^ (ε * (s : ℝ)) * ∑ y ∈ DR, leafL G d R sD i y := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        unfold leafL; rw [hisc]
        split_ifs
        · rw [hrpow_eq]; ring
        · simp
      rw [hsum_rew] at htele
      calc |fwdOcc G d σ s (R.tl i) (R.hd i) - fwdOcc G d (maskD DR σ) s (R.tl i) (R.hd i)|
          ≤ Cff * (d : ℝ) ^ (ε * (s : ℝ)) * ∑ y ∈ DR, leafL G d R sD i y := htele
        _ ≤ Cff * (d : ℝ) ^ (ε * (s : ℝ)) * Real.exp (-(ω * RK)) :=
            mul_le_mul_of_nonneg_left hsum_DR
              (mul_nonneg (by linarith) (Real.rpow_nonneg hd0.le _))
        _ ≤ Real.exp (-(η * RK)) / 16 := happrox_k s hs_hi
    -- Mean bound `|E Ftilde i| ≤ exp(-η R) / 8`
    have hmean_J : ∀ i ∈ J, |expect (SCProb.hcMu G lam) (Ftilde i)| ≤
        Real.exp (-(η * RK)) / 8 := by
      intro i hi
      have hiU := hJU hi
      have hfi := (Finset.mem_filter.1 hiU).2
      have hL3i := hL3_row i hfi.2.1 hfi.2.2
      calc |expect (SCProb.hcMu G lam) (Ftilde i)|
          ≤ ∑ σ, |SCProb.hcMu G lam σ * Ftilde i σ| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ σ, SCProb.hcMu G lam σ * |Ftilde i σ| :=
            Finset.sum_congr rfl fun σ _ => by rw [abs_mul, abs_of_nonneg (hμ σ)]
        _ ≤ ∑ σ, SCProb.hcMu G lam σ * (|R.F G d sD σ i| + Real.exp (-(η * RK)) / 16) := by
            refine Finset.sum_le_sum fun σ _ => mul_le_mul_of_nonneg_left ?_ (hμ σ)
            have h1 := happ_J i hi σ
            have h2 := abs_add_le (R.F G d sD σ i) (Ftilde i σ - R.F G d sD σ i)
            simp only [add_sub_cancel] at h2
            rw [abs_sub_comm] at h1; linarith
        _ = expect (SCProb.hcMu G lam) (fun σ => |R.F G d sD σ i|) +
              Real.exp (-(η * RK)) / 16 := by
            simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hμ1, one_mul]; rfl
        _ ≤ Real.exp (-(η * RK)) / 8 := by linarith
    -- Flip bound for any signed sum over `J`
    have hflip_J : ∀ (τ : {i // i ∈ J} → Bool) (σ : V → Bool) (y : V),
        |(∑ i : {i // i ∈ J}, (if τ i then (1 : ℝ) else -1) * Ftilde i.1 σ) -
          (∑ i : {i // i ∈ J}, (if τ i then (1 : ℝ) else -1) * Ftilde i.1 (SCProb.flipAt σ y))| ≤
          hJ y := by
      intro τ σ y
      rw [← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      by_cases hyDR : y ∈ DR
      · simp only [hJ, if_pos hyDR, Ftilde, maskD_flip_mem hyDR, sub_self, abs_zero,
          Finset.sum_const_zero, le_rfl]
      · simp only [hJ, if_neg hyDR, Finset.mul_sum]
        rw [← Finset.sum_coe_sort J (fun i => Cff * (d : ℝ) ^ (ε * (s : ℝ)) * leafL G d R sD i y)]
        refine Finset.sum_le_sum fun i _ => ?_
        have hiU := hJU i.2
        have hisc : R.sc i.1 = k := (Finset.mem_filter.1 hiU).2.2.1
        rw [← mul_sub, abs_mul]
        have hsg : |if τ i then (1 : ℝ) else -1| = 1 := by cases τ i <;> norm_num
        rw [hsg, one_mul]
        have hsub : Ftilde i.1 σ - Ftilde i.1 (SCProb.flipAt σ y) =
            -(fwdOcc G d (maskD DR σ) s (R.tl i.1) (R.hd i.1) -
              fwdOcc G d (SCProb.flipAt (maskD DR σ) y) s (R.tl i.1) (R.hd i.1)) := by
          simp only [Ftilde, LgRows.F, fwdF, hisc, s, maskD_flip_not_mem hyDR]; ring
        rw [hsub, abs_neg]
        have hfl := fwdOcc_flip_le G d
          (hff (R.tl i.1) (R.hd i.1) s (hadj_I i.1 hiU) (hball_I i.1 hiU)) (maskD DR σ) y
        refine hfl.trans ?_
        unfold leafL; rw [hisc]
        have hrpow_eq : (d : ℝ) ^ (-(1 - ε) * (s : ℝ)) =
            (d : ℝ) ^ (ε * (s : ℝ)) * ((d : ℝ)⁻¹) ^ s := by
          rw [show -(1 - ε) * (s : ℝ) = ε * (s : ℝ) + -(s : ℝ) by ring,
            Real.rpow_add hd0, Real.rpow_neg hd0.le, Real.rpow_natCast, inv_pow]
        split_ifs
        · rw [hrpow_eq]; ring_nf; exact le_rfl
        · simp
    -- Bound `∑ y, hJ y ^ (4/3)` via `ℓ¹` and `ℓ^∞`
    have h43 : CNL * (Real.exp (9 / 100 * ω * RK)) ^ ((4 : ℝ) / 3) *
        (∑ y, hJ y ^ ((4 : ℝ) / 3)) ≤ (J.card : ℝ) := by
      set Hinf := Cff * (d : ℝ) ^ (ε * (s : ℝ)) * Real.exp (-(ω / 2 * RK))
      have hHinf_nn : 0 ≤ Hinf := mul_nonneg
        (mul_nonneg (by linarith) (Real.rpow_nonneg hd0.le _)) (Real.exp_pos _).le
      have hlinf : ∀ y, hJ y ≤ Hinf := fun y => by
        simp only [hJ]
        split_ifs with hy
        · exact hHinf_nn
        · refine mul_le_mul_of_nonneg_left ?_
            (mul_nonneg (by linarith) (Real.rpow_nonneg hd0.le _))
          refine (Finset.sum_le_sum_of_subset_of_nonneg hJT fun i _ _ => ?_).trans
            (hcol_good' T hTU y hy)
          unfold leafL; split_ifs <;> positivity
      have hl1 : ∑ y, hJ y ≤ Cff * (d : ℝ) ^ (ε * (s : ℝ)) * (J.card : ℝ) := by
        calc ∑ y, hJ y
            ≤ ∑ y, Cff * (d : ℝ) ^ (ε * (s : ℝ)) * ∑ i ∈ J, leafL G d R sD i y := by
              refine Finset.sum_le_sum fun y _ => ?_
              simp only [hJ]; split_ifs
              · refine mul_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg hd0.le _))
                  (Finset.sum_nonneg fun i _ => ?_)
                unfold leafL; split_ifs <;> positivity
              · exact le_rfl
          _ = Cff * (d : ℝ) ^ (ε * (s : ℝ)) * ∑ i ∈ J, ∑ y, leafL G d R sD i y := by
              rw [← Finset.mul_sum, Finset.sum_comm]
          _ = Cff * (d : ℝ) ^ (ε * (s : ℝ)) * (J.card : ℝ) := by
              congr 1
              have h1 : ∀ i ∈ J, ∑ y, leafL G d R sD i y = 1 := fun i hi => by
                have hiU := hJU hi
                have hisc : R.sc i = k := (Finset.mem_filter.1 hiU).2.2.1
                exact sum_leafL_eq_one G d hd R sD (hadj_I i hiU)
                  (by rw [hisc]; exact hball_I i hiU)
              rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hsum43 : ∑ y, hJ y ^ ((4 : ℝ) / 3) ≤
          (Cff * (d : ℝ) ^ (ε * (s : ℝ))) ^ ((4 : ℝ) / 3) * Real.exp (-(ω * RK / 6)) *
            (J.card : ℝ) := by
        have hpt43 : ∀ y, hJ y ^ ((4 : ℝ) / 3) ≤ Hinf ^ ((1 : ℝ) / 3) * hJ y := fun y => by
          have e : (4 : ℝ) / 3 = (1 : ℝ) / 3 + 1 := by norm_num
          by_cases hz : hJ y = 0
          · rw [hz, Real.zero_rpow (by norm_num), mul_zero]
          · have hpos : 0 < hJ y := lt_of_le_of_ne (hhJ0 y) (Ne.symm hz)
            rw [e, Real.rpow_add hpos, Real.rpow_one]
            exact mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow (hhJ0 y) (hlinf y) (by norm_num)) hpos.le
        calc ∑ y, hJ y ^ ((4 : ℝ) / 3)
            ≤ ∑ y, Hinf ^ ((1 : ℝ) / 3) * hJ y := Finset.sum_le_sum fun y _ => hpt43 y
          _ = Hinf ^ ((1 : ℝ) / 3) * ∑ y, hJ y := by rw [← Finset.mul_sum]
          _ ≤ Hinf ^ ((1 : ℝ) / 3) * (Cff * (d : ℝ) ^ (ε * (s : ℝ)) * (J.card : ℝ)) :=
              mul_le_mul_of_nonneg_left hl1 (Real.rpow_nonneg hHinf_nn _)
          _ = (Cff * (d : ℝ) ^ (ε * (s : ℝ))) ^ ((4 : ℝ) / 3) *
                Real.exp (-(ω * RK / 6)) * (J.card : ℝ) := by
              set A := Cff * (d : ℝ) ^ (ε * (s : ℝ))
              have hApos : 0 < A := mul_pos (by linarith) (Real.rpow_pos_of_pos hd0 _)
              have hH : Hinf ^ ((1 : ℝ) / 3) =
                  A ^ ((1 : ℝ) / 3) * Real.exp (-(ω * RK / 6)) := by
                simp only [Hinf, A]
                rw [Real.mul_rpow hApos.le (Real.exp_pos _).le, ← Real.exp_mul]
                congr 2; ring
              rw [hH]
              have hA43 : A ^ ((1 : ℝ) / 3) * A = A ^ ((4 : ℝ) / 3) := by
                calc A ^ ((1 : ℝ) / 3) * A = A ^ ((1 : ℝ) / 3) * A ^ (1 : ℝ) := by rw [Real.rpow_one]
                  _ = A ^ ((4 : ℝ) / 3) := by rw [← Real.rpow_add hApos]; norm_num
              calc A ^ ((1 : ℝ) / 3) * Real.exp (-(ω * RK / 6)) * (A * (J.card : ℝ))
                  = (A ^ ((1 : ℝ) / 3) * A) * Real.exp (-(ω * RK / 6)) * (J.card : ℝ) := by ring
                _ = A ^ ((4 : ℝ) / 3) * Real.exp (-(ω * RK / 6)) * (J.card : ℝ) := by rw [hA43]
      calc CNL * (Real.exp (9 / 100 * ω * RK)) ^ ((4 : ℝ) / 3) * (∑ y, hJ y ^ ((4 : ℝ) / 3))
          ≤ CNL * (Real.exp (9 / 100 * ω * RK)) ^ ((4 : ℝ) / 3) *
              ((Cff * (d : ℝ) ^ (ε * (s : ℝ))) ^ ((4 : ℝ) / 3) *
                Real.exp (-(ω * RK / 6)) * (J.card : ℝ)) :=
            mul_le_mul_of_nonneg_left hsum43
              (mul_nonneg hCNL (Real.rpow_nonneg (Real.exp_pos _).le _))
        _ = (CNL * (Real.exp (9 / 100 * ω * RK)) ^ ((4 : ℝ) / 3) *
              ((Cff * (d : ℝ) ^ (ε * (s : ℝ))) ^ ((4 : ℝ) / 3) * Real.exp (-(ω * RK / 6)))) *
              (J.card : ℝ) := by ring
        _ ≤ 1 * (J.card : ℝ) :=
            mul_le_mul_of_nonneg_right (hnl_k s hs_hi) (Nat.cast_nonneg _)
        _ = (J.card : ℝ) := one_mul _
    exact l5_prob_bound hd G hdeg hlam_sub hCNL (hNL_inst lam hlam_sub) J
      (fun i σ => R.F G d sD σ i) Ftilde hJ hhJ0 (Real.exp_pos _) (Real.exp_pos _)
      (fun i hi σ => (happ_J i hi σ).trans (by linarith [Real.exp_pos (-(η * RK))]))
      hmean_J hflip_J h43 hM_k
  -- Pass from (L5) to the MGF on `goodS T` and average over `T` by Jensen
  set v := 2 * u
  have hv0 : 0 ≤ v := by linarith
  have hvM : v ≤ M / 2 := by linarith
  have hjensen : ∀ σ : V → Bool,
      Real.exp (u * ∑ i ∈ I_out, R.wt i * excInd G d η R sD σ i) ≤
        ∑ T ∈ I_out.powerset, bernP I_out R.wt T *
          Real.exp (v * ∑ i ∈ goodS T, excInd G d η R sD σ i) := by
    intro σ
    have hmean_le : u * ∑ i ∈ I_out, R.wt i * excInd G d η R sD σ i ≤
        ∑ T ∈ I_out.powerset, bernP I_out R.wt T *
          (v * ∑ i ∈ goodS T, excInd G d η R sD σ i) := by
      have hswap : ∑ T ∈ I_out.powerset, bernP I_out R.wt T *
          (v * ∑ i ∈ goodS T, excInd G d η R sD σ i) =
          v * ∑ i ∈ I_out, (∑ T ∈ I_out.powerset.filter (fun T => i ∈ goodS T), bernP I_out R.wt T) *
            excInd G d η R sD σ i := by
        have e1 : ∀ T ∈ I_out.powerset,
            ∑ i ∈ goodS T, excInd G d η R sD σ i =
            ∑ i ∈ I_out, if i ∈ goodS T then excInd G d η R sD σ i else 0 := fun T hT => by
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
            Finset.inter_eq_right.2 ((hgood_sub T).trans (Finset.mem_powerset.1 hT))]
        calc ∑ T ∈ I_out.powerset, bernP I_out R.wt T * (v * ∑ i ∈ goodS T, excInd G d η R sD σ i)
            = v * ∑ T ∈ I_out.powerset, ∑ i ∈ I_out,
                bernP I_out R.wt T * (if i ∈ goodS T then excInd G d η R sD σ i else 0) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun T hT => ?_
              rw [e1 T hT, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
              exact Finset.sum_congr rfl fun i _ => by ring
          _ = v * ∑ i ∈ I_out, ∑ T ∈ I_out.powerset,
                if i ∈ goodS T then bernP I_out R.wt T * excInd G d η R sD σ i else 0 := by
              congr 1; rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun T _ => by
                split_ifs <;> ring
          _ = _ := by
              congr 1; refine Finset.sum_congr rfl fun i _ => ?_
              rw [← Finset.sum_filter, ← Finset.sum_mul]
      rw [hswap]
      have : u * ∑ i ∈ I_out, R.wt i * excInd G d η R sD σ i =
          v * ∑ i ∈ I_out, (R.wt i / 2) * excInd G d η R sD σ i := by
        rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by simp only [v]; ring
      rw [this]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi => ?_) hv0
      have he0 : 0 ≤ excInd G d η R sD σ i := by unfold excInd; split_ifs <;> norm_num
      exact mul_le_mul_of_nonneg_right (hsel_prob i hi) he0
    calc Real.exp (u * ∑ i ∈ I_out, R.wt i * excInd G d η R sD σ i)
        ≤ Real.exp (∑ T ∈ I_out.powerset, bernP I_out R.wt T *
            (v * ∑ i ∈ goodS T, excInd G d η R sD σ i)) := Real.exp_le_exp.2 hmean_le
      _ ≤ ∑ T ∈ I_out.powerset, bernP I_out R.wt T *
            Real.exp (v * ∑ i ∈ goodS T, excInd G d η R sD σ i) :=
          convexOn_exp.map_sum_le (fun T hT => bernP_nonneg hw_I (Finset.mem_powerset.1 hT))
            (bernP_sum_one I_out R.wt) (fun _ _ => Set.mem_univ _)
  -- Average over `σ` and swap sums
  set a := v * Real.exp (-(M / 2))
  have ha0 : 0 ≤ a := mul_nonneg hv0 (Real.exp_pos _).le
  have ha1 : a ≤ 1 := by
    have h1 : M / 2 ≤ Real.exp (M / 2) := by linarith [Real.add_one_le_exp (M / 2)]
    calc a ≤ (M / 2) * Real.exp (-(M / 2)) :=
          mul_le_mul_of_nonneg_right hvM (Real.exp_pos _).le
      _ ≤ Real.exp (M / 2) * Real.exp (-(M / 2)) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hE_le : ∑ σ, SCProb.hcMu G lam σ *
      Real.exp (u * ∑ i ∈ I_out, R.wt i * excInd G d η R sD σ i) ≤
      Real.exp ((Real.exp a - 1) * ∑ i ∈ I_out, R.wt i) := by
    calc ∑ σ, SCProb.hcMu G lam σ *
          Real.exp (u * ∑ i ∈ I_out, R.wt i * excInd G d η R sD σ i)
        ≤ ∑ σ, SCProb.hcMu G lam σ *
            (∑ T ∈ I_out.powerset, bernP I_out R.wt T *
              Real.exp (v * ∑ i ∈ goodS T, excInd G d η R sD σ i)) :=
          Finset.sum_le_sum fun σ _ => mul_le_mul_of_nonneg_left (hjensen σ) (hμ σ)
      _ = ∑ T ∈ I_out.powerset, bernP I_out R.wt T *
            ∑ σ, SCProb.hcMu G lam σ *
              Real.exp (v * ∑ i ∈ goodS T, excInd G d η R sD σ i) := by
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun T _ => Finset.sum_congr rfl fun σ _ => by ring
      _ ≤ ∑ T ∈ I_out.powerset, bernP I_out R.wt T * Real.exp (a * ((T ∩ I_out).card : ℝ)) := by
          refine Finset.sum_le_sum fun T hT => ?_
          have hTU := Finset.mem_powerset.1 hT
          refine mul_le_mul_of_nonneg_left ?_ (bernP_nonneg hw_I hTU)
          have hmgf_T := mgf_good_set_le hμ (goodS T)
            (fun i σ => Real.exp (-(η * RK)) ≤ |R.F G d sD σ i|) hv0 hvM
            (fun J hJ => by convert hL5_all T hTU J hJ)
          have hcongr : ∀ σ, ∑ i ∈ goodS T, excInd G d η R sD σ i =
              ∑ i ∈ goodS T, if Real.exp (-(η * RK)) ≤ |R.F G d sD σ i| then (1 : ℝ) else 0 := by
            intro σ
            refine Finset.sum_congr rfl fun i hi => ?_
            have hiU := hTU (hgood_sub T hi)
            have hisc : R.sc i = k := (Finset.mem_filter.1 hiU).2.2.1
            unfold excInd; rw [hisc]
          simp_rw [hcongr]
          refine hmgf_T.trans (Real.exp_le_exp.2 ?_)
          rw [Finset.inter_eq_left.2 hTU]
          have hcard_le : ((goodS T).card : ℝ) ≤ (T.card : ℝ) := by
            exact_mod_cast Finset.card_le_card (hgood_sub T)
          exact mul_le_mul_of_nonneg_left hcard_le ha0
      _ ≤ Real.exp ((Real.exp a - 1) * ∑ i ∈ I_out, R.wt i) :=
          bernP_exp_card_inter_le (Finset.Subset.refl I_out) hw_I a
  -- Take `Real.log` and bound `e^a - 1 ≤ 3 a = 6 u exp(-M/2)`
  have hpos := sum_mu_exp_pos hμ hμ1 (fun σ => u * ∑ i ∈ I_out, R.wt i * excInd G d η R sD σ i)
  have hea_le : Real.exp a - 1 ≤ 3 * a := by
    have h1 := exp_sub_one_le_mul_exp ha0
    have h2 : Real.exp a ≤ 3 := (Real.exp_le_exp.2 ha1).trans (by linarith [Real.exp_one_lt_d9])
    nlinarith
  have hsub_wt : ∑ i ∈ I_out, R.wt i ≤ ∑ i ∈ univ.filter (fun i => R.sc i = k), R.wt i :=
    Finset.sum_le_sum_of_subset_of_nonneg (fun i hi => by
      simp only [I_out, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hi.2.1)
      fun i _ _ => hw0 i
  have hwt_nn : 0 ≤ ∑ i ∈ I_out, R.wt i := Finset.sum_nonneg fun i _ => hw0 i
  calc Real.log (∑ σ, SCProb.hcMu G lam σ *
          Real.exp (u * ∑ i ∈ I_out, R.wt i * excInd G d η R sD σ i))
      ≤ (Real.exp a - 1) * ∑ i ∈ I_out, R.wt i := (Real.log_le_iff_le_exp hpos).2 hE_le
    _ ≤ (3 * a) * ∑ i ∈ I_out, R.wt i := mul_le_mul_of_nonneg_right hea_le hwt_nn
    _ ≤ (3 * a) * ∑ i ∈ univ.filter (fun i => R.sc i = k), R.wt i :=
        mul_le_mul_of_nonneg_left hsub_wt (by linarith)
    _ = 6 * u * Real.exp (-(M / 2)) * ∑ i ∈ univ.filter (fun i => R.sc i = k), R.wt i := by
        simp only [a, v]; ring

/-! ## Threshold algebra helpers (separated for fast elaboration) -/

lemma thr_app_bound {d Cs s k : ℕ} (hd_pos : (0 : ℝ) < d) {ω η Cff : ℝ}
    (hω0 : 0 < ω) (hCff : 1 ≤ Cff) (hη_ω : η ≤ ω / 100)
    (hLd_pos : 0 < Real.log (d : ℝ))
    (hs : s ≤ 3 * 2 ^ k + Cs)
    (hR : 16 * Cff * (d : ℝ) ^ (ω / (120 * Real.log (d : ℝ)) * (Cs : ℝ)) / (ω / 2) ≤ (2 : ℝ) ^ k) :
    Cff * (d : ℝ) ^ (ω / (120 * Real.log (d : ℝ)) * (s : ℝ)) * Real.exp (-(ω * (2 : ℝ) ^ k)) ≤
      Real.exp (-(η * (2 : ℝ) ^ k)) / 16 := by
  set Ld := Real.log (d : ℝ)
  set ε := ω / (120 * Ld)
  set RK : ℝ := (2 : ℝ) ^ k
  set Dcs := (d : ℝ) ^ (ε * (Cs : ℝ))
  have hs_r : (s : ℝ) ≤ 3 * RK + (Cs : ℝ) := by
    show (s : ℝ) ≤ 3 * (2 : ℝ) ^ k + (Cs : ℝ); exact_mod_cast hs
  have hd_pow : (d : ℝ) ^ (ε * (s : ℝ)) ≤ Dcs * Real.exp (ω / 40 * RK) := by
    have e1 : (d : ℝ) ^ (ε * (s : ℝ)) = Real.exp (ε * Ld * (s : ℝ)) := by
      rw [Real.rpow_def_of_pos hd_pos]; congr 1; ring
    have e2 : Dcs = Real.exp (ε * Ld * (Cs : ℝ)) := by
      simp only [Dcs]; rw [Real.rpow_def_of_pos hd_pos]; congr 1; ring
    rw [e1, e2, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have hεLd : ε * Ld = ω / 120 := by simp only [ε]; field_simp
    rw [hεLd]; nlinarith
  have h16 : 16 * Cff * Dcs ≤ Real.exp (ω / 2 * RK) := by
    have := (div_le_iff₀ (show (0 : ℝ) < ω / 2 by positivity)).1 hR
    linarith [Real.add_one_le_exp (ω / 2 * RK)]
  have hRK0 : 0 ≤ RK := by positivity
  have hDcs0 : 0 ≤ Dcs := Real.rpow_nonneg hd_pos.le _
  calc Cff * (d : ℝ) ^ (ε * (s : ℝ)) * Real.exp (-(ω * RK))
      ≤ Cff * (Dcs * Real.exp (ω / 40 * RK)) * Real.exp (-(ω * RK)) := by gcongr
    _ = ((16 * Cff * Dcs) * Real.exp (-(ω / 2 * RK))) *
          Real.exp (-((ω - ω / 40 - ω / 2) * RK)) / 16 := by
        have hexp : Real.exp (ω / 40 * RK) * Real.exp (-(ω * RK)) =
            Real.exp (-(ω / 2 * RK)) * Real.exp (-((ω - ω / 40 - ω / 2) * RK)) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
        calc Cff * (Dcs * Real.exp (ω / 40 * RK)) * Real.exp (-(ω * RK))
            = Cff * Dcs * (Real.exp (ω / 40 * RK) * Real.exp (-(ω * RK))) := by ring
          _ = Cff * Dcs * (Real.exp (-(ω / 2 * RK)) * Real.exp (-((ω - ω / 40 - ω / 2) * RK))) := by
              rw [hexp]
          _ = _ := by ring
    _ ≤ (Real.exp (ω / 2 * RK) * Real.exp (-(ω / 2 * RK))) *
          Real.exp (-((ω - ω / 40 - ω / 2) * RK)) / 16 := by gcongr
    _ = Real.exp (-((ω - ω / 40 - ω / 2) * RK)) / 16 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    _ ≤ Real.exp (-(η * RK)) / 16 := by gcongr; nlinarith

lemma thr_chern_bound {d Cs s k : ℕ} (hd_pos : (0 : ℝ) < d) {ω : ℝ}
    (hω0 : 0 < ω) (hLd_pos : 0 < Real.log (d : ℝ)) (hω1 : ω ≤ Real.log (d : ℝ) / 4)
    (hs1 : 2 ^ k ≤ s + Cs) (hs2 : s ≤ 3 * 2 ^ k + Cs)
    (hR_2Cs : 2 * (Cs : ℝ) ≤ (2 : ℝ) ^ k) (hR_4 : (4 : ℝ) ≤ (2 : ℝ) ^ k)
    (hR_exp8 : 8 / (ω / 2) ≤ (2 : ℝ) ^ k)
    (hR_ch : 32 * Real.exp (Real.log (d : ℝ) * (Cs : ℝ)) * (4 * Real.log (d : ℝ) + 1) /
      (Real.log (d : ℝ) ^ 2) ≤ (2 : ℝ) ^ k) :
    4 ≤ (d : ℝ) ^ s * Real.exp (-(ω / 2 * (2 : ℝ) ^ k)) ∧
    8 ≤ Real.exp (ω / 2 * (2 : ℝ) ^ k) ∧
    (d : ℝ) ^ s * Real.exp (-((d : ℝ) ^ s * Real.exp (-(ω / 2 * (2 : ℝ) ^ k)) / 4)) ≤ 1 / 2 := by
  set Ld := Real.log (d : ℝ)
  set RK : ℝ := (2 : ℝ) ^ k
  have hRK_pos : 0 < RK := by positivity
  have hs1_r : RK - (Cs : ℝ) ≤ (s : ℝ) := by
    have : (2 : ℝ) ^ k ≤ (s : ℝ) + (Cs : ℝ) := by exact_mod_cast hs1
    linarith
  have hs2_r : (s : ℝ) ≤ 4 * RK := by
    have : (s : ℝ) ≤ 3 * (2 : ℝ) ^ k + (Cs : ℝ) := by exact_mod_cast hs2
    linarith
  have hA_lb : Real.exp (-(Ld * (Cs : ℝ))) * Real.exp (Ld / 2 * RK) ≤
      (d : ℝ) ^ s * Real.exp (-(ω / 2 * RK)) := by
    have ed : (d : ℝ) ^ s = Real.exp (Ld * (s : ℝ)) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos hd_pos]
    rw [ed, ← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by nlinarith)
  have hquad : (Ld / 2 * RK) ^ 2 / 2 ≤ Real.exp (Ld / 2 * RK) := by
    have := Real.quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ Ld / 2 * RK by positivity)
    nlinarith
  have hA_quad : Real.exp (-(Ld * (Cs : ℝ))) * ((Ld / 2 * RK) ^ 2 / 2) ≤
      (d : ℝ) ^ s * Real.exp (-(ω / 2 * RK)) :=
    (mul_le_mul_of_nonneg_left hquad (Real.exp_pos _).le).trans hA_lb
  have hR_ch' : 32 * Real.exp (Ld * (Cs : ℝ)) * (4 * Ld + 1) ≤ Ld ^ 2 * RK := by
    have := (div_le_iff₀ (show (0 : ℝ) < Ld ^ 2 by positivity)).1 hR_ch; linarith
  have hA_div4 : 4 * Ld * RK + 1 ≤ (d : ℝ) ^ s * Real.exp (-(ω / 2 * RK)) / 4 := by
    have hstep1 : 4 * Ld * RK + 1 ≤ (4 * Ld + 1) * RK := by nlinarith
    have hstep2 : (4 * Ld + 1) * RK ≤
        Real.exp (-(Ld * (Cs : ℝ))) * ((Ld / 2 * RK) ^ 2 / 2) / 4 := by
      have hepos := Real.exp_pos (Ld * (Cs : ℝ))
      have hmul : 32 * Real.exp (Ld * (Cs : ℝ)) * ((4 * Ld + 1) * RK) ≤ Ld ^ 2 * RK ^ 2 := by
        nlinarith
      have hdiv : ((4 * Ld + 1) * RK) * Real.exp (Ld * (Cs : ℝ)) ≤ (Ld / 2 * RK) ^ 2 / 2 / 4 := by
        nlinarith
      rw [Real.exp_neg]
      have h1 := (le_div_iff₀ hepos).2 hdiv
      calc (4 * Ld + 1) * RK ≤ (Ld / 2 * RK) ^ 2 / 2 / 4 / Real.exp (Ld * (Cs : ℝ)) := h1
        _ = (Real.exp (Ld * (Cs : ℝ)))⁻¹ * ((Ld / 2 * RK) ^ 2 / 2) / 4 := by ring
    linarith
  refine ⟨by nlinarith, ?_, ?_⟩
  · have := (div_le_iff₀ (show (0 : ℝ) < ω / 2 by positivity)).1 hR_exp8
    linarith [Real.add_one_le_exp (ω / 2 * RK)]
  · have ed : (d : ℝ) ^ s = Real.exp (Ld * (s : ℝ)) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos hd_pos]
    have hmul_eq : (d : ℝ) ^ s * Real.exp (-((d : ℝ) ^ s * Real.exp (-(ω / 2 * RK)) / 4)) =
        Real.exp (Ld * (s : ℝ) - (d : ℝ) ^ s * Real.exp (-(ω / 2 * RK)) / 4) := by
      rw [sub_eq_add_neg, Real.exp_add, ← ed]
    rw [hmul_eq]
    have h12 : (1 / 2 : ℝ) = Real.exp (-Real.log 2) := by
      rw [Real.exp_neg, Real.exp_log (by norm_num)]; ring
    rw [h12]
    refine Real.exp_le_exp.2 ?_
    have hlog2 := log_two_le_one
    nlinarith

lemma thr_nl_bound {d Cs s k : ℕ} (hd_pos : (0 : ℝ) < d) {ω Cff CNL : ℝ}
    (hω0 : 0 < ω) (hCff : 1 ≤ Cff) (hCNL : 0 ≤ CNL)
    (hLd_pos : 0 < Real.log (d : ℝ))
    (hs : s ≤ 3 * 2 ^ k + Cs)
    (hR_nl : CNL * (Cff * (d : ℝ) ^ (ω / (120 * Real.log (d : ℝ)) * (Cs : ℝ))) ^ ((4 : ℝ) / 3) /
      (ω / 75) ≤ (2 : ℝ) ^ k) :
    CNL * (Real.exp (9 / 100 * ω * (2 : ℝ) ^ k)) ^ ((4 : ℝ) / 3) *
      ((Cff * (d : ℝ) ^ (ω / (120 * Real.log (d : ℝ)) * (s : ℝ))) ^ ((4 : ℝ) / 3) *
        Real.exp (-(ω * (2 : ℝ) ^ k / 6))) ≤ 1 := by
  set Ld := Real.log (d : ℝ)
  set ε := ω / (120 * Ld)
  set RK : ℝ := (2 : ℝ) ^ k
  set Dcs := (d : ℝ) ^ (ε * (Cs : ℝ))
  have hDcs_pos : 0 < Dcs := Real.rpow_pos_of_pos hd_pos _
  have hs_r : (s : ℝ) ≤ 3 * RK + (Cs : ℝ) := by
    show (s : ℝ) ≤ 3 * (2 : ℝ) ^ k + (Cs : ℝ); exact_mod_cast hs
  have hd_pow : (d : ℝ) ^ (ε * (s : ℝ)) ≤ Dcs * Real.exp (ω / 40 * RK) := by
    have e1 : (d : ℝ) ^ (ε * (s : ℝ)) = Real.exp (ε * Ld * (s : ℝ)) := by
      rw [Real.rpow_def_of_pos hd_pos]; congr 1; ring
    have e2 : Dcs = Real.exp (ε * Ld * (Cs : ℝ)) := by
      simp only [Dcs]; rw [Real.rpow_def_of_pos hd_pos]; congr 1; ring
    rw [e1, e2, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have hεLd : ε * Ld = ω / 120 := by simp only [ε]; field_simp
    rw [hεLd]; nlinarith
  have hpow43 : (Cff * (d : ℝ) ^ (ε * (s : ℝ))) ^ ((4 : ℝ) / 3) ≤
      (Cff * Dcs) ^ ((4 : ℝ) / 3) * Real.exp (ω / 30 * RK) := by
    calc (Cff * (d : ℝ) ^ (ε * (s : ℝ))) ^ ((4 : ℝ) / 3)
        ≤ (Cff * (Dcs * Real.exp (ω / 40 * RK))) ^ ((4 : ℝ) / 3) := by gcongr
      _ = ((Cff * Dcs) * Real.exp (ω / 40 * RK)) ^ ((4 : ℝ) / 3) := by ring_nf
      _ = (Cff * Dcs) ^ ((4 : ℝ) / 3) * (Real.exp (ω / 40 * RK)) ^ ((4 : ℝ) / 3) :=
          Real.mul_rpow (mul_nonneg (by linarith) hDcs_pos.le) (Real.exp_pos _).le
      _ = (Cff * Dcs) ^ ((4 : ℝ) / 3) * Real.exp (ω / 30 * RK) := by
          rw [← Real.exp_mul]; congr 2; ring
  have hθ43 : (Real.exp (9 / 100 * ω * RK)) ^ ((4 : ℝ) / 3) = Real.exp (12 / 100 * ω * RK) := by
    rw [← Real.exp_mul]; congr 1; ring
  have hC_exp : CNL * (Cff * Dcs) ^ ((4 : ℝ) / 3) ≤ Real.exp (ω / 75 * RK) := by
    have := (div_le_iff₀ (show (0 : ℝ) < ω / 75 by positivity)).1 hR_nl
    linarith [Real.add_one_le_exp (ω / 75 * RK)]
  rw [hθ43]
  calc CNL * Real.exp (12 / 100 * ω * RK) *
        ((Cff * (d : ℝ) ^ (ε * (s : ℝ))) ^ ((4 : ℝ) / 3) * Real.exp (-(ω * RK / 6)))
      ≤ CNL * Real.exp (12 / 100 * ω * RK) *
        ((Cff * Dcs) ^ ((4 : ℝ) / 3) * Real.exp (ω / 30 * RK) * Real.exp (-(ω * RK / 6))) := by
        gcongr
    _ = (CNL * (Cff * Dcs) ^ ((4 : ℝ) / 3)) * Real.exp (-(ω / 75 * RK)) := by
        have eexp : Real.exp (12 / 100 * ω * RK) *
            (Real.exp (ω / 30 * RK) * Real.exp (-(ω * RK / 6))) = Real.exp (-(ω / 75 * RK)) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
        calc _ = (CNL * (Cff * Dcs) ^ ((4 : ℝ) / 3)) *
              (Real.exp (12 / 100 * ω * RK) *
                (Real.exp (ω / 30 * RK) * Real.exp (-(ω * RK / 6)))) := by ring
          _ = _ := by rw [eexp]
    _ ≤ Real.exp (ω / 75 * RK) * Real.exp (-(ω / 75 * RK)) :=
        mul_le_mul_of_nonneg_right hC_exp (Real.exp_pos _).le
    _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]

lemma thr_L3_exp_bound {k : ℕ} {s : ℕ} {c₂ CL3 η : ℝ}
    (hc₂ : 0 < c₂) (hCL3 : 0 ≤ CL3) (hη_c2 : η ≤ c₂ / 4)
    (hs_half : (2 : ℝ) ^ k / 2 ≤ (s : ℝ))
    (hR_L3 : 16 * CL3 / (c₂ / 4) ≤ (2 : ℝ) ^ k) :
    CL3 * Real.exp (-(c₂ * (s : ℝ))) ≤ Real.exp (-(η * (2 : ℝ) ^ k)) / 16 := by
  set RK : ℝ := (2 : ℝ) ^ k
  have hRK0 : 0 ≤ RK := by positivity
  have hexp_s : Real.exp (-(c₂ * (s : ℝ))) ≤ Real.exp (-(c₂ / 2 * RK)) :=
    Real.exp_le_exp.2 (by nlinarith)
  have hexp_16 : 16 * CL3 ≤ Real.exp (c₂ / 4 * RK) := by
    have := (div_le_iff₀ (show (0 : ℝ) < c₂ / 4 by positivity)).1 hR_L3
    linarith [Real.add_one_le_exp (c₂ / 4 * RK)]
  calc CL3 * Real.exp (-(c₂ * (s : ℝ)))
      ≤ CL3 * Real.exp (-(c₂ / 2 * RK)) := mul_le_mul_of_nonneg_left hexp_s hCL3
    _ = ((16 * CL3) * Real.exp (-(c₂ / 4 * RK))) * Real.exp (-(c₂ / 4 * RK)) / 16 := by
        have hexp : Real.exp (-(c₂ / 2 * RK)) =
            Real.exp (-(c₂ / 4 * RK)) * Real.exp (-(c₂ / 4 * RK)) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [hexp]; ring
    _ ≤ (Real.exp (c₂ / 4 * RK) * Real.exp (-(c₂ / 4 * RK))) * Real.exp (-(c₂ / 4 * RK)) / 16 := by
        gcongr
    _ = Real.exp (-(c₂ / 4 * RK)) / 16 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    _ ≤ Real.exp (-(η * RK)) / 16 := by gcongr

/-- One-scale (L6) + `[CHARGE]` + tail bound, packaged without `R_thr` in context. -/
lemma l6_scale_charged {d : ℕ} (hd : 2 ≤ d)
    {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v ≤ d + 1)
    {lamLo κ Cbias ω η b₀ ε Cff CL3 CNL c₂ : ℝ} {Cs B : ℕ}
    {K C₂ Ch c₀ Cqb Cch : ℝ}
    (hlo : 0 < lamLo) (hκ : 0 < κ) (hCb : 0 ≤ Cbias)
    (hω0 : 0 < ω) (hω1 : ω ≤ Real.log (d : ℝ) / 4)
    (hη0 : 0 < η) (hη_ω : η ≤ ω / 100) (hη_c2 : η ≤ c₂ / 4)
    (hc₂ : 0 < c₂) (hb₀ : b₀ = ω / 25) (hε : ε = ω / (120 * Real.log (d : ℝ)))
    (hCff : 1 ≤ Cff) (hCL3 : 0 ≤ CL3) (hCNL : 0 ≤ CNL)
    (hK : 0 < K) (hC₂ : 0 ≤ C₂) (hc₀ : 0 < c₀) (hCch : 0 ≤ Cch)
    (hff : ∀ (a z : V) (s : ℕ), G.Adj a z → SCCutsPre.FullBall G d z s →
      ∀ (σ : V → Bool) (y : V),
        |fwdOcc G d (Function.update σ y true) s a z -
            fwdOcc G d (Function.update σ y false) s a z| ≤
          if y ∈ fwdLeaves G a z s then Cff * (d : ℝ) ^ (-(1 - ε) * (s : ℝ)) else 0)
    (hNL_inst : ∀ (lam : V → ℝ), IsSubcrit d lam →
      ∀ (B : (V → Bool) → ℝ) (h : V → ℝ), (∀ x, 0 ≤ h x) → IsFlipBound G lam B h →
        centLogMGF (SCProb.hcMu G lam) B ≤ CNL * ∑ x, h x ^ ((4 : ℝ) / 3))
    (hL3_inst : ∀ (lam : V → ℝ), SCCutsPre.LamOK d lamLo lam →
      ∀ (a z : V) (s : ℕ), G.Adj a z → 1 ≤ s → SCCutsPre.FullBall G d z (2 * s) →
        CritBranch G d lamLo lam a z s →
        BiasOK G d lam a z ⌊(1 / 16 : ℝ) * (s : ℝ)⌋₊ (Cbias * Real.exp (-(κ / 4 * (s : ℝ)))) →
        ∀ j ≤ ⌊(1 / 16 : ℝ) * (s : ℝ)⌋₊, ∀ γ ∈ fwdPaths G a z j,
          SCPositive.expect (SCProb.hcMu G lam) (fun σ => |fwdF G d σ (s - j) (γ.getD j a) (γ.getLastD a)|) ≤
            CL3 * Real.exp (-(c₂ * (s : ℝ))))
    {h W : V → ℝ} (hh : ∀ x, 0 ≤ h x ∧ h x ≤ Ch) (hW : ∀ x, 0 ≤ W x)
    {P : List V} {lam : V → ℝ} (hlam : SCCutsPre.LamOK d lamLo lam)
    {ι : Type} [Fintype ι] [DecidableEq ι] (R : LgRows ι V) (sD : ℕ → ℕ)
    {Cov Nov m : ℕ}
    (hHyp : LgHyp G d lamLo κ Cbias Cs K C₂ c₀ B Cov Nov m h W P lam R sD)
    (k : ℕ) (hk2 : 2 ≤ k)
    (hqb : ∀ z, SCTransport.q4Maj G d c₀ B h W (SCTransport.retSet G d K c₀ h W (SCTransport.setA G P) k) k z ≤
      Cqb * K * (1 / 2 : ℝ) ^ k)
    (hch : ∑ i ∈ univ.filter (fun i => R.sc i = k), R.wt i ≤
      Cch * (d : ℝ) ^ ((2 : ℝ) ^ (k + 1) / c₀) * (zL G d K h P + ∑ x, W x))
    (hR_2Cs : 2 * (Cs : ℝ) ≤ (2 : ℝ) ^ k)
    (hR_4 : (4 : ℝ) ≤ (2 : ℝ) ^ k)
    (hR_wt : C₂ * Cqb * K ≤ (2 : ℝ) ^ k)
    (hR_app : 16 * Cff * (d : ℝ) ^ (ε * (Cs : ℝ)) / (ω / 2) ≤ (2 : ℝ) ^ k)
    (hR_L3 : 16 * CL3 / (c₂ / 4) ≤ (2 : ℝ) ^ k)
    (hR_exp8 : 8 / (ω / 2) ≤ (2 : ℝ) ^ k)
    (hR_ch : 32 * Real.exp (Real.log (d : ℝ) * (Cs : ℝ)) * (4 * Real.log (d : ℝ) + 1) /
      (Real.log (d : ℝ) ^ 2) ≤ (2 : ℝ) ^ k)
    (hR_nl : CNL * (Cff * (d : ℝ) ^ (ε * (Cs : ℝ))) ^ ((4 : ℝ) / 3) / (ω / 75) ≤ (2 : ℝ) ^ k)
    (hR_b0 : 5 / b₀ ≤ (2 : ℝ) ^ k)
    (hR_u : 16 / (b₀ ^ 2) ≤ (2 : ℝ) ^ k)
    (hR_tail : 4 / (b₀ ^ 2) * (2 * Real.log (d : ℝ) / c₀ + 1) ≤ (2 : ℝ) ^ k) :
    (1 / 2 : ℝ) ^ (k + 1) *
      Real.log (∑ σ, SCProb.hcMu G lam σ * Real.exp ((2 : ℝ) ^ (k + 1) *
        ∑ i ∈ univ.filter (fun i => i ∉ Iset G d ω R sD ∧ R.sc i = k),
          R.wt i * excInd G d η R sD σ i)) ≤
      6 * Cch * (zL G d K h P + ∑ x, W x) * (1 / 2 : ℝ) ^ k := by
  have hd_gt1 : (1 : ℝ) < d := by exact_mod_cast (by omega : 1 < d)
  have hd_pos : (0 : ℝ) < d := by linarith
  have hLd_pos : 0 < Real.log (d : ℝ) := Real.log_pos hd_gt1
  have hb₀_pos : 0 < b₀ := by rw [hb₀]; positivity
  have hε_pos : 0 < ε := by rw [hε]; positivity
  have hRK_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hw0 : ∀ i, 0 ≤ R.wt i := fun i => (hHyp.1.1 i).1
  have hw1_k : ∀ i, R.sc i = k → R.wt i ≤ 1 := by
    intro i hisc
    have hle_sum : R.wt i ≤ ∑ j ∈ univ.filter (fun j => R.org j = R.org i ∧ R.sc j = k), R.wt j :=
      Finset.single_le_sum (fun j _ => hw0 j) (Finset.mem_filter.2 ⟨Finset.mem_univ i, rfl, hisc⟩)
    have h1 : R.wt i ≤ C₂ * (Cqb * K * (1 / 2 : ℝ) ^ k) :=
      hle_sum.trans ((hHyp.1.2 k (R.org i)).trans (mul_le_mul_of_nonneg_left (hqb (R.org i)) hC₂))
    have h2 : C₂ * (Cqb * K * (1 / 2 : ℝ) ^ k) = (C₂ * Cqb * K) / (2 : ℝ) ^ k := by
      rw [one_div, inv_pow, div_eq_mul_inv]; ring
    rw [h2] at h1
    exact h1.trans ((div_le_one hRK_pos).2 hR_wt)
  have hL3_k : ∀ i, R.sc i = k → 0 < R.wt i →
      SCPositive.expect (SCProb.hcMu G lam) (fun σ => |R.F G d sD σ i|) ≤
        Real.exp (-(η * (2 : ℝ) ^ k)) / 16 := by
    intro i hisc hwi
    have hg := hHyp.2.1 i hwi
    have hl := hHyp.2.2.1 i hwi
    rw [hisc] at hg hl
    set s := sD k
    have hs4 : (s : ℝ) ≤ 4 * (2 : ℝ) ^ k := by
      have h1 : (s : ℝ) ≤ 3 * (2 : ℝ) ^ k + (Cs : ℝ) := by exact_mod_cast hg.2.2.2.1
      linarith
    have hs_half : (2 : ℝ) ^ k / 2 ≤ (s : ℝ) := by
      have h1 : (2 : ℝ) ^ k ≤ (s : ℝ) + (Cs : ℝ) := by exact_mod_cast hg.2.2.1
      linarith
    have hball2 : SCCutsPre.FullBall G d (R.hd i) (2 * s) :=
      fullBall_mono_aux hg.2.2.2.2 (by omega)
    have hbias : BiasOK G d lam (R.tl i) (R.hd i) ⌊(1 / 16 : ℝ) * (s : ℝ)⌋₊
        (Cbias * Real.exp (-(κ / 4 * (s : ℝ)))) := by
      intro j hj γ hγ
      have hfl : ⌊(1 / 16 : ℝ) * (s : ℝ)⌋₊ ≤ 2 ^ k / 4 := by
        have hdvd : 4 ∣ 2 ^ k := by rw [show k = (k - 2) + 2 by omega, pow_add]; norm_num
        have hdiv4 : ((2 : ℝ) ^ k) / 4 = ((2 ^ k / 4 : ℕ) : ℝ) := by
          rw [Nat.cast_div hdvd (by norm_num)]; norm_num
        exact Nat.floor_le_of_le (by rw [← hdiv4]; linarith)
      exact (hl.2 j (hj.trans hfl) γ hγ).trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith only [hκ, hs4])) hCb)
    have h0_fwd : [R.tl i, R.hd i] ∈ fwdPaths G (R.tl i) (R.hd i) 0 := by
      unfold fwdPaths
      exact Finset.mem_filter.2 ⟨mem_pfrom.2 ⟨rfl, by simp [hg.1.ne],
        List.isChain_cons_cons.2 ⟨hg.1, List.isChain_singleton _⟩⟩, rfl, rfl⟩
    have hl3 := hL3_inst lam hlam (R.tl i) (R.hd i) s hg.1 hg.2.1 hball2 hl.1 hbias
      0 (Nat.zero_le _) [R.tl i, R.hd i] h0_fwd
    simp only [Nat.sub_zero, List.getD_cons_zero, List.getLastD_cons, List.getLastD_nil] at hl3
    have heq_F : (fun σ => |R.F G d sD σ i|) = (fun σ => |fwdF G d σ s (R.tl i) (R.hd i)|) := by
      funext σ; simp [LgRows.F, hisc, s]
    rw [heq_F]
    exact hl3.trans (thr_L3_exp_bound hc₂ hCL3 hη_c2 hs_half hR_L3)
  have happ_k : ∀ s : ℕ, s ≤ 3 * 2 ^ k + Cs →
      Cff * (d : ℝ) ^ (ε * (s : ℝ)) * Real.exp (-(ω * (2 : ℝ) ^ k)) ≤
        Real.exp (-(η * (2 : ℝ) ^ k)) / 16 := by
    intro s hs; subst hε; exact thr_app_bound hd_pos hω0 hCff hη_ω hLd_pos hs hR_app
  have hch_k : ∀ s : ℕ, 2 ^ k ≤ s + Cs → s ≤ 3 * 2 ^ k + Cs →
      4 ≤ (d : ℝ) ^ s * Real.exp (-(ω / 2 * (2 : ℝ) ^ k)) ∧
      8 ≤ Real.exp (ω / 2 * (2 : ℝ) ^ k) ∧
      (d : ℝ) ^ s * Real.exp (-((d : ℝ) ^ s * Real.exp (-(ω / 2 * (2 : ℝ) ^ k)) / 4)) ≤ 1 / 2 :=
    fun s hs1 hs2 => thr_chern_bound hd_pos hω0 hLd_pos hω1 hs1 hs2 hR_2Cs hR_4 hR_exp8 hR_ch
  have hnl_k : ∀ s : ℕ, s ≤ 3 * 2 ^ k + Cs →
      CNL * (Real.exp (9 / 100 * ω * (2 : ℝ) ^ k)) ^ ((4 : ℝ) / 3) *
        ((Cff * (d : ℝ) ^ (ε * (s : ℝ))) ^ ((4 : ℝ) / 3) * Real.exp (-(ω * (2 : ℝ) ^ k / 6))) ≤ 1 := by
    intro s hs; subst hε; exact thr_nl_bound hd_pos hω0 hCff hCNL hLd_pos hs hR_nl
  have hM_k : Real.log 2 + 1 - (1 / 2) * Real.exp (9 / 100 * ω * (2 : ℝ) ^ k) *
      Real.exp (-(η * (2 : ℝ) ^ k)) ≤ -Real.exp (b₀ * (2 : ℝ) ^ k) := by
    have hM6 : 6 ≤ Real.exp (b₀ * (2 : ℝ) ^ k) := by
      have h1 := (div_le_iff₀ hb₀_pos).1 hR_b0
      linarith only [h1, Real.add_one_le_exp (b₀ * (2 : ℝ) ^ k)]
    have hsq : Real.exp (b₀ * (2 : ℝ) ^ k) ^ 2 ≤
        Real.exp (9 / 100 * ω * (2 : ℝ) ^ k) * Real.exp (-(η * (2 : ℝ) ^ k)) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      rw [hb₀]; push_cast; nlinarith only [hη_ω, hRK_pos]
    have hlog2 := log_two_le_one
    nlinarith only [hM6, hsq, hlog2]
  have hu_k : (2 : ℝ) ^ (k + 1) ≤ Real.exp (b₀ * (2 : ℝ) ^ k) / 4 := by
    have hbr : (0 : ℝ) ≤ b₀ * (2 : ℝ) ^ k := by positivity
    have hquad := Real.quadratic_le_exp_of_nonneg hbr
    have h1 : 16 ≤ b₀ ^ 2 * (2 : ℝ) ^ k := by
      have := (div_le_iff₀ (show (0 : ℝ) < b₀ ^ 2 by positivity)).1 hR_u
      linarith only [this]
    have h2 : 8 * (2 : ℝ) ^ k ≤ (b₀ * (2 : ℝ) ^ k) ^ 2 / 2 := by
      calc 8 * (2 : ℝ) ^ k = (16 * (2 : ℝ) ^ k) / 2 := by ring
        _ ≤ (b₀ ^ 2 * (2 : ℝ) ^ k * (2 : ℝ) ^ k) / 2 :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hRK_pos.le) (by norm_num)
        _ = (b₀ * (2 : ℝ) ^ k) ^ 2 / 2 := by ring
    have hpow : (2 : ℝ) ^ (k + 1) = 2 * (2 : ℝ) ^ k := by rw [pow_succ]; ring
    rw [hpow]; linarith only [hquad, h2, hbr]
  have h1scale := l6_one_scale hd G hdeg (κ := κ) (Cbias := Cbias) hω0 hη0 hb₀_pos hε_pos
    hCff hCL3 hCNL hff hNL_inst hlam hlo R sD hw0 hHyp.2.1 k hw1_k hL3_k happ_k hch_k hnl_k hM_k
    (u := (2 : ℝ) ^ (k + 1)) (by positivity) hu_k
  have hcancel : (1 / 2 : ℝ) ^ (k + 1) * (2 : ℝ) ^ (k + 1) = 1 := by
    rw [← mul_pow]; norm_num
  have hZ_nn : 0 ≤ zL G d K h P + ∑ x, W x := by
    have h1 := one_le_zL_aux hd G hdeg K (fun x => (hh x).1) P
    have h2 : 0 ≤ ∑ x, W x := Finset.sum_nonneg fun x _ => hW x
    linarith
  have htail : (d : ℝ) ^ ((2 : ℝ) ^ (k + 1) / c₀) *
      Real.exp (-(Real.exp (b₀ * (2 : ℝ) ^ k) / 2)) ≤ (1 / 2 : ℝ) ^ k := by
    have ed : (d : ℝ) ^ ((2 : ℝ) ^ (k + 1) / c₀) =
        Real.exp (2 * Real.log (d : ℝ) / c₀ * (2 : ℝ) ^ k) := by
      rw [Real.rpow_def_of_pos hd_pos]
      congr 1; rw [pow_succ]; ring
    rw [ed, ← Real.exp_add]
    refine (Real.exp_le_exp.2 ?_).trans (exp_neg_nat_le_half_pow k)
    have hbr : (0 : ℝ) ≤ b₀ * (2 : ℝ) ^ k := by positivity
    have hquad := Real.quadratic_le_exp_of_nonneg hbr
    have h1 : 4 * (2 * Real.log (d : ℝ) / c₀ + 1) ≤ b₀ ^ 2 * (2 : ℝ) ^ k := by
      have := (div_le_iff₀ (show (0 : ℝ) < b₀ ^ 2 by positivity)).1 (by
        calc 4 * (2 * Real.log (d : ℝ) / c₀ + 1) / b₀ ^ 2
            = 4 / b₀ ^ 2 * (2 * Real.log (d : ℝ) / c₀ + 1) := by ring
          _ ≤ (2 : ℝ) ^ k := hR_tail)
      linarith only [this]
    have h2a : 4 * (2 * Real.log (d : ℝ) / c₀ + 1) * (2 : ℝ) ^ k ≤ (b₀ * (2 : ℝ) ^ k) ^ 2 := by
      calc 4 * (2 * Real.log (d : ℝ) / c₀ + 1) * (2 : ℝ) ^ k
          ≤ (b₀ ^ 2 * (2 : ℝ) ^ k) * (2 : ℝ) ^ k := mul_le_mul_of_nonneg_right h1 hRK_pos.le
        _ = (b₀ * (2 : ℝ) ^ k) ^ 2 := by ring
    have h2 : (2 * Real.log (d : ℝ) / c₀ + 1) * (2 : ℝ) ^ k ≤ Real.exp (b₀ * (2 : ℝ) ^ k) / 2 := by
      linarith only [hquad, h2a, hbr]
    have h3 : (k : ℝ) ≤ (2 : ℝ) ^ k := nat_le_two_pow k
    linarith only [h2, h3]
  calc (1 / 2 : ℝ) ^ (k + 1) *
        Real.log (∑ σ, SCProb.hcMu G lam σ * Real.exp ((2 : ℝ) ^ (k + 1) *
          ∑ i ∈ univ.filter (fun i => i ∉ Iset G d ω R sD ∧ R.sc i = k),
            R.wt i * excInd G d η R sD σ i))
      ≤ (1 / 2 : ℝ) ^ (k + 1) *
        (6 * (2 : ℝ) ^ (k + 1) * Real.exp (-(Real.exp (b₀ * (2 : ℝ) ^ k) / 2)) *
          ∑ i ∈ univ.filter (fun i => R.sc i = k), R.wt i) :=
        mul_le_mul_of_nonneg_left h1scale (by positivity)
    _ = 6 * Real.exp (-(Real.exp (b₀ * (2 : ℝ) ^ k) / 2)) *
          ∑ i ∈ univ.filter (fun i => R.sc i = k), R.wt i := by
        calc _ = 6 * ((1 / 2 : ℝ) ^ (k + 1) * (2 : ℝ) ^ (k + 1)) *
              Real.exp (-(Real.exp (b₀ * (2 : ℝ) ^ k) / 2)) *
                ∑ i ∈ univ.filter (fun i => R.sc i = k), R.wt i := by ring
          _ = _ := by rw [hcancel, mul_one]
    _ ≤ 6 * Real.exp (-(Real.exp (b₀ * (2 : ℝ) ^ k) / 2)) *
          (Cch * (d : ℝ) ^ ((2 : ℝ) ^ (k + 1) / c₀) * (zL G d K h P + ∑ x, W x)) :=
        mul_le_mul_of_nonneg_left hch (by positivity)
    _ = 6 * Cch * (zL G d K h P + ∑ x, W x) *
          ((d : ℝ) ^ ((2 : ℝ) ^ (k + 1) / c₀) * Real.exp (-(Real.exp (b₀ * (2 : ℝ) ^ k) / 2))) := by
        ring
    _ ≤ 6 * Cch * (zL G d K h P + ∑ x, W x) * (1 / 2 : ℝ) ^ k :=
        mul_le_mul_of_nonneg_left htail (by positivity)

end LgL6Aux

/-! ## Section 5: Main theorem `lg_l6_proof` -/

/-- **[L6]** `proof/large.md` §3 ((L5)–(L6) and Hölder over scales); frozen `SCLargeNodes.lean:64`. -/
theorem lg_l6_proof {d : ℕ} (hd : 2 ≤ d) (hNL : SCPositive.PosNLStmt d) (hL3 : LgL3Stmt d) :
    LgL6Stmt d := by
  intro lamLo κ Cbias Cs hlo hκ hCb
  have hd_gt1 : (1 : ℝ) < d := by exact_mod_cast (by omega : 1 < d)
  have hd_pos : (0 : ℝ) < d := by linarith
  have hLd_pos : 0 < Real.log (d : ℝ) := Real.log_pos hd_gt1
  set Ld := Real.log (d : ℝ)
  obtain ⟨CNL, hCNL, hNL_all⟩ := hNL
  obtain ⟨c₂, hc₂, hL3_c⟩ := hL3 lamLo (κ / 4) (1 / 16) hlo (by positivity) (by norm_num) (by norm_num)
  obtain ⟨CL3, hCL3, hL3_all⟩ := hL3_c Cbias hCb
  refine ⟨Ld / 4, by positivity, fun ω hω0 hω1 => ?_⟩
  set ε : ℝ := ω / (120 * Ld) with hε_def
  have hε0 : 0 < ε := by positivity
  obtain ⟨Cff, hCff, hff_all⟩ := LgL6Aux.fwd_flip_bound (d := d) hd ε hε0
  set b₀ : ℝ := ω / 25 with hb₀_def
  refine ⟨min (ω / 100) (c₂ / 4), lt_min (by positivity) (by positivity), fun η hη0 hη1 => ?_⟩
  have hη_ω : η ≤ ω / 100 := hη1.trans (min_le_left _ _)
  have hη_c2 : η ≤ c₂ / 4 := hη1.trans (min_le_right _ _)
  intro B K C₂ Ch c₀ Cov Nov m hK hC₂ hCh hc₀
  obtain ⟨Cqb, hCqb, hqb_all⟩ := SCTransport.q4_bounded hd B
  obtain ⟨Cch, hCch, hch_all⟩ := LgL6Aux.charge_scale_bound hd B K C₂ Ch c₀ hK hC₂ hCh hc₀
  set Dcs : ℝ := (d : ℝ) ^ (ε * (Cs : ℝ))
  let R_thr : ℝ := max (max (max (2 * (Cs : ℝ)) 4) (C₂ * Cqb * K))
    (max (max (16 * Cff * Dcs / (ω / 2)) (16 * CL3 / (c₂ / 4)))
      (max (max (8 / (ω / 2)) (32 * Real.exp (Ld * (Cs : ℝ)) * (4 * Ld + 1) / (Ld ^ 2)))
        (max (max (CNL * (Cff * Dcs) ^ ((4 : ℝ) / 3) / (ω / 75)) (5 / b₀))
          (max (16 / (b₀ ^ 2)) (4 / (b₀ ^ 2) * (2 * Ld / c₀ + 1))))))
  set k₁ : ℕ := max 2 (⌈R_thr⌉₊ + 1)
  refine ⟨k₁, 1, 12 * Cch, one_pos, by positivity, fun k₀ hk₀ => ?_⟩
  intro V _ _ G _ hdeg h W hh hGh hW P lam hlam ι _ _ R sD hHyp
  have hlam0 : ∀ x, 0 ≤ lam x := fun x => by
    rcases hlam x with h0 | ⟨h1, -⟩
    · rw [h0]
    · linarith
  have hμ := hcMu_nonneg G hlam0
  have hμ1 := hcMu_sum_one G hlam0
  have hR_ge : ∀ k, k₀ ≤ k → R_thr ≤ (2 : ℝ) ^ k := fun k hk => by
    have hk1 : ⌈R_thr⌉₊ ≤ k := by omega
    calc R_thr ≤ (⌈R_thr⌉₊ : ℝ) := Nat.le_ceil R_thr
      _ ≤ (k : ℝ) := by exact_mod_cast hk1
      _ ≤ (2 : ℝ) ^ k := LgL6Aux.nat_le_two_pow k
  set Kset : Finset ℕ := (univ.filter (fun i : ι => i ∉ Iset G d ω R sD ∧ k₀ ≤ R.sc i)).image R.sc
  have hgroup : ∀ σ : V → Bool,
      1 * ∑ i ∈ univ.filter (fun i => i ∉ Iset G d ω R sD ∧ k₀ ≤ R.sc i),
        R.wt i * excInd G d η R sD σ i =
      ∑ k ∈ Kset, ((1 / 2 : ℝ) ^ (k + 1)) *
        ((2 : ℝ) ^ (k + 1) *
          ∑ i ∈ univ.filter (fun i => i ∉ Iset G d ω R sD ∧ R.sc i = k),
            R.wt i * excInd G d η R sD σ i) := by
    intro σ
    rw [one_mul]
    have hfib := Finset.sum_fiberwise_of_maps_to
      (s := univ.filter (fun i : ι => i ∉ Iset G d ω R sD ∧ k₀ ≤ R.sc i))
      (t := Kset) (g := R.sc) (fun i hi => Finset.mem_image_of_mem R.sc hi)
      (fun i => R.wt i * excInd G d η R sD σ i)
    rw [← hfib]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk0 : k₀ ≤ k := by
      rcases Finset.mem_image.1 hk with ⟨i, hi, rfl⟩
      exact (Finset.mem_filter.1 hi).2.2
    have hfil : (univ.filter (fun i => i ∉ Iset G d ω R sD ∧ k₀ ≤ R.sc i)).filter
        (fun i => R.sc i = k) =
        univ.filter (fun i => i ∉ Iset G d ω R sD ∧ R.sc i = k) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨⟨h1, _⟩, h3⟩ => ⟨h1, h3⟩, fun ⟨h1, h3⟩ => ⟨⟨h1, h3 ▸ hk0⟩, h3⟩⟩
    rw [hfil, ← mul_assoc]
    have hinv : (1 / 2 : ℝ) ^ (k + 1) * (2 : ℝ) ^ (k + 1) = 1 := by
      rw [← mul_pow]; norm_num
    rw [hinv, one_mul]
  have hholder := LgL6Aux.logMGF_sum_le hμ hμ1 Kset (fun k => (1 / 2 : ℝ) ^ (k + 1))
    (fun _ _ => by positivity) (LgL6Aux.geom_half_sum_le Kset)
    (fun k σ => (2 : ℝ) ^ (k + 1) *
      ∑ i ∈ univ.filter (fun i => i ∉ Iset G d ω R sD ∧ R.sc i = k),
        R.wt i * excInd G d η R sD σ i)
  unfold logMGF
  simp_rw [hgroup]
  refine hholder.trans ?_
  have hscale : ∀ k ∈ Kset,
      (1 / 2 : ℝ) ^ (k + 1) *
        Real.log (∑ σ, SCProb.hcMu G lam σ * Real.exp ((2 : ℝ) ^ (k + 1) *
          ∑ i ∈ univ.filter (fun i => i ∉ Iset G d ω R sD ∧ R.sc i = k),
            R.wt i * excInd G d η R sD σ i)) ≤
        6 * Cch * (zL G d K h P + ∑ x, W x) * (1 / 2 : ℝ) ^ k := by
    intro k hk
    have hk0 : k₀ ≤ k := by
      rcases Finset.mem_image.1 hk with ⟨i, hi, rfl⟩
      exact (Finset.mem_filter.1 hi).2.2
    have hRk : R_thr ≤ (2 : ℝ) ^ k := hR_ge k hk0
    exact LgL6Aux.l6_scale_charged hd G hdeg hlo hκ hCb hω0 hω1 hη0 hη_ω hη_c2 hc₂ hb₀_def hε_def
      hCff hCL3 hCNL hK hC₂ hc₀ hCch
      (fun a z s hadj hball σ y => hff_all V G hdeg a z s hadj hball σ y)
      (fun lam' hsub B' h' hh' hfb => hNL_all V G hdeg lam' hsub B' h' hh' hfb)
      (fun lam' hok a z s hadj hs hball hcrit hbias j hj γ hγ =>
        hL3_all V G hdeg lam' hok a z s hadj hs hball hcrit hbias j hj γ hγ)
      hh hW hlam R sD hHyp k (by omega)
      (fun z => hqb_all V G hdeg K c₀ h W (SCTransport.setA G P) k z hK.le)
      (hch_all V G hdeg h W hh hGh hW P ι R hHyp.1 k)
      (((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))).trans hRk)
      (((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))).trans hRk)
      (((le_max_right _ _).trans (le_max_left _ _)).trans hRk)
      (((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hRk)
      (((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hRk)
      (((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))).trans hRk)
      (((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))).trans hRk)
      (((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))).trans hRk)
      (((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))).trans hRk)
      (((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))).trans hRk)
      (((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))).trans hRk)
  have hZ_nn : 0 ≤ zL G d K h P + ∑ x, W x := by
    have h1 := LgL6Aux.one_le_zL_aux hd G hdeg K (fun x => (hh x).1) P
    have h2 : 0 ≤ ∑ x, W x := Finset.sum_nonneg fun x _ => hW x
    linarith
  calc ∑ k ∈ Kset, (1 / 2 : ℝ) ^ (k + 1) *
        Real.log (∑ σ, SCProb.hcMu G lam σ * Real.exp ((2 : ℝ) ^ (k + 1) *
          ∑ i ∈ univ.filter (fun i => i ∉ Iset G d ω R sD ∧ R.sc i = k),
            R.wt i * excInd G d η R sD σ i))
      ≤ ∑ k ∈ Kset, 6 * Cch * (zL G d K h P + ∑ x, W x) * (1 / 2 : ℝ) ^ k :=
        Finset.sum_le_sum fun k hk => hscale k hk
    _ = 6 * Cch * (zL G d K h P + ∑ x, W x) * ∑ k ∈ Kset, (1 / 2 : ℝ) ^ k := by
        rw [← Finset.mul_sum]
    _ ≤ 6 * Cch * (zL G d K h P + ∑ x, W x) * 2 :=
        mul_le_mul_of_nonneg_left (LgL6Aux.geom_half_sum_le_two Kset) (by positivity)
    _ = 12 * Cch * (zL G d K h P + ∑ x, W x) := by ring

end CritFPTAS.SCLarge
