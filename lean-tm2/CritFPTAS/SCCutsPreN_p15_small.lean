import CritFPTAS.SCCutsPreStmts
import CritFPTAS.SCCutsPreN_p1_profile
import CritFPTAS.SCTransportFinal

/-!
# CUTS-PRE node [P15-SMALL] `p15_small`: proof (`cuts.md:146`, `SCCutsPreNodes.lean:197`)
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset

namespace CritFPTAS.SCCutsPre.N

open CritFPTAS.SCCutsPre

namespace p15_small_aux

/-- `d^{-⌈log_d(1/v)⌉} ≤ v` for `v > 0`, `d ≥ 2` (`SCCutsPreLemmas.lean:32`). -/
lemma inv_pow_rIdx_le {d : ℕ} (hd : 2 ≤ d) {v : ℝ} (hv : 0 < v) :
    ((d : ℝ)⁻¹) ^ SCTransport.rIdx d v ≤ v := by
  have hd1 : (1 : ℝ) < d := by exact_mod_cast (by omega : 1 < d)
  have hd0 : (0 : ℝ) < d := by linarith
  unfold SCTransport.rIdx
  set t := Real.logb d (1 / v) with ht_def
  have ht : t ≤ ((⌈t⌉₊ : ℕ) : ℝ) := Nat.le_ceil t
  have h1 : (d : ℝ) ^ t = 1 / v := Real.rpow_logb hd0 (ne_of_gt hd1) (by positivity)
  have h2 : (d : ℝ) ^ t ≤ (d : ℝ) ^ ((⌈t⌉₊ : ℕ) : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hd1.le ht
  rw [Real.rpow_natCast, h1] at h2
  rw [inv_pow]
  have hpos : 0 < (d : ℝ) ^ ⌈t⌉₊ := by positivity
  rw [inv_le_comm₀ hpos hv]
  simpa [one_div] using h2

/-- `G_k(x, y)` as the weight sum over simple path lists of length `k + 1` (`WalksDefs.lean:40`). -/
lemma greenLen_eq_sum_pl {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (d k : ℕ) (x y : V) :
    Walks.greenLen G d k x y =
      ∑ _l ∈ (Walks.pl G x y).filter (fun l => l.length = k + 1), ((d : ℝ)⁻¹) ^ k := by
  unfold Walks.greenLen
  rw [Finset.sum_filter,
    Walks.sum_path_eq_sum_live G (fun n => if n = k then ((d : ℝ)⁻¹) ^ n else 0) x y]
  conv_rhs => rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun l hl => ?_
  have hlen : 1 ≤ l.length :=
    List.length_pos_of_ne_nil (Walks.ne_nil_of_head (Walks.mem_pl.1 hl).1)
  by_cases h : l.length = k + 1
  · have hk : l.length - 1 = k := by omega
    rw [if_pos hk, if_pos h, hk]
  · have hk : l.length - 1 ≠ k := by omega
    rw [if_neg hk, if_neg h]

/-- Nominal mass of length-`k` simple paths from `x` ending in `{z : P z}` (`cuts.md:146`). -/
lemma sum_level_mass {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (d k : ℕ) (x : V) (P : V → Prop)
    [DecidablePred P] :
    ∑ _γ ∈ (Walks.pfrom G x).filter (fun γ => γ.length = k + 1 ∧ P (γ.getLastD x)),
        ((d : ℝ)⁻¹) ^ k =
      ∑ z ∈ univ.filter P, Walks.greenLen G d k x z := by
  set S := (Walks.pfrom G x).filter (fun γ => γ.length = k + 1 ∧ P (γ.getLastD x))
  rw [← Finset.sum_fiberwise_of_maps_to (s := S) (t := univ.filter P)
    (g := fun γ => γ.getLastD x)
    (fun γ hγ => Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hγ).2.2⟩)]
  refine Finset.sum_congr rfl fun z hz => ?_
  rw [greenLen_eq_sum_pl]
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext γ
  simp only [S, Finset.mem_filter, Walks.pl_eq_filter]
  have hPz : P z := (Finset.mem_filter.1 hz).2
  constructor
  · rintro ⟨⟨hp, hlen, -⟩, hlast⟩
    exact ⟨⟨hp, hlast⟩, hlen⟩
  · rintro ⟨⟨hp, hlast⟩, hlen⟩
    exact ⟨⟨hp, hlen, hlast ▸ hPz⟩, hlast⟩

/-- Exponential domination `(1 + r)^12 ≤ K_a * a^r` for `a > 1`. -/
lemma poly_le_const_mul_pow {a : ℝ} (ha : 1 < a) (r : ℕ) :
    (1 + (r : ℝ)) ^ 12 ≤ ((Nat.factorial 12 : ℝ) * a / (Real.log a) ^ 12) * a ^ r := by
  have ht : 0 < Real.log a := Real.log_pos ha
  have ha0 : 0 < a := by linarith
  have hu : 0 ≤ Real.log a * (1 + (r : ℝ)) := mul_nonneg ht.le (by positivity)
  have hexp : (Real.log a * (1 + (r : ℝ))) ^ 12 / (Nat.factorial 12 : ℝ) ≤
      Real.exp (Real.log a * (1 + (r : ℝ))) :=
    Real.pow_div_factorial_le_exp (Real.log a * (1 + (r : ℝ))) hu 12
  have hrhs : Real.exp (Real.log a * (1 + (r : ℝ))) = a * a ^ r := by
    have he : Real.log a * (1 + (r : ℝ)) = Real.log a + (r : ℕ) * Real.log a := by ring
    rw [he, Real.exp_add, Real.exp_nat_mul, Real.exp_log ha0]
  rw [hrhs, mul_pow] at hexp
  have hfac : (0 : ℝ) < (Nat.factorial 12 : ℝ) := by positivity
  have ht12 : (0 : ℝ) < (Real.log a) ^ 12 := pow_pos ht 12
  rw [div_le_iff₀ hfac] at hexp
  rw [div_mul_eq_mul_div, le_div_iff₀ ht12]
  linarith

/-- Per-level Hölder bound for small-`r_z` endpoints (`cuts.md:146`). -/
lemma level_holder_bound {d : ℕ} (hd : 2 ≤ d) {b ε Cc C4 : ℝ} (hb : 2 < b)
    (hC4 : 0 ≤ C4) {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (W : V → ℝ) (x : V) (c : List V → ℝ) (k : ℕ)
    (hpow : ∑ γ ∈ (Walks.pfrom G x).filter (fun γ => γ.length = k + 1),
        ((d : ℝ)⁻¹) ^ k * |(d : ℝ) ^ k * c γ| ^ b ≤ Cc)
    (hGV : ∑ z, Walks.greenLen G d k x z * Vc G d W z ≤
        C4 * (1 + (k : ℝ)) ^ 5 * Vc G d W x)
    (hVpos : ∀ z, 0 < Vc G d W z) (hVx1 : Vc G d W x ≤ 1) :
    ∑ γ ∈ (Walks.pfrom G x).filter
        (fun γ => γ.length = k + 1 ∧ (rx G d W (γ.getLastD x) : ℝ) < ε * (rx G d W x : ℝ)),
        |c γ| ≤
      Cc ^ b⁻¹ * (C4 * (d : ℝ)) ^ (1 - b⁻¹) * (1 + (k : ℝ)) ^ 5 *
        (d : ℝ) ^ (-(1 - ε) * (1 - b⁻¹) * (rx G d W x : ℝ)) := by
  have hd1 : (1 : ℝ) < d := by exact_mod_cast (by omega : 1 < d)
  have hd0 : (0 : ℝ) < d := by linarith
  have hb1 : (1 : ℝ) ≤ b := by linarith
  have hbi0 : (0 : ℝ) ≤ b⁻¹ := by positivity
  have hq0 : (0 : ℝ) ≤ 1 - b⁻¹ := sub_nonneg.2 (inv_le_one_of_one_le₀ hb1)
  have hq1 : (1 : ℝ) - b⁻¹ ≤ 1 := by linarith
  set r := rx G d W x
  set S_k := (Walks.pfrom G x).filter
    (fun γ => γ.length = k + 1 ∧ (rx G d W (γ.getLastD x) : ℝ) < ε * (r : ℝ))
  have hrewrite : ∑ γ ∈ S_k, |c γ| =
      ∑ γ ∈ S_k, ((d : ℝ)⁻¹) ^ k * |(d : ℝ) ^ k * c γ| := by
    refine Finset.sum_congr rfl fun γ _ => ?_
    rw [abs_mul, abs_of_nonneg (pow_nonneg hd0.le k), ← mul_assoc, ← mul_pow,
      inv_mul_cancel₀ hd0.ne', one_pow, one_mul]
  rw [hrewrite]
  have hH := Real.inner_le_weight_mul_Lp_of_nonneg S_k hb1
    (fun _ => ((d : ℝ)⁻¹) ^ k) (fun γ => |(d : ℝ) ^ k * c γ|)
    (fun _ => by positivity) (fun _ => abs_nonneg _)
  -- Factor 2: `P12Form` level power bound
  have hsub : S_k ⊆ (Walks.pfrom G x).filter (fun γ => γ.length = k + 1) := by
    intro γ hγ
    rw [Finset.mem_filter] at hγ ⊢
    exact ⟨hγ.1, hγ.2.1⟩
  have hpow_sub : ∑ γ ∈ S_k, ((d : ℝ)⁻¹) ^ k * |(d : ℝ) ^ k * c γ| ^ b ≤ Cc :=
    (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans hpow
  have hfac2 : (∑ γ ∈ S_k, ((d : ℝ)⁻¹) ^ k * |(d : ℝ) ^ k * c γ| ^ b) ^ b⁻¹ ≤ Cc ^ b⁻¹ :=
    Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ => by positivity) hpow_sub hbi0
  -- Factor 1: nominal mass ending at `{z : r_z < ε r}` via `(P4)`
  have hmass_eq : ∑ _γ ∈ S_k, ((d : ℝ)⁻¹) ^ k =
      ∑ z ∈ univ.filter (fun z => (rx G d W z : ℝ) < ε * (r : ℝ)), Walks.greenLen G d k x z :=
    sum_level_mass G d k x (fun z => (rx G d W z : ℝ) < ε * (r : ℝ))
  have hmass_le1 : ∑ _γ ∈ S_k, ((d : ℝ)⁻¹) ^ k ≤
      (d : ℝ) ^ (ε * (r : ℝ)) * (C4 * (1 + (k : ℝ)) ^ 5 * Vc G d W x) := by
    rw [hmass_eq]
    have hpt : ∀ z ∈ univ.filter (fun z => (rx G d W z : ℝ) < ε * (r : ℝ)),
        Walks.greenLen G d k x z ≤
          (d : ℝ) ^ (ε * (r : ℝ)) * (Walks.greenLen G d k x z * Vc G d W z) := by
      intro z hz
      have hrz : (rx G d W z : ℝ) < ε * (r : ℝ) := (Finset.mem_filter.1 hz).2
      have hVz := inv_pow_rIdx_le hd (hVpos z)
      have h1 : (1 : ℝ) ≤ (d : ℝ) ^ (rx G d W z) * Vc G d W z := by
        rw [inv_pow, inv_le_iff_one_le_mul₀' (pow_pos hd0 _)] at hVz
        exact hVz
      have h2 : (d : ℝ) ^ (rx G d W z) ≤ (d : ℝ) ^ (ε * (r : ℝ)) := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le hd1.le hrz.le
      have h3 : (1 : ℝ) ≤ (d : ℝ) ^ (ε * (r : ℝ)) * Vc G d W z :=
        h1.trans (mul_le_mul_of_nonneg_right h2 (hVpos z).le)
      have hgl : 0 ≤ Walks.greenLen G d k x z := SCPos0.greenLen_nonneg G d k x z
      calc Walks.greenLen G d k x z
          = Walks.greenLen G d k x z * 1 := (mul_one _).symm
        _ ≤ Walks.greenLen G d k x z * ((d : ℝ) ^ (ε * (r : ℝ)) * Vc G d W z) :=
            mul_le_mul_of_nonneg_left h3 hgl
        _ = (d : ℝ) ^ (ε * (r : ℝ)) * (Walks.greenLen G d k x z * Vc G d W z) := by ring
    calc ∑ z ∈ univ.filter (fun z => (rx G d W z : ℝ) < ε * (r : ℝ)), Walks.greenLen G d k x z
        ≤ ∑ z ∈ univ.filter (fun z => (rx G d W z : ℝ) < ε * (r : ℝ)),
            (d : ℝ) ^ (ε * (r : ℝ)) * (Walks.greenLen G d k x z * Vc G d W z) :=
          Finset.sum_le_sum hpt
      _ ≤ ∑ z ∈ univ, (d : ℝ) ^ (ε * (r : ℝ)) * (Walks.greenLen G d k x z * Vc G d W z) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) fun z _ _ =>
            mul_nonneg (Real.rpow_nonneg hd0.le _)
              (mul_nonneg (SCPos0.greenLen_nonneg G d k x z) (hVpos z).le)
      _ = (d : ℝ) ^ (ε * (r : ℝ)) * ∑ z, Walks.greenLen G d k x z * Vc G d W z := by
          rw [← Finset.mul_sum]
      _ ≤ (d : ℝ) ^ (ε * (r : ℝ)) * (C4 * (1 + (k : ℝ)) ^ 5 * Vc G d W x) :=
          mul_le_mul_of_nonneg_left hGV (Real.rpow_nonneg hd0.le _)
  have hVx_up : Vc G d W x ≤ (d : ℝ) * ((d : ℝ)⁻¹) ^ r := N.rIdx_upper hd (hVpos x) hVx1
  have hinv_r : ((d : ℝ)⁻¹) ^ r = (d : ℝ) ^ (-(r : ℝ)) := by
    rw [Real.rpow_neg hd0.le, Real.rpow_natCast, inv_pow]
  have hmass_le2 : ∑ _γ ∈ S_k, ((d : ℝ)⁻¹) ^ k ≤
      (C4 * (d : ℝ)) * (1 + (k : ℝ)) ^ 5 * (d : ℝ) ^ (-(1 - ε) * (r : ℝ)) := by
    calc ∑ _γ ∈ S_k, ((d : ℝ)⁻¹) ^ k
        ≤ (d : ℝ) ^ (ε * (r : ℝ)) * (C4 * (1 + (k : ℝ)) ^ 5 * Vc G d W x) := hmass_le1
      _ ≤ (d : ℝ) ^ (ε * (r : ℝ)) * (C4 * (1 + (k : ℝ)) ^ 5 * ((d : ℝ) * ((d : ℝ)⁻¹) ^ r)) := by
          gcongr
      _ = (C4 * (d : ℝ)) * (1 + (k : ℝ)) ^ 5 *
            ((d : ℝ) ^ (ε * (r : ℝ)) * (d : ℝ) ^ (-(r : ℝ))) := by
          rw [hinv_r]; ring
      _ = (C4 * (d : ℝ)) * (1 + (k : ℝ)) ^ 5 * (d : ℝ) ^ (-(1 - ε) * (r : ℝ)) := by
          rw [← Real.rpow_add hd0]
          congr 2; ring
  have hfac1 : (∑ _γ ∈ S_k, ((d : ℝ)⁻¹) ^ k) ^ (1 - b⁻¹) ≤
      (C4 * (d : ℝ)) ^ (1 - b⁻¹) * (1 + (k : ℝ)) ^ 5 *
        (d : ℝ) ^ (-(1 - ε) * (1 - b⁻¹) * (r : ℝ)) := by
    have hr := Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ => by positivity) hmass_le2 hq0
    rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hd0.le _),
      Real.mul_rpow (by positivity) (by positivity)] at hr
    have hk_le : ((1 + (k : ℝ)) ^ 5) ^ (1 - b⁻¹) ≤ (1 + (k : ℝ)) ^ 5 := by
      have hk1 : (1 : ℝ) ≤ (1 + (k : ℝ)) ^ 5 :=
        one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])
      simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hk1 hq1
    have hd_pow : ((d : ℝ) ^ (-(1 - ε) * (r : ℝ))) ^ (1 - b⁻¹) =
        (d : ℝ) ^ (-(1 - ε) * (1 - b⁻¹) * (r : ℝ)) := by
      rw [← Real.rpow_mul hd0.le]
      congr 1; ring
    rw [hd_pow] at hr
    refine hr.trans ?_
    gcongr
  calc ∑ γ ∈ S_k, ((d : ℝ)⁻¹) ^ k * |(d : ℝ) ^ k * c γ|
      ≤ (∑ _γ ∈ S_k, ((d : ℝ)⁻¹) ^ k) ^ (1 - b⁻¹) *
          (∑ γ ∈ S_k, ((d : ℝ)⁻¹) ^ k * |(d : ℝ) ^ k * c γ| ^ b) ^ b⁻¹ := hH
    _ ≤ ((C4 * (d : ℝ)) ^ (1 - b⁻¹) * (1 + (k : ℝ)) ^ 5 *
          (d : ℝ) ^ (-(1 - ε) * (1 - b⁻¹) * (r : ℝ))) * Cc ^ b⁻¹ :=
        mul_le_mul hfac1 hfac2 (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ => by positivity) _)
          (by positivity)
    _ = Cc ^ b⁻¹ * (C4 * (d : ℝ)) ^ (1 - b⁻¹) * (1 + (k : ℝ)) ^ 5 *
          (d : ℝ) ^ (-(1 - ε) * (1 - b⁻¹) * (r : ℝ)) := by ring

end p15_small_aux

/-- **NODE p15_small** (`cuts.md:146`, `SCCutsPreNodes.lean:197`). -/
theorem p15_small_proof {d : ℕ} (hd : 2 ≤ d) (h4 : P4Stmt d) (h4c : P4ChargeStmt d) :
    P15SmallStmt d := by
  obtain ⟨C4, _h₀, hC4, H4⟩ := h4
  obtain ⟨Ch, -, HC⟩ := h4c
  obtain ⟨Cv, -, HV⟩ := SCTransport.v_bundle hd Ch
  have hd1 : (1 : ℝ) < d := by exact_mod_cast (by omega : 1 < d)
  have hd0 : (0 : ℝ) < d := by linarith
  intro b hb
  set ε : ℝ := (b - 2) / (4 * (b - 1)) with hε_def
  have hε : 0 < ε := div_pos (by linarith) (by linarith)
  set η : ℝ := (b - 2) / (4 * b) with hη_def
  have hη : 0 < η := div_pos (by linarith) (by linarith)
  have hexp_eq : (1 - ε) * (1 - b⁻¹) = 1 / 2 + η := by
    have hb0 : b ≠ 0 := by linarith
    have hb1 : b - 1 ≠ 0 := by linarith
    rw [hε_def, hη_def]
    field_simp
    ring
  set a : ℝ := (d : ℝ) ^ (2 * η) with ha_def
  have ha : 1 < a := Real.one_lt_rpow hd1 (by linarith)
  have ha0 : 0 < a := by linarith
  set Ka : ℝ := (Nat.factorial 12 : ℝ) * a / (Real.log a) ^ 12 with hKa_def
  have hKa0 : 0 ≤ Ka := div_nonneg (mul_nonneg (Nat.cast_nonneg _) ha0.le)
    (pow_nonneg (Real.log_pos ha).le _)
  refine ⟨ε, hε, fun Cc Cl hCc => ?_⟩
  set M0 : ℝ := Cc ^ b⁻¹ * (C4 * (d : ℝ)) ^ (1 - b⁻¹) * (1 + (Cl : ℝ)) ^ 6 with hM0_def
  have hM0_nonneg : 0 ≤ M0 :=
    mul_nonneg (mul_nonneg (Real.rpow_nonneg hCc _) (Real.rpow_nonneg (by positivity) _))
      (by positivity)
  refine ⟨M0 ^ 2 * Ka, mul_nonneg (sq_nonneg _) hKa0, ?_⟩
  intro V _ _ G _ hdeg W hW x c hP12
  obtain ⟨hsupp, hpow⟩ := hP12 ()
  obtain ⟨hh, hG, -⟩ := HC V G hdeg
  have hVbundle := (HV V G hdeg (cutCharge G d) hh hG W hW).1
  have hVpos : ∀ z, 0 < Vc G d W z := fun z => (hVbundle z).1
  have hVx1 : Vc G d W x ≤ 1 := (hVbundle x).2.1
  have hGV : ∀ k, ∑ z, Walks.greenLen G d k x z * Vc G d W z ≤
      C4 * (1 + (k : ℝ)) ^ 5 * Vc G d W x := fun k => (H4 V G hdeg).2.1 W hW k x
  set r := rx G d W x
  set S := (Walks.pfrom G x).filter (fun γ => (rx G d W (γ.getLastD x) : ℝ) < ε * (r : ℝ))
  set S' := S.filter (fun γ => γ.length ≤ Cl * r + 1)
  -- Drop paths with `γ.length > Cl * r + 1`, where `c γ = 0`
  have hS_eq : ∑ γ ∈ S, |c γ| = ∑ γ ∈ S', |c γ| := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ S) fun γ hγ hγ' => ?_
    by_contra hne
    have hcne : c γ ≠ 0 := fun h => hne (by simp [h])
    exact hγ' (Finset.mem_filter.2 ⟨hγ, (hsupp γ hcne).2⟩)
  -- Partition `S'` by length `k = γ.length - 1 ∈ range (Cl * r + 1)`
  have hS'_part : ∑ γ ∈ S', |c γ| =
      ∑ k ∈ range (Cl * r + 1),
        ∑ γ ∈ (Walks.pfrom G x).filter
          (fun γ => γ.length = k + 1 ∧ (rx G d W (γ.getLastD x) : ℝ) < ε * (r : ℝ)), |c γ| := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := S') (t := range (Cl * r + 1))
      (g := fun γ => γ.length - 1)]
    · refine Finset.sum_congr rfl fun k hk => ?_
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      have hk_le : k + 1 ≤ Cl * r + 1 := by
        have := Finset.mem_range.1 hk
        omega
      ext γ
      simp only [S', S, Finset.mem_filter]
      constructor
      · rintro ⟨⟨⟨hp, hrz⟩, -⟩, hlen⟩
        have hpos : 1 ≤ γ.length :=
          List.length_pos_of_ne_nil (Walks.ne_nil_of_head (Walks.mem_pfrom.1 hp).1)
        exact ⟨hp, by omega, hrz⟩
      · rintro ⟨hp, hlen, hrz⟩
        exact ⟨⟨⟨hp, hrz⟩, by omega⟩, by omega⟩
    · intro γ hγ
      have hlen_le : γ.length ≤ Cl * r + 1 := (Finset.mem_filter.1 hγ).2
      have hp : γ ∈ Walks.pfrom G x := (Finset.mem_filter.1 (Finset.mem_filter.1 hγ).1).1
      have hpos : 1 ≤ γ.length :=
        List.length_pos_of_ne_nil (Walks.ne_nil_of_head (Walks.mem_pfrom.1 hp).1)
      exact Finset.mem_range.2 (by omega)
  -- Bound the sum over `k ∈ range (Cl * r + 1)`
  have hsum_le : ∑ γ ∈ S, |c γ| ≤
      M0 * (1 + (r : ℝ)) ^ 6 * (d : ℝ) ^ (-(1 / 2 + η) * (r : ℝ)) := by
    rw [hS_eq, hS'_part]
    have hterm : ∀ k ∈ range (Cl * r + 1),
        ∑ γ ∈ (Walks.pfrom G x).filter
            (fun γ => γ.length = k + 1 ∧ (rx G d W (γ.getLastD x) : ℝ) < ε * (r : ℝ)), |c γ| ≤
          Cc ^ b⁻¹ * (C4 * (d : ℝ)) ^ (1 - b⁻¹) * ((1 + (Cl : ℝ)) * (1 + (r : ℝ))) ^ 5 *
            (d : ℝ) ^ (-(1 / 2 + η) * (r : ℝ)) := by
      intro k hk
      have hkl : k ≤ Cl * r := by
        have := Finset.mem_range.1 hk
        omega
      have h1k : 1 + (k : ℝ) ≤ (1 + (Cl : ℝ)) * (1 + (r : ℝ)) := by
        have hkl' : (k : ℝ) ≤ (Cl : ℝ) * (r : ℝ) := by exact_mod_cast hkl
        have hCl0 : (0 : ℝ) ≤ Cl := Nat.cast_nonneg Cl
        have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
        nlinarith
      have h5 : (1 + (k : ℝ)) ^ 5 ≤ ((1 + (Cl : ℝ)) * (1 + (r : ℝ))) ^ 5 :=
        pow_le_pow_left₀ (by positivity) h1k 5
      have hlev := p15_small_aux.level_holder_bound (ε := ε) hd hb hC4 G W x c k
        (hpow k) (hGV k) hVpos hVx1
      have hneg : -(1 - ε) * (1 - b⁻¹) * (r : ℝ) = -(1 / 2 + η) * (r : ℝ) := by
        calc -(1 - ε) * (1 - b⁻¹) * (r : ℝ)
            = -((1 - ε) * (1 - b⁻¹)) * (r : ℝ) := by ring
          _ = -(1 / 2 + η) * (r : ℝ) := by rw [hexp_eq]
      rw [hneg] at hlev
      refine hlev.trans ?_
      have hbase0 : 0 ≤ Cc ^ b⁻¹ * (C4 * (d : ℝ)) ^ (1 - b⁻¹) :=
        mul_nonneg (Real.rpow_nonneg hCc _) (Real.rpow_nonneg (by positivity) _)
      have hd_nn : 0 ≤ (d : ℝ) ^ (-(1 / 2 + η) * (r : ℝ)) := Real.rpow_nonneg hd0.le _
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h5 hbase0) hd_nn
    have hcard : ((Cl * r + 1 : ℕ) : ℝ) ≤ (1 + (Cl : ℝ)) * (1 + (r : ℝ)) := by
      push_cast
      have hCl0 : (0 : ℝ) ≤ Cl := Nat.cast_nonneg Cl
      have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
      nlinarith
    calc ∑ k ∈ range (Cl * r + 1),
            ∑ γ ∈ (Walks.pfrom G x).filter
              (fun γ => γ.length = k + 1 ∧ (rx G d W (γ.getLastD x) : ℝ) < ε * (r : ℝ)), |c γ|
        ≤ ∑ _k ∈ range (Cl * r + 1),
            Cc ^ b⁻¹ * (C4 * (d : ℝ)) ^ (1 - b⁻¹) * ((1 + (Cl : ℝ)) * (1 + (r : ℝ))) ^ 5 *
              (d : ℝ) ^ (-(1 / 2 + η) * (r : ℝ)) := Finset.sum_le_sum hterm
      _ = ((Cl * r + 1 : ℕ) : ℝ) *
            (Cc ^ b⁻¹ * (C4 * (d : ℝ)) ^ (1 - b⁻¹) * ((1 + (Cl : ℝ)) * (1 + (r : ℝ))) ^ 5 *
              (d : ℝ) ^ (-(1 / 2 + η) * (r : ℝ))) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ((1 + (Cl : ℝ)) * (1 + (r : ℝ))) *
            (Cc ^ b⁻¹ * (C4 * (d : ℝ)) ^ (1 - b⁻¹) * ((1 + (Cl : ℝ)) * (1 + (r : ℝ))) ^ 5 *
              (d : ℝ) ^ (-(1 / 2 + η) * (r : ℝ))) :=
          mul_le_mul_of_nonneg_right hcard
            (mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg hCc _)
              (Real.rpow_nonneg (by positivity) _)) (by positivity))
              (Real.rpow_nonneg hd0.le _))
      _ = M0 * (1 + (r : ℝ)) ^ 6 * (d : ℝ) ^ (-(1 / 2 + η) * (r : ℝ)) := by
          rw [hM0_def]; ring
  -- Square and absorb `(1 + r)^12 / a^r ≤ Ka` and `d^{-r} ≤ V(x)`
  have hS0 : 0 ≤ ∑ γ ∈ S, |c γ| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hsq := pow_le_pow_left₀ hS0 hsum_le 2
  have hd_sq : ((d : ℝ) ^ (-(1 / 2 + η) * (r : ℝ))) ^ 2 = ((d : ℝ)⁻¹) ^ r * (a ^ r)⁻¹ := by
    rw [← Real.rpow_natCast ((d : ℝ) ^ _), ← Real.rpow_mul hd0.le]
    have hex : -(1 / 2 + η) * (r : ℝ) * ((2 : ℕ) : ℝ) = -(r : ℝ) + -(2 * η * (r : ℝ)) := by
      push_cast; ring
    rw [hex, Real.rpow_add hd0, Real.rpow_neg hd0.le, Real.rpow_natCast, inv_pow,
      Real.rpow_neg hd0.le, ha_def, ← Real.rpow_natCast ((d : ℝ) ^ (2 * η)),
      ← Real.rpow_mul hd0.le]
  have hpoly : (1 + (r : ℝ)) ^ 12 * (a ^ r)⁻¹ ≤ Ka := by
    have h1 := p15_small_aux.poly_le_const_mul_pow ha r
    rw [← hKa_def] at h1
    have har : 0 < a ^ r := pow_pos ha0 r
    calc (1 + (r : ℝ)) ^ 12 * (a ^ r)⁻¹
        ≤ (Ka * a ^ r) * (a ^ r)⁻¹ := mul_le_mul_of_nonneg_right h1 (inv_nonneg.2 har.le)
      _ = Ka := by field_simp
  have hVr : ((d : ℝ)⁻¹) ^ r ≤ Vc G d W x := p15_small_aux.inv_pow_rIdx_le hd (hVpos x)
  calc (∑ γ ∈ S, |c γ|) ^ 2
      ≤ (M0 * (1 + (r : ℝ)) ^ 6 * (d : ℝ) ^ (-(1 / 2 + η) * (r : ℝ))) ^ 2 := hsq
    _ = M0 ^ 2 * ((1 + (r : ℝ)) ^ 12 * ((d : ℝ) ^ (-(1 / 2 + η) * (r : ℝ))) ^ 2) := by ring
    _ = M0 ^ 2 * (((1 + (r : ℝ)) ^ 12 * (a ^ r)⁻¹) * ((d : ℝ)⁻¹) ^ r) := by
        rw [hd_sq]; ring
    _ ≤ M0 ^ 2 * (Ka * Vc G d W x) := by
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg M0)
        exact mul_le_mul hpoly hVr (by positivity) hKa0
    _ = M0 ^ 2 * Ka * Vc G d W x := by ring

end CritFPTAS.SCCutsPre.N

#print axioms CritFPTAS.SCCutsPre.N.p15_small_proof
