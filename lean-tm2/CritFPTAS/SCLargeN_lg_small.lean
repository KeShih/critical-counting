import CritFPTAS.SCLargeDefs
import CritFPTAS.SCTransportFinal
import CritFPTAS.scclkrowsN_rdn_term

/-!
# SC-LARGE node `lg_small` (`proof/large.md:21`, `SCLargeNodes.lean:81`)

Unconditional proof of `LgSmallStmt d` from `SCLargeDefs` and root modules, combining the
per-scale charge (`SCLargeN_charge.lean`) and fibre sum (`SCLargeN_small.lean`).
-/

noncomputable section

namespace CritFPTAS.SCLarge

open Finset Walks SCPositive

private lemma lg_small_V0_nonneg {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (d : ℕ) {h : V → ℝ} (hh : ∀ x, 0 ≤ h x) (x : V) :
    0 ≤ SCTransport.V0 G d h x := by
  unfold SCTransport.V0 SCTransport.Sop
  refine le_min zero_le_one (Finset.sum_nonneg fun l _ => mul_nonneg (by positivity)
    (Finset.sum_nonneg fun y _ => mul_nonneg (SCPos0.greenLen_nonneg G d l x y) ?_))
  have hE := SCPos0.posE_nonneg G d y
  have hN : (0 : ℝ) ≤ (Fintype.card V : ℝ)⁻¹ := inv_nonneg.2 (Nat.cast_nonneg _)
  linarith [hh y]

private lemma lg_small_fiber {ι V : Type} [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V]
    (R : LgRows ι V) (k : ℕ) :
    ∑ i ∈ univ.filter (fun i => R.sc i = k), R.wt i =
      ∑ z, ∑ i ∈ univ.filter (fun i => R.org i = z ∧ R.sc i = k), R.wt i := by
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hk : R.sc i = k <;> simp [hk]

private lemma lg_small_q4Maj_sum {d : ℕ} (hd : 2 ≤ d) {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hdeg : ∀ v, G.degree v ≤ d + 1)
    (c₀ : ℝ) (B : ℕ) (h W : V → ℝ) (S : Finset V) (k : ℕ) :
    ∑ z, SCTransport.q4Maj G d c₀ B h W S k z ≤ 2 * ((B : ℝ) + 1) * (S.card : ℝ) := by
  have hd1 : 1 ≤ d := by omega
  have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hrow : ∀ x j, ∑ z, greenLen G d j x z ≤ 2 := fun x j =>
    SCClkRows.NP.rdn_term_rowsum_greenLen G d hd1 hdeg j x
  have hq : ∀ z, SCTransport.q4Maj G d c₀ B h W S k z ≤
      ((2 : ℝ) ^ k)⁻¹ * ∑ x ∈ S, ∑ j ∈ range (B * 2 ^ k + 1), greenLen G d j x z := by
    intro z
    unfold SCTransport.q4Maj
    have hs : 0 ≤ ∑ x ∈ S, ∑ j ∈ range (B * 2 ^ k + 1), greenLen G d j x z :=
      Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun j _ => SCPos0.greenLen_nonneg G d j x z
    have hi : (if SCTransport.Vfun G d h W z ≤ (d : ℝ) ^ (-((2 : ℝ) ^ k) / (10 * c₀)) then
        (1 : ℝ) else 0) ≤ 1 := by split_ifs <;> norm_num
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
        rw [← Finset.mul_sum]
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_comm]
    _ ≤ ((2 : ℝ) ^ k)⁻¹ * ∑ x ∈ S, ∑ j ∈ range (B * 2 ^ k + 1), (2 : ℝ) := by
        gcongr with x _ j _
        exact hrow x j
    _ = ((2 : ℝ) ^ k)⁻¹ * ((S.card : ℝ) * (((B : ℝ) * 2 ^ k + 1) * 2)) := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast
        ring
    _ ≤ 2 * ((B : ℝ) + 1) * (S.card : ℝ) := by
        have hc : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
        have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
        rw [show ((2 : ℝ) ^ k)⁻¹ * ((S.card : ℝ) * (((B : ℝ) * 2 ^ k + 1) * 2)) =
            2 * (S.card : ℝ) * ((B : ℝ) + ((2 : ℝ) ^ k)⁻¹) by field_simp]
        have h3 : ((2 : ℝ) ^ k)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1
        nlinarith

private lemma lg_small_one_le {d : ℕ} (hd : 2 ≤ d) {c₀ v : ℝ} (hc₀ : 0 < c₀) (hv : 0 < v)
    (hv1 : v ≤ 1) {k : ℕ} (hk : SCTransport.scIdx d c₀ v = k) :
    1 ≤ (d : ℝ) ^ ((2 : ℝ) ^ (k + 1) / c₀) * v := by
  have h := (SCTransport.scale_bounds hd hc₀ hv hv1).1
  rw [hk] at h
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have e : -(2 * (2 : ℝ) ^ k) / c₀ = -((2 : ℝ) ^ (k + 1) / c₀) := by
    rw [pow_succ]; ring
  rw [e, Real.rpow_neg hd0.le] at h
  have hp : 0 < (d : ℝ) ^ ((2 : ℝ) ^ (k + 1) / c₀) := Real.rpow_pos_of_pos hd0 _
  have := (inv_lt_iff_one_lt_mul₀' hp).1 h
  linarith

private lemma lg_small_scale {d : ℕ} (hd : 2 ≤ d) (B : ℕ) (K C₂ Ch c₀ : ℝ)
    (hC₂ : 0 ≤ C₂) (hc₀ : 0 < c₀) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        (∀ v, G.degree v ≤ d + 1) → ∀ h W : V → ℝ, (∀ x, 0 ≤ h x ∧ h x ≤ Ch) →
        (∀ x, ∑ y, greenFn G d x y * h y ≤ Ch) → (∀ x, 0 ≤ W x) →
        ∀ (P : List V) (ι : Type) [Fintype ι] [DecidableEq ι] (R : LgRows ι V),
          LgQ4 G d K C₂ c₀ B h W (SCTransport.setA G P) R → ∀ k : ℕ,
            ∑ i ∈ univ.filter (fun i => R.sc i = k), R.wt i ≤
              C * (d : ℝ) ^ ((2 : ℝ) ^ (k + 1) / c₀) * (zL G d K h P + ∑ x, W x) := by
  obtain ⟨Cl, hCl, Hl⟩ := SCTransport.sop_l1 hd
  obtain ⟨_, _, Hv⟩ := SCTransport.v_bundle hd Ch
  refine ⟨2 * C₂ * ((B : ℝ) + 1) * (1 + Cl), by positivity, ?_⟩
  intro V _ _ G _ hdeg h W hh hGh hW P ι _ _ R hQ k
  set A := SCTransport.setA G P with hA
  set S := SCTransport.retSet G d K c₀ h W A k
  set D := (d : ℝ) ^ ((2 : ℝ) ^ (k + 1) / c₀)
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hD0 : 0 ≤ D := (Real.rpow_pos_of_pos hd0 _).le
  have hVb := (Hv V G hdeg h hh hGh W hW).1
  have s1 : ∑ i ∈ univ.filter (fun i => R.sc i = k), R.wt i ≤
      C₂ * ∑ z, SCTransport.q4Maj G d c₀ B h W S k z := by
    rw [lg_small_fiber R k, Finset.mul_sum]
    exact Finset.sum_le_sum fun z _ => hQ.2 k z
  have s2 := lg_small_q4Maj_sum hd G hdeg c₀ B h W S k
  have s3 : (S.card : ℝ) ≤ D * ∑ x ∈ A, SCTransport.Vfun G d h W x := by
    have hsub : S ⊆ SCTransport.srcSet G d c₀ h W A k := Finset.sdiff_subset
    have hsubA : SCTransport.srcSet G d c₀ h W A k ⊆ A := Finset.filter_subset _ _
    calc (S.card : ℝ) ≤ (SCTransport.srcSet G d c₀ h W A k).card := by
          exact_mod_cast Finset.card_le_card hsub
      _ = ∑ _x ∈ SCTransport.srcSet G d c₀ h W A k, (1 : ℝ) := by simp
      _ ≤ ∑ x ∈ SCTransport.srcSet G d c₀ h W A k, D * SCTransport.Vfun G d h W x := by
          refine Finset.sum_le_sum fun x hx => ?_
          exact lg_small_one_le hd hc₀ (hVb x).1 (hVb x).2.1 (Finset.mem_filter.1 hx).2
      _ ≤ ∑ x ∈ A, D * SCTransport.Vfun G d h W x :=
          Finset.sum_le_sum_of_subset_of_nonneg hsubA fun x _ _ =>
            mul_nonneg hD0 (hVb x).1.le
      _ = D * ∑ x ∈ A, SCTransport.Vfun G d h W x := by rw [Finset.mul_sum]
  obtain ⟨_, _, _, HN⟩ := SCPathCount.n1a hd
  have hpc : 1 ≤ SCPathCount.pcN1a d V G P := (HN V G hdeg).1 P
  have hth : 0 ≤ SCTransport.thetaDy G d K A := tsum_nonneg fun _ => by positivity
  have hV0sum : 0 ≤ ∑ x ∈ A, SCTransport.V0 G d h x :=
    Finset.sum_nonneg fun x _ => lg_small_V0_nonneg G d (fun y => (hh y).1) x
  have s4 : ∑ x ∈ A, SCTransport.Vfun G d h W x ≤ zL G d K h P + Cl * ∑ x, W x := by
    have e1 : ∑ x ∈ A, SCTransport.Vfun G d h W x ≤
        ∑ x ∈ A, SCTransport.V0 G d h x + ∑ x ∈ A, SCTransport.Sop G d W x := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun x _ => min_le_right _ _
    have e2 : ∑ x ∈ A, SCTransport.Sop G d W x ≤ ∑ x, SCTransport.Sop G d W x :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun x _ _ =>
        SCTransport.vb_Sop_nonneg G d hW x
    have e3 := Hl V G hdeg W hW
    have e4 : ∑ x ∈ A, SCTransport.V0 G d h x ≤ zL G d K h P := by
      unfold zL; rw [← hA]; linarith
    linarith
  have hW0 : 0 ≤ ∑ x, W x := Finset.sum_nonneg fun x _ => hW x
  have hz : 1 ≤ zL G d K h P := by unfold zL; rw [← hA]; linarith
  calc ∑ i ∈ univ.filter (fun i => R.sc i = k), R.wt i
      ≤ C₂ * (2 * ((B : ℝ) + 1) * (S.card : ℝ)) := s1.trans (mul_le_mul_of_nonneg_left s2 hC₂)
    _ ≤ C₂ * (2 * ((B : ℝ) + 1) * (D * (zL G d K h P + Cl * ∑ x, W x))) := by
        gcongr
        exact s3.trans (mul_le_mul_of_nonneg_left s4 hD0)
    _ ≤ C₂ * (2 * ((B : ℝ) + 1) * (D * ((1 + Cl) * (zL G d K h P + ∑ x, W x)))) := by
        gcongr
        nlinarith
    _ = 2 * C₂ * ((B : ℝ) + 1) * (1 + Cl) * D * (zL G d K h P + ∑ x, W x) := by ring

/-- Bounded-scale weight charge (`proof/large.md:21`, `SCLargeNodes.lean:81`). -/
theorem lg_small_proof {d : ℕ} (hd : 2 ≤ d) : LgSmallStmt d := by
  intro B k₀ K C₂ Ch c₀ _ hC₂ _ hc₀
  obtain ⟨C', hC', hbound⟩ := lg_small_scale hd B K C₂ Ch c₀ hC₂ hc₀
  refine ⟨C' * ∑ k ∈ range k₀, (d : ℝ) ^ ((2 : ℝ) ^ (k + 1) / c₀), ?_, ?_⟩
  · exact mul_nonneg hC' (sum_nonneg fun k _ => Real.rpow_nonneg (Nat.cast_nonneg d) _)
  · intro V _ _ G _ hdeg h W hh hgreen hW P ι _ _ R hQ4
    have hmaps : ∀ i ∈ univ.filter (fun i => R.sc i < k₀), R.sc i ∈ range k₀ := fun i hi =>
      mem_range.2 (mem_filter.1 hi).2
    rw [← sum_fiberwise_of_maps_to hmaps, mul_sum, sum_mul]
    refine sum_le_sum fun k hk => ?_
    have hk' : k < k₀ := mem_range.1 hk
    have hset : (univ.filter (fun i => R.sc i < k₀)).filter (fun i => R.sc i = k) =
        univ.filter (fun i => R.sc i = k) := by
      rw [filter_filter]
      exact filter_congr fun i _ => ⟨fun h => h.2, fun h => ⟨h ▸ hk', h⟩⟩
    rw [hset]
    exact hbound V G hdeg h W hh hgreen hW P ι R hQ4 k

end CritFPTAS.SCLarge
