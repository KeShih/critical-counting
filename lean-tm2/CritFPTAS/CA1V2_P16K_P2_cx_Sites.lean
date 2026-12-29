import CritFPTAS.CA1V2_P16K_P2_cx_Visible
import CritFPTAS.CA1V2_P16K_P1b_cx
import CritFPTAS.CA1V2_P16_alt_agy_P1a
import CritFPTAS.CA1V2_P16_alt_agy_SiteGas
import CritFPTAS.CA1V2_P16K2_S

/-!
# The dart price when the occupied darts are sites

For each set E the extension of the avoided sum has exactly the price
exp(δ |E|). The extension remembers the occupied darts even at a set
containing all time sites. Restricting its quotient to time sites is
a separate operation, for which this bound gives no estimate.

`reserve_cost` and `p1aS_proof` need no analytic assumptions.
The route S assembly `kbd_of_site_prices` uses `P16K2.T2`, `P16K2.T3`,
`P16K2S.P3DS` and `P16K2S.P4cS` as hypotheses.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K.P2cx.Sites
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words Predict P16
open altAgy altAgy.W2 P16K2S Classical P21.Occurrence

set_option maxHeartbeats 800000
set_option maxRecDepth 3200
variable {d m : ℕ}

lemma cost_shift {ι : Type} [Fintype ι] [DecidableEq ι]
    {Z : Finset ι → ℂ} (hZ : Z ∅ = 1) (F : Finset ι) (δ : ℝ) :
    Connected.cost Z (shifted F Z) δ = Real.exp (δ * F.card) := by
  have hA : altOpusPI.Decomp.HardCoreForm ({()} : Finset Unit) (fun _ => F)
      (fun _ => 1) Z (shifted F Z) := by
    intro S
    rw [sum_filter, sum_singleton, one_mul]
    rfl
  rw [altCore.cost_hardcore_eq hZ hA (fun _ _ _ _ _ => Subsingleton.elim ..) δ]
  simp

lemma exp_delta (hd : 2 ≤ d) (ε : ℝ) (h : 0 < ε) : Real.exp (δK hd ε h) ≤ 2 := by
  have hd' : δK hd ε h ≤ D0.small hd ε := D0.etaE_le_small hd ε h (D0.tolerance hd ε h)
  have hm := mul_nonneg (thetaW_pos hd).le (Real.sqrt_nonneg (d : ℝ))
  apply (Real.le_log_iff_exp_le (by norm_num : (0:ℝ) < 2)).mp
  linarith only [hd', hm, altNamed.small_le_quarter hd ε h, Real.log_two_gt_d9]

section Extension
variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par)
  (x : Instc d) (w : Word d x.t)
  (η : D6.Sample (plan hd Q ε h) p x) (a : D7.Cover (plan hd Q ε h) p x)
  (u : U3) (z v : ℂ) (θ : Fin x.t → Fin m)
local notation "L₀" => (plan hd Q ε h)
local notation "Z" => (optionalS hd Q ε h p x w η a u z v θ)

lemma optional_eq_avoid (S : Finset (altAgy.Site' x)) :
    Z S = optAvoid hd Q ε h p x w η a u z v θ (siteAvoid x S) (siteTime x S) := by
  unfold optionalS optAvoid fpS fp dts
  refine sum_congr ?_ fun _ _ => rfl
  ext i
  simp only [mem_filter, footprint'_subset_iff_time_dart]

lemma optional_eq (hx : OK (L₀).K ε p x) (hw : x.P.live w) :
    Z = optional' hd Q ε h p x w η a u z v θ := by
  funext S
  rw [optional_eq_avoid, optional'_eq_optGas_Zavoid, optAvoid_eq_Zavoid _ _ _ _ _ _ _ _ _ _ _ _ _ hx hw]

/-- Reserve the actual output darts before restricting the gas. -/
def reserve (E : Finset (D8.Dart x)) (S : Finset (altAgy.Site' x)) : ℂ :=
  if E.image Sum.inr ⊆ S then
    optAvoid hd Q ε h p x w η a u z v θ (siteAvoid x S ∪ E) (siteTime x S)
  else 0

lemma reserve_univ (E : Finset (D8.Dart x)) :
    reserve hd Q ε h p x w η a u z v θ E univ =
      optAvoid hd Q ε h p x w η a u z v θ E univ := by
  simp [reserve, siteAvoid_univ, siteTime_univ]

lemma reserve_eq (E : Finset (D8.Dart x)) :
    reserve hd Q ε h p x w η a u z v θ E = shifted (E.image Sum.inr) Z := by
  funext S
  have ht : siteTime x (S \ E.image Sum.inr) = siteTime x S := by
    ext t
    simp [mem_siteTime_iff]
  have he : siteAvoid x (S \ E.image Sum.inr) = siteAvoid x S ∪ E := by
    ext q
    simp [mem_siteAvoid_iff, imp_iff_not_or]
  rw [reserve, shifted, optional_eq_avoid, he, ht]

/-- The corrected cost with exactly the same base 2 as P2. -/
theorem reserve_cost (hx : OK (L₀).K ε p x) (hw : x.P.live w) (E : Finset (D8.Dart x)) :
    Connected.cost Z (reserve hd Q ε h p x w η a u z v θ E) (δK hd ε h) ≤ 2 ^ E.card := by
  rw [reserve_eq, cost_shift (optionalS_empty hd Q ε h p x w η a u z v θ hx hw),
    card_image_of_injective _ Sum.inr_injective, mul_comm, Real.exp_nat_mul]
  exact pow_le_pow_left₀ (Real.exp_pos _).le (exp_delta hd ε h) _

lemma restrict_eq (hx : OK (L₀).K ε p x) (hw : x.P.live w)
    (D : Witness.Sig (permBare x.P w)) (k : Copies.Key d x.t)
    (S : Finset (altAgy.Site' x)) :
    restrictS hd Q ε h p x w η a u z v θ D k S =
      restrict' hd Q ε h p x w η a u z v θ D k S := by
  have hg : 2 ≤ (L₀).block.g := le_trans (by decide : 2 ≤ 6) (le_max_left _ _)
  obtain ⟨e, he⟩ := P21.Occurrence.placements L₀ p x w hx.1 hg
  unfold restrictS restrict'
  refine sum_bij (fun i _ => e i) ?_ (fun _ _ _ _ hi => e.injective hi) ?_ ?_
  · intro i hi
    obtain ⟨h₁, hf⟩ := mem_filter.mp hi
    obtain ⟨h₂, hs⟩ := mem_filter.mp h₁
    refine mem_filter.mpr ⟨mem_placedFinset _ _ _ _ _ _ _ _, ?_⟩
    rw [he]
    exact ⟨(mem_filter.mp h₂).2, hs, hf⟩
  · intro b hb
    obtain ⟨_, hk, hs, hf⟩ := mem_filter.mp hb
    refine ⟨e.symm b, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩,
      ?_⟩, ?_⟩, e.apply_symm_apply _⟩
    · change Copies.key L₀ p x.P w _ = k
      rw [← he (e.symm b), e.apply_symm_apply]
      exact hk
    · change sigOf L₀ p x w _ = D
      rw [← he (e.symm b), e.apply_symm_apply]
      exact hs
    · unfold fpS
      rw [← he (e.symm b), e.apply_symm_apply]
      exact hf
  · intro i _
    rw [raw_eq_rawExact hd Q ε h p x w η a u z v θ hx hw i, he i]

end Extension

/-- Reindex the hard-core form. The extra terms in the frozen required
filter vanish because their matrix output darts repeat. -/
theorem p1aS_proof : P1aS := by
  intro d m hd Q ε h p x hx _ _ w hw _ η _ a u z v θ D k S
  rw [restrict_eq _ _ _ _ _ _ _ _ _ _ _ _ _ hx hw,
    restrict'_hardCoreForm hd Q ε h p x w η a u z v θ hx hw D k S,
    ← optional_eq _ _ _ _ _ _ _ _ _ _ _ _ _ hx hw]
  let L := plan hd Q ε h
  let C := D8.placements L p x w
  have hg : 2 ≤ L.block.g := le_trans (by decide : 2 ≤ 6) (le_max_left _ _)
  obtain ⟨e, he⟩ := P21.Occurrence.placements L p x w hx.1 hg
  have hr (r : PlacedReq hd Q ε h p x w) : C.get (e.symm r.1) = r.1.1.2 := by
    unfold C
    rw [← he (e.symm r.1), e.apply_symm_apply]
  refine sum_of_injOn (fun r => e.symm r.1)
    (fun _ _ _ _ h' => Subtype.ext (e.symm.injective h')) ?_ ?_ ?_
  · intro r hmem
    obtain ⟨hreq, hfp⟩ := mem_filter.mp hmem
    obtain ⟨hs, hk⟩ := (mem_reqClass'_iff _ _ _ _ _ _ _ _ _ _).mp hreq
    have hp := altAgy.p16k_pureReq_of_cutPureReq hd Q ε h p x r.1.1.2 r.2
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_, ?_, ?_⟩, ?_⟩
    · change Copies.key L p x.P w (C.get (e.symm r.1)) = k
      rw [hr r]
      exact hk
    · change sigOf L p x w (C.get (e.symm r.1)) = D
      rw [hr r]
      exact hs
    · rw [show (D8.placements (plan hd Q ε h) p x w).get (e.symm r.1) = r.1.1.2 from hr r]
      exact hp
    · change altAgy.footprint' L x (C.get (e.symm r.1)) ⊆ S
      rw [hr r]
      exact hfp
  · intro i hi hni
    obtain ⟨hreq,hfp⟩ := mem_filter.mp hi
    obtain ⟨_,hk,hs,hp⟩ := mem_filter.mp hreq
    have hcut : ¬ CutPureReq L p x (C.get i) := by
      intro hc
      apply hni
      let r : PlacedReq hd Q ε h p x w := ⟨e i, by rw [he]; exact hc⟩
      refine ⟨r, mem_filter.mpr ⟨(mem_reqClass'_iff _ _ _ _ _ _ _ _ _ _).mpr ?_, ?_⟩,
        e.symm_apply_apply i⟩
      · change sigOf L p x w (e i).1.2 = D ∧ Copies.key L p x.P w (e i).1.2 = k
        rw [he]
        exact ⟨hs, hk⟩
      · change altAgy.footprint' L x (e i).1.2 ⊆ S
        rw [he]
        exact hfp
    rw [raw_eq_rawExact hd Q ε h p x w η a u z v θ hx hw i,
      altAgy.rawExact_eq_zero_of_p16kPureReq_not_cutPureReq hd Q ε h p x w η a u z v θ _ hp hcut,
      zero_mul]
  · intro r _
    rw [raw_eq_rawExact hd Q ε h p x w η a u z v θ hx hw]
    unfold fpS
    rw [show (D8.placements (plan hd Q ε h) p x w).get (e.symm r.1) = r.1.1.2 from hr r]

/-- The second freeze needs no hypothesis about a pointwise dart load. -/
theorem kbd_of_site_prices
    (hT2 : ∀ {d : ℕ} (hd : 2 ≤ d) (ε : ℝ) (h : 0 < ε), P16K2.T2 hd ε h)
    (hT3 : ∀ {d : ℕ} (hd : 2 ≤ d) (ε : ℝ) (h : 0 < ε), P16K2.T3 hd ε h)
    (h3 : P3DS) (h4 : P4cS) : P16.KbdGoal :=
  kbdGoal_of_v2S hT2 hT3 p1aS_proof p1b_proof_cx h3 h4

end CritFPTAS.CA1V2J.P16.P16K.P2cx.Sites
