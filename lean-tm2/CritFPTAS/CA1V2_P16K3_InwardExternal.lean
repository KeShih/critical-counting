import CritFPTAS.CA1V2_P16K3_Multi
import CritFPTAS.CA1V2_P16K3_B22Swap

/-! An alternative reaching only a permanent mark pays at that time site.
The square test can be restricted to the selected family throughout. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.Inward
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words SCProb Predict P21 P16
open altAgy altAgy.W2 P16K P16K.P3acx P16K.V2CX Multi.B22
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 4096
variable {d m : ℕ}

def permanentSites (x : Instc d) (w : Word d x.t) : Finset (Site' x) :=
  (univ.filter fun j : Fin (x.t + 1) => j.val ∈ permBare x.P w).image Sum.inl

theorem external_site {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t}
    {v : List (Part d x.t)} (hc : v ∈ D4.decorate L p x w (v.map Part.hist))
    (hp : Hits (permanents x.P w) v) (hm : ¬ Hits ∅ v) :
    ∃ i ∈ permanentSites x w, i ∈ footprint' L x v := by
  by_contra hn
  apply hm
  intro I hI q hq g b he
  obtain ⟨hb,hh⟩ := hp I hI q hq g b he
  refine ⟨hb,?_⟩
  rcases mem_union.mp hh with hπ | hi
  · obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp hI
    obtain ⟨k,hk⟩ := List.mem_iff_getElem?.mp hq
    obtain ⟨hg,hu⟩ := alt_range hc hj hk he
    let i : Fin (x.t + 1) := ⟨q.1.pos + g, Nat.lt_succ_of_le hu⟩
    have hwin : i.val ∈ I.recd.base.wins := by
      have hw : i.val ∈ q.1.suppWin := by
        rw [RowD.suppWin,he]
        exact mem_Icc.mpr ⟨Nat.add_le_add_left hg _,le_rfl⟩
      have haux (rs : List RowD) (hr : q.1 ∈ rs) :
          i.val ∈ (rs.map RowD.suppWin).foldr (· ∪ ·) ∅ := by
        induction rs with
        | nil => cases hr
        | cons r rs ih =>
          rcases List.mem_cons.mp hr with rfl | h'
          · exact mem_union_left _ hw
          · exact mem_union_right _ (ih h')
      exact haux _ (List.of_mem_zip hq).1
    have ht : i ∈ Fibre.sites L I := mem_insert_of_mem (mem_filter.mpr
      ⟨mem_univ _,mem_union_left _ (mem_union_right _ hwin)⟩)
    have hfoot := (W2.mem_footprint_iff L v i).mpr ⟨I,hI,ht⟩
    exfalso
    refine hn ⟨Sum.inl i,mem_image_of_mem Sum.inl (mem_filter.mpr ⟨mem_univ _,hπ⟩),?_⟩
    rw [footprint'_eq_union]
    exact mem_union_left _ (mem_image_of_mem Sum.inl hfoot)
  · exact mem_union_right _ hi

theorem incident_sq {ι γ : Type} [Fintype ι] [DecidableEq ι] [Fintype γ] [DecidableEq γ]
    (S : SCCube.PlacementSys ι γ) (δ : ℝ) (hδ : 0 ≤ δ) (r : γ → ℝ)
    (hr : ∀ c, 0 ≤ r c) (C B : Finset γ) (T : Finset ι) (hsub : B ⊆ C)
    (hcov : ∀ c ∈ B, ∃ i ∈ T, i ∈ S.supp c) :
    (∑ c ∈ B, r c) ^ 2 ≤ T.card * S.Qsum δ r C := by
  have hb : (∑ c ∈ B, r c) ≤ ∑ i ∈ T, S.load δ r C i := by
    refine (sum_le_sum_filter_of_exists B T (fun i c => i ∈ S.supp c) r hr hcov).trans ?_
    refine sum_le_sum fun i _ => ?_
    refine (sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ hsub)
      (fun c _ _ => hr c)).trans ?_
    refine sum_le_sum fun c _ => ?_
    exact le_mul_of_one_le_left (hr c) (Real.one_le_exp (by positivity))
  exact (pow_le_pow_left₀ (sum_nonneg fun c _ => hr c) hb 2).trans
    ((sq_sum_le_card_mul_sum_sq (s := T) (f := S.load δ r C)).trans
      (mul_le_mul_of_nonneg_left
        (sum_le_sum_of_subset_of_nonneg (subset_univ T) (fun _ _ _ => sq_nonneg _))
        (Nat.cast_nonneg _)))

theorem external_sum (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
    (p : Par) (x : Instc d) (f : Predict.Units hd Q ε h p x)
    (w : Word d x.t) (η : D6.Sample (plan hd Q ε h) p x)
    (a : D7.Cover (plan hd Q ε h) p x) (hf : Predict.Nonneg hd Q ε h p x f)
    (hw : x.P.live w) (F : List (Part d x.t) → Prop)
    (hs : (V2CX.Markers.sys (V2CX.sites hd Q ε h p x w)
        (V2CX.occupied hd Q ε h p x w)).Qsum (δK hd ε h) (atRadius hd Q ε h p x w η a)
        ((Multi.cleanSet hd Q ε h p x w).filter fun c => F c.1.1.2) ≤
      issueRate hd ε h * scoreEOf hd Q ε h p x f w η a) :
    (∑ c ∈ (((Multi.cleanSet hd Q ε h p x w).filter (fun c => F c.1.1.2)).filter
      (fun c => Hits (permanents x.P w) c.1.1.2)).filter (fun c => ¬ Hits ∅ c.1.1.2),
      atRadius hd Q ε h p x w η a c) ≤
      (D0.tolerance hd ε h).χ * scoreEOf hd Q ε h p x f w η a / 32 := by
  let L := plan hd Q ε h
  let E := scoreEOf hd Q ε h p x f w η a
  let χ := (D0.tolerance hd ε h).χ
  let C := (Multi.cleanSet hd Q ε h p x w).filter fun c => F c.1.1.2
  let B := (C.filter fun c => Hits (permanents x.P w) c.1.1.2).filter
    fun c => ¬ Hits ∅ c.1.1.2
  let S := V2CX.Markers.sys (V2CX.sites hd Q ε h p x w) (V2CX.occupied hd Q ε h p x w)
  let r := atRadius hd Q ε h p x w η a
  have hr (c) : 0 ≤ r c := by
    have := D0.tube_pos hd ε h
    unfold r atRadius
    positivity
  have hcov (c) (hc : c ∈ B) : ∃ i ∈ permanentSites x w, i ∈ S.supp c := by
    obtain ⟨hc',hm⟩ := mem_filter.mp hc
    have hcomp := ((Occurrence.placed_mem L p x w).mp c.1.2).2
    exact external_site (hcomp.resolve_left c.2.2.1).1 (mem_filter.mp hc').2 hm
  have hsq := incident_sq S _ (δK_pos hd ε h).le r hr C B (permanentSites x w)
    (fun _ hc => (mem_filter.mp (mem_filter.mp hc).1).1) hcov
  have hE : 0 ≤ E := zero_le_one.trans (scoreB26_ge_one _ _ _ _ (fun b _ _ a => hf b a _)
    (obstacle_ge hd ε) w η a)
  have hcard : (permanentSites x w).card ≤ (permBare x.P w).card := by
    refine card_image_le.trans ?_
    rw [← card_image_of_injOn (f := Fin.val) (fun _ _ _ _ h' => Fin.ext h')]
    exact card_le_card fun n hn => by
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hn
      exact (mem_filter.mp hi).2
  have hπ : ((permanentSites x w).card : ℝ) ≤ cPiB25 d * E :=
    (Nat.cast_le.mpr hcard).trans
      ((target_pi_count_rObs (by omega : 1 ≤ d) x.P w (x.P.sdl_bareLive_of_live w hw)).2.2 _
        (scoreB26_ge _ _ _ _ (fun b _ _ a => hf b a _) (obstacle_ge hd ε) w η a))
  have hχ : 0 < χ := (D0.tolerance_pos hd ε h).1
  have hc := altAgyR2.cPiB25_pos d
  have hd' : 0 < d := by omega
  have hrate : issueRate hd ε h * ((d : ℝ) ^ 2 * cPiB25 d) ≤ (χ / 16) ^ 2 :=
    (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have h4 : (4 : ℝ) ≤ (d : ℝ) ^ 2 := by
    exact_mod_cast (show 4 ≤ d ^ 2 from Nat.pow_le_pow_left hd 2)
  have hb : cPiB25 d * issueRate hd ε h ≤ (χ / 32) ^ 2 := by
    have h' := (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h4 hc.le)
      (issueRate_pos hd ε h).le).trans hrate
    linarith only [h']
  apply le_of_sq_le_sq _ (show 0 ≤ χ * E / 32 by positivity)
  refine hsq.trans ?_
  calc
    _ ≤ (cPiB25 d * E) * (issueRate hd ε h * E) :=
      mul_le_mul hπ hs (sum_nonneg fun _ _ => sq_nonneg _) (mul_nonneg hc.le hE)
    _ = (cPiB25 d * issueRate hd ε h) * E ^ 2 := by ring
    _ ≤ (χ / 32) ^ 2 * E ^ 2 := mul_le_mul_of_nonneg_right hb (sq_nonneg _)
    _ = (χ * E / 32) ^ 2 := by ring

end CritFPTAS.CA1V2J.P16.P16K3.Inward
