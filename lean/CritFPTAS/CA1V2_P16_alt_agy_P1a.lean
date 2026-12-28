import CritFPTAS.CA1V2_P16_alt_agy_W2_Cut
import CritFPTAS.CA1V2_P16K_I

/-!
# CA-1 v2, P16 (`altAgy`). Unconditional proof of frozen piece `P16K.P1a`

Bridges `W2_Cut.cut_restrict_dartHardCore` and `W2_Cut.cut_optional_avoid_eq_dartPartSum`
directly to the frozen coordinator piece `P16K.P1a` (`CA1V2_P16K_I.lean:241`):
* `cutOptGas_Zavoid_eq_optAvoid`: identifies `(cutOptGas ...).Zavoid E U` with `P16K.optAvoid E U`.
* `p16k_pureReq_of_cutPureReq`: every time-site purely-required placement satisfies `P16K.PureReq`.
* `rawExact_eq_zero_of_p16kPureReq_not_cutPureReq`: any `P16K.PureReq` placement that fails
  `CutPureReq` has a repeated matrix output dart, hence `rawExact = 0`.
* **`p1a_proof : P16K.P1a`**: unconditional proof of `P16K.P1a` with zero extra hypotheses.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.altAgy

open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words D4 P21 P16
open P21.Occurrence
open CritFPTAS.CA1V2J.P16.altAgy.W2

set_option maxHeartbeats 600000
set_option maxRecDepth 4096

section P1aBridge
variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d) (w : Word d x.t)
  (η : D6.Sample (plan hd Q ε h) p x) (a : D7.Cover (plan hd Q ε h) p x)
  (u : U3) (z_v v : ℂ) (θ : Fin x.t → Fin m)

local notation "L₀" => (plan hd Q ε h)
local notation "C₀" => (D8.placements (plan hd Q ε h) p x w)

/-- `(cutOptGas ...).Zavoid E U` equals `P16K.optAvoid ... E U` identically. -/
theorem cutOptGas_Zavoid_eq_optAvoid (hx : OK (L₀).K ε p x) (hw : x.P.live w)
    (E : Finset (D8.Dart x)) (U : Finset (Fin (x.t + 1))) :
    (cutOptGas hd Q ε h p x w η a u z_v v θ).Zavoid E U =
      P16K.optAvoid hd Q ε h p x w η a u z_v v θ E U := by
  classical
  have hr : 1 ≤ p.R := hx.1
  have hg : 2 ≤ (L₀).block.g := le_trans (by decide : 2 ≤ 6) (le_max_left _ _)
  obtain ⟨ePl, hePl⟩ := Occurrence.placements L₀ p x w hr hg
  rw [← cut_optional_avoid_eq_dartPartSum hd Q ε h p x w η a u z_v v θ hx hw U E]
  unfold P16K.optAvoid P16K.fp P16K.dts
  refine Finset.sum_bij (fun z _ => ePl.symm z) ?_ ?_ ?_ ?_
  · intro z hz
    obtain ⟨_, ho, hfp, hdj⟩ := mem_filter.mp hz
    refine mem_filter.mpr ⟨mem_univ _, ?_, ?_, ?_⟩
    · rw [← hePl (ePl.symm z), ePl.apply_symm_apply]; exact ho
    · rw [← hePl (ePl.symm z), ePl.apply_symm_apply]; exact hfp
    · rw [← hePl (ePl.symm z), ePl.apply_symm_apply]; exact hdj
  · intro z₁ _ z₂ _ heq; exact ePl.symm.injective heq
  · intro i hi
    obtain ⟨_, ho, hfp, hdj⟩ := mem_filter.mp hi
    refine ⟨ePl i, mem_filter.mpr ⟨mem_univ _, ?_, ?_, ?_⟩, ePl.symm_apply_apply i⟩
    · rw [hePl i]; exact ho
    · rw [hePl i]; exact hfp
    · rw [hePl i]; exact hdj
  · intro z _
    rw [raw_eq_rawExact hd Q ε h p x w η a u z_v v θ hx hw (ePl.symm z),
      ← hePl (ePl.symm z), ePl.apply_symm_apply]

/-- Every time-site purely-required placement (`CutPureReq`) satisfies `P16K.PureReq`. -/
theorem p16k_pureReq_of_cutPureReq (c : List (Part d x.t))
    (hc : CutPureReq L₀ p x c) : P16K.PureReq hd Q ε h p x c := by
  intro c₁ c₂ hperm hne hopt2 hdj'
  have hdj := ((disjoint_footprint'_iff L₀ x c₁ c₂).mp hdj').1
  have hnonOpt_sub : cutNonOptSites L₀ p x c ⊆ Fibre.footprint L₀ c₁ := by
    classical
    intro s hs
    obtain ⟨I, hI, hsI⟩ := (mem_footprint_iff L₀ _ s).mp hs
    obtain ⟨hIc, hno⟩ := List.mem_filter.mp hI
    have hno' : ¬ isOptPart L₀ p x I := by simpa using hno
    rcases List.mem_append.mp (hperm.subset hIc) with h1 | h2
    · exact (mem_footprint_iff L₀ c₁ s).mpr ⟨I, h1, hsI⟩
    · exact (hno' (hopt2 I h2)).elim
  have hcl_sub : cutReqClosure L₀ p x c ⊆ Fibre.footprint L₀ c₁ := by
    refine cutReachSites_subset_of_closed L₀ c hnonOpt_sub fun I hIc hnd => ?_
    rcases List.mem_append.mp (hperm.subset hIc) with h1 | h2
    · exact (footprint_subset_iff L₀ c₁ _).mp Subset.rfl I h1
    · exfalso
      apply hnd
      exact disjoint_left.mpr fun s hsI hs1 =>
        disjoint_left.mp hdj hs1 ((mem_footprint_iff L₀ c₂ s).mpr ⟨I, h2, hsI⟩)
  have hfp_sub : Fibre.footprint L₀ c ⊆ Fibre.footprint L₀ c₁ := hc.trans hcl_sub
  cases hc₂ : c₂ with
  | nil => exact hne hc₂
  | cons I rest =>
    obtain ⟨s, hs⟩ := sites_nonempty L₀ I
    have hs2 : s ∈ Fibre.footprint L₀ c₂ := by
      rw [hc₂]; exact mem_union_left _ hs
    have hs1 : s ∈ Fibre.footprint L₀ c₁ := by
      apply hfp_sub
      rw [footprint_perm L₀ hperm, footprint_append]
      exact mem_union_right _ hs2
    exact disjoint_left.mp hdj hs1 hs2

private lemma nodup_append_not_disjoint {α : Type*} [DecidableEq α] {l₁ l₂ : List α}
    (hnd : (l₁ ++ l₂).Nodup) : Disjoint l₁.toFinset l₂.toFinset := by
  refine disjoint_left.mpr fun a ha1 ha2 => ?_
  have h1 : a ∈ l₁ := List.mem_toFinset.mp ha1
  have h2 : a ∈ l₂ := List.mem_toFinset.mp ha2
  exact (List.nodup_append.mp hnd).2.2 a h1 a h2 rfl

private lemma darts_matrixRows_perm {c c' : List (Part d x.t)} (hp : c.Perm c') :
    (P7.Matrix.darts x (P7.matrixRows x c)).Perm (P7.Matrix.darts x (P7.matrixRows x c')) := by
  induction hp with
  | nil => exact .refl _
  | cons I _ ih =>
    simp only [darts_matrixRows_cons]
    exact ih.append_left _
  | swap I J l =>
    simp only [darts_matrixRows_cons, ← List.append_assoc]
    exact List.Perm.append_right _ List.perm_append_comm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Any `P16K.PureReq` placement that fails `CutPureReq` has a repeated matrix output dart,
so `rawExact = 0`. -/
theorem rawExact_eq_zero_of_p16kPureReq_not_cutPureReq (c : List (Part d x.t))
    (hp : P16K.PureReq hd Q ε h p x c) (hnc : ¬ CutPureReq L₀ p x c) :
    rawExact hd Q ε h p x w η a u z_v v θ c = 0 := by
  classical
  let T := cutReqClosure L₀ p x c
  let Q_T : Part d x.t → Bool := fun I => decide (Fibre.sites L₀ I ⊆ T)
  let c₁ := c.filter Q_T
  let c₂ := c.filter fun I => !Q_T I
  have hperm : c.Perm (c₁ ++ c₂) := perm_filter_append_not c Q_T
  have ⟨hfp1, _, hopt2, hdjT⟩ := cutReqClosure_split_props L₀ p x c
  have hdj_fp : Disjoint (Fibre.footprint L₀ c₁) (Fibre.footprint L₀ c₂) := hfp1.symm ▸ hdjT
  have hc2_ne : c₂ ≠ [] := by
    intro hnil
    apply hnc
    unfold CutPureReq
    have hperm1 : c.Perm c₁ := by simpa [hnil] using hperm
    rw [footprint_perm L₀ hperm1, hfp1]
  have hndj' : ¬ Disjoint (footprint' L₀ x c₁) (footprint' L₀ x c₂) :=
    hp c₁ c₂ hperm hc2_ne hopt2
  have hndj_darts : ¬ Disjoint (matDarts x c₁) (matDarts x c₂) := fun hdj_d =>
    hndj' ((disjoint_footprint'_iff L₀ x c₁ c₂).mpr ⟨hdj_fp, hdj_d⟩)
  have hnot_nodup : ¬ (P7.Matrix.darts x (P7.matrixRows x c)).Nodup := by
    intro hnd
    have hnd_app : (P7.Matrix.darts x (P7.matrixRows x c₁) ++
        P7.Matrix.darts x (P7.matrixRows x c₂)).Nodup := by
      have hp_d := darts_matrixRows_perm x hperm
      rw [darts_matrixRows_append] at hp_d
      exact (hp_d.nodup_iff).mp hnd
    exact hndj_darts (nodup_append_not_disjoint hnd_app)
  unfold rawExact
  rw [if_neg hnot_nodup]
  simp

end P1aBridge

/-- **Unconditional proof of frozen piece `P16K.P1a`** (`CA1V2_P16K_I.lean:241`):
every class sum `Fibre.restrict D k S` factors cleanly into required configurations
`P16K.reqIdx D k` times the dart-avoiding optional gas `P16K.optAvoid`. -/
theorem p1a_proof : P16K.P1a := by
  classical
  intro d m hd Q ε h p x hx _ _ w hw _ η _ a u z_v v θ D k S
  let L₀ := plan hd Q ε h
  have hr : 1 ≤ p.R := hx.1
  have hg : 2 ≤ L₀.block.g := le_trans (by decide : 2 ≤ 6) (le_max_left _ _)
  obtain ⟨ePl, hePl⟩ := Occurrence.placements L₀ p x w hr hg
  have hcut := cut_restrict_dartHardCore hd Q ε h p x w η a u z_v v θ hx hw D k S
  rw [hcut]
  set R_cut := ((univ : Finset (CutPlacedReq hd Q ε h p x w)).filter
      (fun r => sigOf L₀ p x w r.1.1.2 = D ∧ Copies.key L₀ p x.P w r.1.1.2 = k)).filter
      (fun r => Fibre.footprint L₀ r.1.1.2 ⊆ S)
  set R_p16k := (P16K.reqIdx hd Q ε h p x w D k).filter (fun i => P16K.fp hd Q ε h p x w i ⊆ S)
  -- Reindex `R_cut` into `R_p16k` via `r ↦ ePl.symm r.1`; all extra elements in `R_p16k` have `Fibre.raw = 0`.
  have hinj : Set.InjOn (fun r : CutPlacedReq hd Q ε h p x w => ePl.symm r.1) (R_cut : Set _) :=
    fun r₁ _ r₂ _ heq => Subtype.ext (ePl.symm.injective heq)
  have himg_sub : R_cut.image (fun r => ePl.symm r.1) ⊆ R_p16k := by
    intro i hi
    obtain ⟨r, hr_mem, rfl⟩ := mem_image.mp hi
    obtain ⟨hr1, hfpS⟩ := mem_filter.mp hr_mem
    obtain ⟨_, hsig, hkey⟩ := mem_filter.mp hr1
    have hget : (D8.placements L₀ p x w).get (ePl.symm r.1) = r.1.1.2 := by
      rw [← hePl (ePl.symm r.1), ePl.apply_symm_apply]
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_, ?_, ?_⟩, ?_⟩
    · change Copies.key L₀ p x.P w ((D8.placements L₀ p x w).get (ePl.symm r.1)) = k
      rw [hget]; exact hkey
    · change sigOf L₀ p x w ((D8.placements L₀ p x w).get (ePl.symm r.1)) = D
      rw [hget]; exact hsig
    · rw [hget]; exact p16k_pureReq_of_cutPureReq hd Q ε h p x r.1.1.2 r.2
    · change Fibre.footprint L₀ ((D8.placements L₀ p x w).get (ePl.symm r.1)) ⊆ S
      rw [hget]; exact hfpS
  have hterm : ∀ r ∈ R_cut,
      rawExact hd Q ε h p x w η a u z_v v θ r.1.1.2 *
          (cutOptGas hd Q ε h p x w η a u z_v v θ).Zavoid (matDarts x r.1.1.2)
            (S \ Fibre.footprint L₀ r.1.1.2) =
        Fibre.raw hd Q ε h p x w η a u z_v v θ (ePl.symm r.1) *
          P16K.optAvoid hd Q ε h p x w η a u z_v v θ (P16K.dts hd Q ε h p x w (ePl.symm r.1))
            (S \ P16K.fp hd Q ε h p x w (ePl.symm r.1)) := by
    intro r _
    have hget : (D8.placements L₀ p x w).get (ePl.symm r.1) = r.1.1.2 := by
      rw [← hePl (ePl.symm r.1), ePl.apply_symm_apply]
    rw [raw_eq_rawExact hd Q ε h p x w η a u z_v v θ hx hw (ePl.symm r.1),
      cutOptGas_Zavoid_eq_optAvoid hd Q ε h p x w η a u z_v v θ hx hw]
    simp only [P16K.dts, P16K.fp]
    rw [show (D8.placements (plan hd Q ε h) p x w).get (ePl.symm r.1) = r.1.1.2 from hget]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_image (f := fun i =>
      Fibre.raw hd Q ε h p x w η a u z_v v θ i *
        P16K.optAvoid hd Q ε h p x w η a u z_v v θ (P16K.dts hd Q ε h p x w i)
          (S \ P16K.fp hd Q ε h p x w i)) hinj]
  refine Finset.sum_subset himg_sub fun i hi hni => ?_
  obtain ⟨hiReq, hfpS⟩ := mem_filter.mp hi
  obtain ⟨_, hkey, hsig, hpure⟩ := mem_filter.mp hiReq
  have hnc : ¬ CutPureReq L₀ p x ((D8.placements L₀ p x w).get i) := by
    intro hcut_i
    apply hni
    refine mem_image.mpr ⟨⟨ePl i, by rw [hePl i]; exact hcut_i⟩, ?_, ePl.symm_apply_apply i⟩
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩, ?_⟩
    · rw [hePl i]; exact hsig
    · rw [hePl i]; exact hkey
    · rw [hePl i]; exact hfpS
  rw [raw_eq_rawExact hd Q ε h p x w η a u z_v v θ hx hw i,
    rawExact_eq_zero_of_p16kPureReq_not_cutPureReq hd Q ε h p x w η a u z_v v θ _ hpure hnc,
    zero_mul]

end CritFPTAS.CA1V2J.P16.altAgy
end
