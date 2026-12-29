import CritFPTAS.SCOverlapDefs
import CritFPTAS.SCHeatFinal

/-!
# SC-OVERLAP node `N.coef_prov`: weak-return (H1) provider (`overlap.md:79–87`, `heat.md` (H1)/(H2)/(H9))

Proves `N.coef_prov_proof : CoefProvStmt d` directly from root `SCHeat.h2r`, `SCHeat.weak_pt`,
`SCHeat.N.h1_root_c` (`h1_root_identity`, `h1_root_bound`), `SCHeat.N.h1_nbr_coef` (`h1_nbr_ident`,
`h1_nbr_bound`), `SCHeat.h9`, `SCHeat.reroot`, `SCHeat.marg_nbr`, `SCHeat.tree_rec`, and
`SCHeat.cfg_split`.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset

namespace CritFPTAS.SCOverlap

open CritFPTAS CritFPTAS.SCHeat CritFPTAS.SCHeat.N

/-! ## Pointwise bound for `h1_root_c` -/

/-- Pointwise bound of `h1_root_c` by `rootWeakBound` (`overlap.md:79–87`, `SCHeatN_h1_root.lean:830`). -/
private lemma abs_h1_root_c_le_rootWeakBound {d : ℕ} (hd : 2 ≤ d) {lamLo : ℝ} (hlo : 0 < lamLo)
    (h₀ : ℕ) (C_h2 K_h2 K_wk ε_wk : ℝ) (L : ℕ) (C_wk : ℝ)
    (S : Finset (SCBatches.Wd d)) (lam : SCBatches.Wd d → ℝ) (hS : HeatTree d lamLo S lam)
    (A : ℕ → Finset (SCBatches.Wd d) → SCBatches.Wd d → Finset (SCBatches.Wd d) → ℝ)
    (W : ℕ → Finset (SCBatches.Wd d) → SCBatches.Wd d → SCBatches.Wd d → Finset (SCBatches.Wd d) → ℝ)
    (hA_sh : ∀ (l : ℕ) (β' β : Finset (SCBatches.Wd d)),
      β ⊆ level (trunc1 S l β') l → ∀ s ∈ level (trunc1 S l β') l,
        |A l β' s (β.erase s)| ≤ h2ShellBound d h₀ C_h2 K_h2 (trunc1 S l β') lam l β s)
    (hA_rg : ∀ (l : ℕ) (β' β : Finset (SCBatches.Wd d)),
      β ⊆ level (trunc1 S l β') l → ∀ s ∈ level (trunc1 S l β') l,
        |A l β' s (β.erase s)| ≤ h2RoughBound d C_h2 K_h2 (trunc1 S l β') lam l s)
    (hW_pt : ∀ (l : ℕ) (β : Finset (SCBatches.Wd d)) (v : SCBatches.Wd d)
      (I' : Cfg (shiftS (truncPin S l β) v)), ∀ z' ∈ shiftS (truncPin S l β) v,
        |W l β v z' (I'.1.erase z')| ≤
          weakPtBound d K_wk ε_wk L C_wk (shiftS (truncPin S l β) v) (shiftL lam v) z')
    (I : Cfg S) (z : SCBatches.Wd d) :
    |h1_root_c S lam A W (S.sup List.length + 1) z (I.1.erase z)| ≤
      rootWeakBound d h₀ C_h2 K_h2 K_wk ε_wk L C_wk S lam I.1 z := by
  have hlam : ∀ v ∈ S, 0 < lam v := fun v hv => lt_of_lt_of_le hlo (hS.lam_lo v hv)
  have hocc : ∀ X ⊆ S, ∀ u, 0 ≤ occMsg X lam u ∧ occMsg X lam u ≤ lamc d / (1 + lamc d) :=
    fun X hX u => h1_root_occ_mem (fun S lam h v => SCHeat.tree_rec S lam h v) hd X lam
      (fun v hv => ⟨hlam v (hX hv), hS.lam_hi v (hX hv)⟩) u
  set N := S.sup List.length + 1 with hNdef
  unfold h1_root_c rootWeakBound
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · -- Direct term at `l = z.length`
    unfold h1_root_dir
    rw [h1_root_lev_erase_ne (by omega : z.length ≠ z.length + 1), h1_root_lev_erase]
    split_ifs with hz1
    · set R := trunc1 S z.length (lev (z.length + 1) I.1)
      set β := (lev z.length I.1).erase z
      have hβ : β ⊆ level R z.length :=
        (erase_subset z _).trans (h1_root_lev_sub_trunc1 S I z.length)
      have hzR : z ∈ level R z.length := mem_filter.2 ⟨hz1, rfl⟩
      have heq : β.erase z = β := Finset.erase_idem
      have hsh := hA_sh z.length _ β hβ z hzR
      have hrg := hA_rg z.length _ β hβ z hzR
      rw [heq] at hsh hrg
      exact le_min hsh hrg
    · simp
  · -- Return sum over `l ∈ Ico (z.length + 1) N` and `a ≤ z.length`
    have hzero : ∀ l ∈ range N, l ∉ Ico (z.length + 1) N →
        ∑ a ∈ range (z.length + 1), h1_root_Y S lam A W l a z (I.1.erase z) = 0 := by
      intro l hl hnl
      refine sum_eq_zero fun a _ => ?_
      unfold h1_root_Y
      rw [if_neg]
      intro h
      have hzl := (h1_root_mem_truncPin.1 h).1.2
      simp only [mem_range, mem_Ico] at hl hnl
      omega
    rw [← sum_subset (fun l hl => mem_range.2 (mem_Ico.1 hl).2) hzero]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun l hl => ?_)
    have hzl : z.length < l := by have := (mem_Ico.1 hl).1; omega
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a ha => ?_)
    have haz : a ≤ z.length := Nat.lt_succ_iff.1 (mem_range.1 ha)
    have hal : a < l := by omega
    have e1 : lev l (I.1.erase z) = lev l I.1 := h1_root_lev_erase_ne (by omega) I.1
    have e2 : lev (l + 1) (I.1.erase z) = lev (l + 1) I.1 := h1_root_lev_erase_ne (by omega) I.1
    have e4 : (I.1.erase z).filter (fun γ => γ.length < l) =
        (I.1.filter (fun γ => γ.length < l)).erase z := filter_erase _ _ _
    unfold h1_root_Y
    rw [e1, e2, e4]
    split_ifs with hzT
    · set β := lev l I.1
      set β' := lev (l + 1) I.1
      set T := truncPin S l β
      set R := trunc1 S l β'
      set v := z.take a
      have hva : v.length = a := by rw [List.length_take]; exact min_eq_left haz
      have hvz : v <+: z := List.take_prefix a z
      set U : Cfg T := ⟨I.1.filter (fun γ => γ.length < l), h1_root_up_mem S I l⟩
      set I' : Cfg (shiftS T v) := ⟨h1_root_sh v U.1, h1_root_sh_mem T v U⟩
      have hz' : z.drop a ∈ shiftS T v := by
        unfold shiftS
        exact mem_image.2 ⟨z, mem_filter.2 ⟨hzT, hvz⟩, by rw [hva]⟩
      have hpar : |1 - parInd v (I.1.erase z)| ≤ 1 := by
        unfold parInd; split_ifs <;> norm_num
      have hWbd : |W l β v (z.drop a) (h1_root_sh v (U.1.erase z))| ≤
          weakPtBound d K_wk ε_wk L C_wk (shiftS T v) (shiftL lam v) (z.drop a) := by
        rw [h1_root_sh_erase v U.1 hvz, hva]
        exact hW_pt l β v I' (z.drop a) hz'
      have hTS : T ⊆ S := h1_root_truncPin_sub S l β
      have hRS : R ⊆ S := h1_root_trunc1_sub S l β'
      have hGbd : |h1_root_G S lam A l β β' v| ≤
          (lamc d / (1 + lamc d)) ^ (l - a) *
            ∑ s ∈ (level R l).filter (fun s => v <+: s),
              min (h2ShellBound d h₀ C_h2 K_h2 R lam l β s)
                  (h2RoughBound d C_h2 K_h2 R lam l s) := by
        unfold h1_root_G
        have hsub : (level R l).filter (fun s => v <+: s) ⊆
            (level S l).filter (fun s => s.take v.length = v) := by
          intro s hs
          obtain ⟨hsR, hvs⟩ := mem_filter.1 hs
          obtain ⟨hsR', hsl⟩ := mem_filter.1 hsR
          refine mem_filter.2 ⟨mem_filter.2 ⟨hRS hsR', hsl⟩, ?_⟩
          obtain ⟨t, rfl⟩ := hvs
          simp
        have hGzero : ∀ s ∈ (level S l).filter (fun s => s.take v.length = v),
            s ∉ (level R l).filter (fun s => v <+: s) →
            A l β' s (β.erase s) * occMsg R lam s * h1_root_pi T lam s.dropLast v.length = 0 := by
          intro s hs hns
          obtain ⟨hsS, hsv⟩ := mem_filter.1 hs
          have hvs : v <+: s := by rw [← hsv]; exact List.take_prefix _ _
          have hsR : s ∉ R := fun h => hns (mem_filter.2 ⟨mem_filter.2 ⟨h, (mem_filter.1 hsS).2⟩, hvs⟩)
          rw [h1_root_occMsg_not_mem R lam hsR, mul_zero, zero_mul]
        rw [← sum_subset hsub hGzero, mul_sum]
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun s hs => ?_)
        have hsR : s ∈ level R l := (mem_filter.1 hs).1
        have hsl : s.length = l := (mem_filter.1 hsR).2
        rw [mul_assoc, abs_mul, hva,
          h1_root_omega_eq T R lam (fun x => (hocc T hTS x).1) (fun x => (hocc R hRS x).1) hal hsl]
        have hω : ∏ t ∈ Ioc a l,
            (if (s.take t).length < l then occMsg T lam (s.take t) else occMsg R lam (s.take t)) ≤
            (lamc d / (1 + lamc d)) ^ (l - a) := by
          calc ∏ t ∈ Ioc a l,
                (if (s.take t).length < l then occMsg T lam (s.take t) else occMsg R lam (s.take t))
              ≤ ∏ _t ∈ Ioc a l, (lamc d / (1 + lamc d)) :=
                prod_le_prod₀ (fun t _ => by split_ifs; exact (hocc T hTS _).1; exact (hocc R hRS _).1)
                  (fun t _ => by split_ifs; exact (hocc T hTS _).2; exact (hocc R hRS _).2)
            _ = (lamc d / (1 + lamc d)) ^ (l - a) := by rw [prod_const, Nat.card_Ioc]
        have hω0 : 0 ≤ ∏ t ∈ Ioc a l,
            (if (s.take t).length < l then occMsg T lam (s.take t) else occMsg R lam (s.take t)) :=
          prod_nonneg fun t _ => by split_ifs; exact (hocc T hTS _).1; exact (hocc R hRS _).1
        have hA : |A l β' s (β.erase s)| ≤
            min (h2ShellBound d h₀ C_h2 K_h2 R lam l β s) (h2RoughBound d C_h2 K_h2 R lam l s) :=
          le_min (hA_sh l β' β (h1_root_lev_sub_trunc1 S I l) s hsR)
            (hA_rg l β' β (h1_root_lev_sub_trunc1 S I l) s hsR)
        rw [mul_comm ((lamc d / (1 + lamc d)) ^ (l - a))]
        exact mul_le_mul hA hω hω0 ((abs_nonneg _).trans hA)
      rw [abs_mul, abs_mul]
      calc |1 - parInd v (I.1.erase z)| *
            |W l β v (z.drop a) (h1_root_sh v (U.1.erase z))| *
            |h1_root_G S lam A l β β' v|
          ≤ 1 * |W l β v (z.drop a) (h1_root_sh v (U.1.erase z))| *
              |h1_root_G S lam A l β β' v| :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hpar (abs_nonneg _)) (abs_nonneg _)
        _ = |W l β v (z.drop a) (h1_root_sh v (U.1.erase z))| *
              |h1_root_G S lam A l β β' v| := by rw [one_mul]
        _ ≤ weakPtBound d K_wk ε_wk L C_wk (shiftS T v) (shiftL lam v) (z.drop a) *
              ((lamc d / (1 + lamc d)) ^ (l - a) *
                ∑ s ∈ (level R l).filter (fun s => v <+: s),
                  min (h2ShellBound d h₀ C_h2 K_h2 R lam l β s)
                      (h2RoughBound d C_h2 K_h2 R lam l s)) :=
            mul_le_mul hWbd hGbd (abs_nonneg _) ((abs_nonneg _).trans hWbd)
        _ = _ := by ring
    · simp

/-! ## Root weak-return family and provider assembly -/

/-- Root weak-return family satisfying the (H1) identity, loss-free `ℓ^b` bound, and `rootWeakBound`
(`overlap.md:79–87`, `SCHeatN_h1_root.lean:1849–1889`). -/
private lemma root_weak_exists {d : ℕ} (hd : 2 ≤ d) {lamLo : ℝ} (hlo : 0 < lamLo)
    {b : ℝ} (hb : 2 ≤ b) {h₀ : ℕ} {C_h2 K_h2 K_wk ε_wk : ℝ} {L : ℕ} {C_wk : ℝ}
    (hC2 : 0 ≤ C_h2) (hCwk : 0 ≤ C_wk)
    (hε0 : 0 < ε_wk) (hβd : (lamc d / (1 + lamc d)) * (d : ℝ) ^ ε_wk < 1)
    (HA : ∀ (S : Finset (SCBatches.Wd d)) (lam : SCBatches.Wd d → ℝ),
      HeatTree d lamLo S lam → ∀ l : ℕ, ∃ a : SCBatches.Wd d → Finset (SCBatches.Wd d) → ℝ,
        (∀ β ⊆ level S l, condLev S lam l (fun J => ind [] J - occMsg S lam []) β =
          ∑ s ∈ level S l, a s (β.erase s) * condLev S lam l (Ysh S lam s) β) ∧
        (∀ β ⊆ level S l, ∑ s ∈ level S l,
          ((d : ℝ)⁻¹) ^ l * |(d : ℝ) ^ l * a s (β.erase s)| ^ b ≤ C_h2) ∧
        (∀ β ⊆ level S l, ∀ s ∈ level S l,
          |a s (β.erase s)| ≤ h2ShellBound d h₀ C_h2 K_h2 S lam l β s) ∧
        (∀ β ⊆ level S l, ∀ s ∈ level S l,
          |a s (β.erase s)| ≤ h2RoughBound d C_h2 K_h2 S lam l s))
    (HW : ∀ (S : Finset (SCBatches.Wd d)) (lam : SCBatches.Wd d → ℝ),
      HeatTree d lamLo S lam → ∃ c : SCBatches.Wd d → Finset (SCBatches.Wd d) → ℝ,
        (∀ I : Cfg S, ind [] I.1 - marg S lam [] =
          ∑ z ∈ S, c z (I.1.erase z) * hD lam z I.1) ∧
        (∀ (I : Cfg S) (k : ℕ), ∑ z ∈ level S k,
          ((d : ℝ)⁻¹) ^ k * |(d : ℝ) ^ k * c z (I.1.erase z)| ^ b ≤
            C_wk * (d : ℝ) ^ (b * ε_wk * k)) ∧
        (∀ I : Cfg S, ∀ z ∈ S,
          |c z (I.1.erase z)| ≤ weakPtBound d K_wk ε_wk L C_wk S lam z)) :
    ∃ C₁ : ℝ, 0 ≤ C₁ ∧
      ∀ (S : Finset (SCBatches.Wd d)) (lam : SCBatches.Wd d → ℝ),
        HeatTree d lamLo S lam → ∃ c : SCBatches.Wd d → Finset (SCBatches.Wd d) → ℝ,
          (∀ I : Cfg S, ind [] I.1 - marg S lam [] =
            ∑ z ∈ S, c z (I.1.erase z) * hD lam z I.1) ∧
          (∀ (I : Cfg S) (k : ℕ), ∑ z ∈ level S k,
            ((d : ℝ)⁻¹) ^ k * |(d : ℝ) ^ k * c z (I.1.erase z)| ^ b ≤ C₁) ∧
          (∀ (I : Cfg S), ∀ z ∈ S,
            |c z (I.1.erase z)| ≤ rootWeakBound d h₀ C_h2 K_h2 K_wk ε_wk L C_wk S lam I.1 z) := by
  have hb1 : 1 ≤ b := by linarith
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hdpos : (0 : ℝ) < d := by linarith
  have hlc := lamc_pos hd
  set βc := lamc d / (1 + lamc d) with hβc
  have hβ0 : 0 < βc := div_pos hlc (by linarith)
  set θ := (d : ℝ) ^ ε_wk * βc with hθ
  have hθ0 : 0 < θ := mul_pos (Real.rpow_pos_of_pos hdpos _) hβ0
  have hθ1 : θ < 1 := by rw [hθ, mul_comm]; exact hβd
  set E := (d : ℝ) ^ (b * ε_wk) with hE
  have hE1 : 1 ≤ E := Real.one_le_rpow (by linarith) (by positivity)
  have hEθ : E * βc ^ b = θ ^ b := by
    rw [hE, hθ, Real.mul_rpow (Real.rpow_nonneg hdpos.le _) hβ0.le, ← Real.rpow_mul hdpos.le,
      mul_comm ε_wk b]
  have h1θ : 0 < 1 - θ := by linarith
  refine ⟨(1 + 1 / (1 - θ) ^ 2) ^ (b - 1) * (C_h2 + C_wk * C_h2 * 2 ^ (b - 1) * (1 / (1 - θ) ^ 2)),
    by positivity, fun S lam hS => ?_⟩
  have hlam : ∀ v ∈ S, 0 < lam v := fun v hv => lt_of_lt_of_le hlo (hS.lam_lo v hv)
  have hR : ∀ (l : ℕ) (β' : Finset (SCBatches.Wd d)), HeatTree d lamLo (trunc1 S l β') lam :=
    fun l β' => h1_root_heat_sub hS (h1_root_trunc1_sub S l β')
  choose A hA1 hA2 hA3 hA4 using fun (l : ℕ) (β' : Finset (SCBatches.Wd d)) =>
    HA (trunc1 S l β') lam (hR l β') l
  have hTv : ∀ (l : ℕ) (β : Finset (SCBatches.Wd d)) (v : SCBatches.Wd d),
      HeatTree d lamLo (shiftS (truncPin S l β) v) (shiftL lam v) := fun l β v =>
    (SCHeat.reroot (truncPin S l β) lam v).1 d lamLo
      (h1_root_heat_sub hS (h1_root_truncPin_sub S l β))
  choose W hW1 hW2 hW3 using fun (l : ℕ) (β : Finset (SCBatches.Wd d)) (v : SCBatches.Wd d) =>
    HW (shiftS (truncPin S l β) v) (shiftL lam v) (hTv l β v)
  set N := S.sup List.length + 1 with hNdef
  have hN : ∀ z ∈ S, z.length < N := fun z hz => Nat.lt_succ_of_le (le_sup (f := List.length) hz)
  refine ⟨h1_root_c S lam A W N, fun I => ?_, fun I k => ?_, fun I z _ => ?_⟩
  · refine h1_root_identity S lam A W hlam (fun l I => SCHeat.h9 S lam hlam l (A l)
      (fun β' _ β hβ => hA1 l β' β hβ) I) (fun l β u hu => h1_root_marg_step
        (fun S lam v F => SCHeat.cfg_split S lam v F) (truncPin S l β) lam
        (fun v hv => hlam v (h1_root_truncPin_sub S l β hv)) u hu)
      (fun l β v J => h1_root_inn_expand (truncPin S l β) lam v ?_
        (SCHeat.reroot (truncPin S l β) lam v).2.2.2 (W l β v) (hW1 l β v) J) N hN I
    have h := (SCHeat.reroot (truncPin S l β) lam v).2.2.1 []
    rw [List.append_nil, occMsg_nil] at h
    exact h
  · have hconv : ∀ (m : ℕ) (x : ℝ), ((d : ℝ)⁻¹) ^ m * |(d : ℝ) ^ m * x| ^ b =
        ((d : ℝ) ^ (b - 1)) ^ m * |x| ^ b := fun m x => h1_root_conv hdpos b m x
    simp_rw [hconv]
    refine h1_root_bound hd S lam A W hS.card_le hS.branch hβ0 (fun X hX u =>
      h1_root_occ_mem (fun S lam h v => SCHeat.tree_rec S lam h v) hd X lam
        (fun v hv => ⟨hlam v (hX hv), hS.lam_hi v (hX hv)⟩) u) hb1 hC2 hCwk hE1 hθ0 hθ1 hEθ
      (fun l β' β hβ => ?_) (fun l β v I' m => ?_) N I k
    · have h := hA2 l β' β hβ
      simp_rw [hconv] at h
      exact h
    · have h := hW2 l β v I' m
      simp_rw [hconv] at h
      rw [Real.rpow_mul_natCast hdpos.le] at h
      exact h
  · exact abs_h1_root_c_le_rootWeakBound hd hlo h₀ C_h2 K_h2 K_wk ε_wk L C_wk S lam hS A W
      hA3 hA4 hW3 I z

/-- **[COEF-PROV]** (`N.coef_prov`, `overlap.md:79–87`). -/
theorem N.coef_prov_proof {d : ℕ} (hd : 2 ≤ d) : CoefProvStmt d := by
  classical
  intro lamLo hlo
  obtain ⟨ρ₁, hρ₁, H2⟩ := SCHeat.h2r hd hlo
  obtain ⟨ρ₂, hρ₂, Hw⟩ := SCHeat.weak_pt hd hlo
  refine ⟨min ρ₁ ρ₂, lt_min hρ₁ hρ₂, fun b hb hbρ => ?_⟩
  have hb2 : 2 ≤ b := hb.le
  have hb1 : 1 ≤ b := by linarith
  obtain ⟨h₀, C_h2, K_h2, hC2, hK2, HA⟩ := H2 b hb2 (hbρ.trans (min_le_left _ _))
  obtain ⟨K_wk, hKwk, Hwb⟩ := Hw b hb2 (hbρ.trans (min_le_right _ _))
  refine ⟨h₀, C_h2, K_h2, K_wk, hC2, hK2, hKwk, fun ε_wk hε0 hβd => ?_⟩
  obtain ⟨L₀, HwL⟩ := Hwb ε_wk hε0
  refine ⟨L₀, fun L hL => ?_⟩
  obtain ⟨C_wk, hCwk, HW⟩ := HwL L hL
  obtain ⟨C₁, hC₁, hRoot⟩ := root_weak_exists hd hlo hb2 hC2 hCwk hε0 hβd
    (fun S lam hS l => HA (Fin (d + 1)) S lam hS l)
    (fun S lam hS => HW (Fin (d + 1)) S lam hS)
  have hdb : (0 : ℝ) ≤ (d : ℝ) ^ b := Real.rpow_nonneg (Nat.cast_nonneg d) b
  set C₂ : ℝ := (2 : ℝ) ^ b * ((d : ℝ) ^ b * C₁ + C₁) with hC₂def
  have hC₂ : 0 ≤ C₂ :=
    mul_nonneg (Real.rpow_nonneg (by norm_num) b) (add_nonneg (mul_nonneg hdb hC₁) hC₁)
  set CH : ℝ := max C₁ C₂ with hCHdef
  have hCH : 0 ≤ CH := le_max_of_le_left hC₁
  -- Canonical root family on every heat tree and neighbor combination (`SCHeatFinal.lean:774`)
  let cRoot : Finset (SCBatches.Wd d) → (SCBatches.Wd d → ℝ) →
      SCBatches.Wd d → Finset (SCBatches.Wd d) → ℝ := fun S lam =>
    if h : HeatTree d lamLo S lam then Classical.choose (hRoot S lam h) else fun _ _ => 0
  have hcRoot_spec : ∀ (S : Finset (SCBatches.Wd d)) (lam : SCBatches.Wd d → ℝ)
      (hS : HeatTree d lamLo S lam),
      (∀ I : Cfg S, ind [] I.1 - marg S lam [] =
        ∑ z ∈ S, cRoot S lam z (I.1.erase z) * hD lam z I.1) ∧
      (∀ (I : Cfg S) (k : ℕ), ∑ z ∈ level S k,
        ((d : ℝ)⁻¹) ^ k * |(d : ℝ) ^ k * cRoot S lam z (I.1.erase z)| ^ b ≤ C₁) ∧
      (∀ (I : Cfg S), ∀ z ∈ S, |cRoot S lam z (I.1.erase z)| ≤
        rootWeakBound d h₀ C_h2 K_h2 K_wk ε_wk L C_wk S lam I.1 z) := by
    intro S lam hS
    simp only [cRoot, dif_pos hS]
    exact Classical.choose_spec (hRoot S lam hS)
  let cNbr : Finset (SCBatches.Wd d) → (SCBatches.Wd d → ℝ) → Fin (d + 1) →
      SCBatches.Wd d → Finset (SCBatches.Wd d) → ℝ := fun S lam i =>
    h1_nbr_coef i (occMsg S lam [i]) (cRoot S lam) (cRoot (shiftS S [i]) (shiftL lam [i]))
  let P : SCBatches.HBProv d := fun S lam a0 w z J =>
    a0 * cRoot S lam z J + ∑ i, w i * cNbr S lam i z J
  refine ⟨CH, C_wk, hCH, hCwk, P, ?_, ?_⟩
  · -- `HBValid d lamLo b CH P`
    intro S lam hS a0 w hw
    have hlam0 : ∀ v ∈ S, 0 ≤ lam v := fun v hv => hlo.le.trans (hS.lam_lo v hv)
    obtain ⟨hc0id, hc0b, _⟩ := hcRoot_spec S lam hS
    have hcid : ∀ i : Fin (d + 1), ∀ I : Cfg S,
        ind [i] I.1 - marg S lam [i] =
          ∑ z ∈ S, cNbr S lam i z (I.1.erase z) * hD lam z I.1 := by
      intro i I
      have hR := SCHeat.reroot S lam [i]
      obtain ⟨hc1id, _, _⟩ := hcRoot_spec (shiftS S [i]) (shiftL lam [i]) (hR.1 d lamLo hS)
      have hmsg : marg (shiftS S [i]) (shiftL lam [i]) [] = occMsg S lam [i] := by
        rw [← occMsg_nil, ← hR.2.2.1 [], List.append_nil]
      exact h1_nbr_ident S lam i (cRoot S lam) (cRoot (shiftS S [i]) (shiftL lam [i]))
        (SCHeat.marg_nbr S lam hlam0 i) hmsg hR.2.2.2 hc0id hc1id I
    have hcb : ∀ i : Fin (d + 1), ∀ (I : Cfg S) (k : ℕ), ∑ z ∈ level S k,
        ((d : ℝ)⁻¹) ^ k * |(d : ℝ) ^ k * cNbr S lam i z (I.1.erase z)| ^ b ≤ C₂ := by
      intro i I k
      have hR := SCHeat.reroot S lam [i]
      obtain ⟨_, hc1b, _⟩ := hcRoot_spec (shiftS S [i]) (shiftL lam [i]) (hR.1 d lamLo hS)
      obtain ⟨hp0, hp1⟩ := h1_nbr_occMsg_mem S lam hlam0 [i]
      exact h1_nbr_bound hd hb2 hC₁ S i hp0 hp1 (cRoot S lam)
        (cRoot (shiftS S [i]) (shiftL lam [i])) I k (hc0b I k)
        (fun m => hc1b ⟨h1_nbr_img i I.1, h1_nbr_img_mem S i I⟩ m)
    refine ⟨fun I => ?_, fun I k => ?_⟩
    · rw [hcE_linObs]
      unfold linObs
      have e : a0 * ind [] I.1 + ∑ i, w i * ind [i] I.1 -
          (a0 * marg S lam [] + ∑ i, w i * marg S lam [i]) =
          a0 * (ind [] I.1 - marg S lam []) + ∑ i, w i * (ind [i] I.1 - marg S lam [i]) := by
        simp only [mul_sub, sum_sub_distrib]; ring
      rw [e, hc0id I]
      simp only [fun i => hcid i I]
      rw [mul_sum]
      simp only [mul_sum]
      rw [sum_comm (s := univ) (t := S), ← sum_add_distrib]
      refine sum_congr rfl fun z _ => ?_
      change _ = (a0 * cRoot S lam z (I.1.erase z) +
          ∑ i, w i * cNbr S lam i z (I.1.erase z)) * hD lam z I.1
      rw [add_mul, sum_mul]
      congr 1
      · ring
      · exact sum_congr rfl fun i _ => by ring
    · set u : Option (Fin (d + 1)) → ℝ := fun x => Option.elim x |a0| (fun i => |w i|) with hu
      have hu0 : ∀ x, 0 ≤ u x := fun x => by cases x <;> exact abs_nonneg _
      have hu1 : ∑ x, u x ≤ 1 := by rw [Fintype.sum_option]; simpa [hu] using hw
      set tt : SCBatches.Wd d → Option (Fin (d + 1)) → ℝ := fun z x =>
        Option.elim x (|(d : ℝ) ^ k * cRoot S lam z (I.1.erase z)|)
          (fun i => |(d : ℝ) ^ k * cNbr S lam i z (I.1.erase z)|) with htt
      have htt0 : ∀ z x, 0 ≤ tt z x := fun z x => by cases x <;> exact abs_nonneg _
      have hpt : ∀ z, |(d : ℝ) ^ k * P S lam a0 w z (I.1.erase z)| ≤ ∑ x, u x * tt z x :=
        fun z => by
          rw [Fintype.sum_option]
          simp only [hu, htt, Option.elim, P]
          rw [mul_add, mul_sum]
          refine (abs_add_le _ _).trans (add_le_add ?_ ((abs_sum_le_sum_abs _ _).trans
            (le_of_eq (sum_congr rfl fun i _ => ?_))))
          · rw [show (d : ℝ) ^ k * (a0 * cRoot S lam z (I.1.erase z)) =
              a0 * ((d : ℝ) ^ k * cRoot S lam z (I.1.erase z)) by ring, abs_mul]
          · rw [show (d : ℝ) ^ k * (w i * cNbr S lam i z (I.1.erase z)) =
              w i * ((d : ℝ) ^ k * cNbr S lam i z (I.1.erase z)) by ring, abs_mul]
      have hdk : (0 : ℝ) ≤ ((d : ℝ)⁻¹) ^ k := by positivity
      calc ∑ z ∈ level S k, ((d : ℝ)⁻¹) ^ k * |(d : ℝ) ^ k * P S lam a0 w z (I.1.erase z)| ^ b
          ≤ ∑ z ∈ level S k, ((d : ℝ)⁻¹) ^ k * ∑ x, u x * tt z x ^ b :=
            sum_le_sum fun z _ => mul_le_mul_of_nonneg_left
              ((Real.rpow_le_rpow (abs_nonneg _) (hpt z) (by linarith)).trans
                (rpow_wsum_le univ hb1 u (tt z) hu0 (htt0 z) hu1)) hdk
        _ = ∑ x, u x * ∑ z ∈ level S k, ((d : ℝ)⁻¹) ^ k * tt z x ^ b := by
            simp only [mul_sum]
            rw [sum_comm]
            exact sum_congr rfl fun x _ => sum_congr rfl fun z _ => by ring
        _ ≤ ∑ x, u x * CH := by
            refine sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (hu0 x)
            cases x with
            | none => exact (hc0b I k).trans (le_max_left _ _)
            | some i => exact (hcb i I k).trans (le_max_right _ _)
        _ = (∑ x, u x) * CH := by rw [sum_mul]
        _ ≤ 1 * CH := mul_le_mul_of_nonneg_right hu1 hCH
        _ = CH := one_mul _
  · -- `WeakRetTreeFor d lamLo h₀ C_h2 K_h2 K_wk ε_wk L C_wk P`
    intro S lam hS a0 w hw I z hz
    have hlam0 : ∀ v ∈ S, 0 ≤ lam v := fun v hv => hlo.le.trans (hS.lam_lo v hv)
    obtain ⟨_, _, hc0pt⟩ := hcRoot_spec S lam hS
    set J := I.1.erase z
    have hPeq : P S lam a0 w z J =
        (a0 - ∑ i, w i * occMsg S lam [i]) * cRoot S lam z J +
          ∑ i, w i * h1_nbr_A i (cRoot (shiftS S [i]) (shiftL lam [i])) z J := by
      simp only [P, cNbr, h1_nbr_coef, mul_sub, sum_sub_distrib, sub_mul, sum_mul]
      have : ∑ i, w i * (occMsg S lam [i] * cRoot S lam z J) =
          ∑ i, w i * occMsg S lam [i] * cRoot S lam z J :=
        sum_congr rfl fun i _ => by ring
      rw [this]; ring
    rw [hPeq]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · -- Root part: `|a0 - ∑ w_i p_i| ≤ |a0| + ∑ |w_i| ≤ 1`
      have hcoef : |a0 - ∑ i, w i * occMsg S lam [i]| ≤ 1 := by
        calc |a0 - ∑ i, w i * occMsg S lam [i]|
            ≤ |a0| + |∑ i, w i * occMsg S lam [i]| := abs_sub _ _
          _ ≤ |a0| + ∑ i, |w i * occMsg S lam [i]| :=
              add_le_add le_rfl (abs_sum_le_sum_abs _ _)
          _ ≤ |a0| + ∑ i, |w i| := by
              refine add_le_add le_rfl (sum_le_sum fun i _ => ?_)
              obtain ⟨hp0, hp1⟩ := h1_nbr_occMsg_mem S lam hlam0 [i]
              rw [abs_mul, abs_of_nonneg hp0]
              exact mul_le_of_le_one_right (abs_nonneg _) hp1
          _ ≤ 1 := hw
      rw [abs_mul]
      calc |a0 - ∑ i, w i * occMsg S lam [i]| * |cRoot S lam z J|
          ≤ 1 * |cRoot S lam z J| := mul_le_mul_of_nonneg_right hcoef (abs_nonneg _)
        _ = |cRoot S lam z J| := one_mul _
        _ ≤ rootWeakBound d h₀ C_h2 K_h2 K_wk ε_wk L C_wk S lam I.1 z := hc0pt I z hz
    · -- Neighbor shift part: vanishes for `z = []`, single term `i = j` for `z = j :: z'`
      cases z with
      | nil =>
        have hzero : ∀ i : Fin (d + 1),
            w i * h1_nbr_A i (cRoot (shiftS S [i]) (shiftL lam [i])) [] J = 0 := by
          intro i
          unfold h1_nbr_A
          have hnp : ¬ ([i] <+: ([] : SCBatches.Wd d)) := fun h =>
            List.cons_ne_nil _ _ (List.prefix_nil.1 h)
          rw [if_neg hnp, mul_zero]
        rw [sum_eq_zero fun i _ => hzero i, abs_zero]
      | cons j z' =>
        have hsingle : ∑ i : Fin (d + 1),
            w i * h1_nbr_A i (cRoot (shiftS S [i]) (shiftL lam [i])) (j :: z') J =
            w j * ((1 - ind [] J) *
              cRoot (shiftS S [j]) (shiftL lam [j]) z' ((h1_nbr_img j I.1).erase z')) := by
          rw [sum_eq_single j]
          · unfold h1_nbr_A
            have hpfx : ([j] : SCBatches.Wd d) <+: j :: z' := ⟨z', rfl⟩
            rw [if_pos hpfx]
            have hdrop : (j :: z').drop 1 = z' := rfl
            have himg : h1_nbr_img j J = (h1_nbr_img j I.1).erase z' := by
              simpa [J, hdrop] using h1_nbr_img_erase j I.1 hpfx
            rw [hdrop, himg]
          · intro i _ hij
            unfold h1_nbr_A
            have hnp : ¬ ([i] <+: j :: z') := by
              rintro ⟨t, ht⟩
              exact hij (List.cons.inj ht).1
            rw [if_neg hnp, mul_zero]
          · intro hj; exact absurd (mem_univ j) hj
        rw [hsingle, abs_mul, abs_mul]
        have hwj : |w j| ≤ 1 := by
          have h1 : |w j| ≤ ∑ i, |w i| := single_le_sum (fun i _ => abs_nonneg (w i)) (mem_univ j)
          linarith [abs_nonneg a0]
        have hind1 : |1 - ind ([] : SCBatches.Wd d) J| ≤ 1 := by
          rw [abs_le]
          constructor
          · linarith [h1_nbr_ind_le_one ([] : SCBatches.Wd d) J]
          · linarith [h1_nbr_ind_nonneg ([] : SCBatches.Wd d) J]
        have hR := SCHeat.reroot S lam [j]
        obtain ⟨_, _, hc1pt⟩ := hcRoot_spec (shiftS S [j]) (shiftL lam [j]) (hR.1 d lamLo hS)
        have hz' : z' ∈ shiftS S [j] := by
          unfold shiftS
          exact mem_image.2 ⟨j :: z', mem_filter.2 ⟨hz, ⟨z', rfl⟩⟩, rfl⟩
        have hpt1 := hc1pt ⟨h1_nbr_img j I.1, h1_nbr_img_mem S j I⟩ z' hz'
        calc |w j| * (|1 - ind ([] : SCBatches.Wd d) J| *
              |cRoot (shiftS S [j]) (shiftL lam [j]) z' ((h1_nbr_img j I.1).erase z')|)
            ≤ 1 * (1 * |cRoot (shiftS S [j]) (shiftL lam [j]) z' ((h1_nbr_img j I.1).erase z')|) :=
              mul_le_mul hwj (mul_le_mul hind1 le_rfl (abs_nonneg _) zero_le_one)
                (mul_nonneg (abs_nonneg _) (abs_nonneg _)) zero_le_one
          _ = |cRoot (shiftS S [j]) (shiftL lam [j]) z' ((h1_nbr_img j I.1).erase z')| := by ring
          _ ≤ rootWeakBound d h₀ C_h2 K_h2 K_wk ε_wk L C_wk
                (shiftS S [j]) (shiftL lam [j])
                ((I.1.filter (fun γ => [j] <+: γ)).image (fun γ => γ.drop 1)) z' := hpt1

end CritFPTAS.SCOverlap
