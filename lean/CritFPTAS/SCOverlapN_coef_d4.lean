import CritFPTAS.SCOverlapAsm
import CritFPTAS.SCHeatN_reroot

/-!
# SC-OVERLAP node `N.coef_d4`: (D4) tree certificate for the weak-return provider (`overlap.md` §3.2, `C3-overlap.md` §4 (D4))

Frozen sub-node of `[COEF]` (agy repair 2026-12-25). Inputs: `CoefProvStmt`, `CoefD5Stmt`.
Reuses: `SCOverlap.bfac_mono` (`SCOverlapAsm`), `SCHeat.reroot_proof` / `SCHeat.N.reroot_mem_shiftS`
(`SCHeatN_reroot`), `SCHeat.thetaB_nonneg`, `SCHeat.thetaInf_nonneg`, `SCHeat.shiftS_nil`,
`SCHeat.shiftL_nil`, `CritFPTAS.lamc_pos`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Finset

namespace CritFPTAS.SCOverlap

namespace CoefD4Aux

open CritFPTAS CritFPTAS.SCBatches CritFPTAS.SCHeat CritFPTAS.SCAn.Poisson

/-! ## Section 1: Shift-monotonicity of `rootWeakBound` -/

section ShiftBound

variable {d : ℕ}

/-- Restrict a word set to words starting with `c`, dropping the leading `c`. -/
private def shI (c : Fin (d + 1)) (I : Finset (Wd d)) : Finset (Wd d) :=
  (I.filter (fun γ => [c] <+: γ)).image (fun γ => γ.drop 1)

private lemma mem_shI {c : Fin (d + 1)} {I : Finset (Wd d)} {w : Wd d} :
    w ∈ shI c I ↔ c :: w ∈ I := by
  unfold shI
  simp only [mem_image, mem_filter]
  constructor
  · rintro ⟨γ, ⟨hγI, hpre⟩, rfl⟩
    cases γ with
    | nil => simp at hpre
    | cons a rest =>
      simp only [List.cons_prefix_cons, List.nil_prefix, and_true] at hpre
      subst hpre; simpa using hγI
  · intro h
    exact ⟨c :: w, ⟨h, by simp⟩, rfl⟩

private lemma mem_shiftS_cons {S : Finset (Wd d)} {c : Fin (d + 1)} {w : Wd d} :
    w ∈ shiftS S [c] ↔ c :: w ∈ S := by
  simpa using (SCHeat.N.reroot_mem_shiftS (S := S) (v := [c]) (x := w))

private lemma shiftS_shiftS (S : Finset (Wd d)) (u v : Wd d) :
    shiftS (shiftS S u) v = shiftS S (u ++ v) := by
  ext w
  simp only [SCHeat.N.reroot_mem_shiftS, List.append_assoc]

private lemma shiftL_shiftL (lam : Wd d → ℝ) (u v : Wd d) :
    shiftL (shiftL lam u) v = shiftL lam (u ++ v) := by
  funext w; simp [shiftL, List.append_assoc]

private lemma lev_shI (c : Fin (d + 1)) (I : Finset (Wd d)) (l : ℕ) :
    lev l (shI c I) = shI c (lev (l + 1) I) := by
  ext w
  simp only [lev, mem_filter, mem_shI, List.length_cons, Nat.add_right_cancel_iff]

private lemma erase_lev_shI (c : Fin (d + 1)) (I : Finset (Wd d)) (z' : Wd d) :
    (lev z'.length (shI c I)).erase z' = shI c ((lev (c :: z').length I).erase (c :: z')) := by
  ext w
  simp only [mem_erase, lev, mem_filter, mem_shI, List.length_cons, Nat.add_right_cancel_iff,
    ne_eq, List.cons.injEq, true_and]

private lemma dropLast_eq_cons_iff {α : Type*} {t : List α} (ht : 2 ≤ t.length) {c : α}
    {w : List α} :
    t.dropLast = c :: w ↔ ∃ t', t = c :: t' ∧ t' ≠ [] ∧ t'.dropLast = w := by
  rcases t with _ | ⟨a, _ | ⟨b, rest⟩⟩
  · simp at ht
  · simp at ht
  · constructor
    · intro h
      have hdl : (a :: b :: rest).dropLast = a :: (b :: rest).dropLast := rfl
      rw [hdl, List.cons.injEq] at h
      exact ⟨b :: rest, by rw [h.1], List.cons_ne_nil _ _, h.2⟩
    · rintro ⟨t', ht', ht'ne, hdl⟩
      injection ht' with ha hrest
      subst ha; rw [hrest]
      cases t' with
      | nil => exact absurd rfl ht'ne
      | cons x xs =>
        change a :: (x :: xs).dropLast = a :: w
        rw [hdl]

private lemma trunc1_shiftS_cons (S : Finset (Wd d)) (c : Fin (d + 1)) (l : ℕ)
    (I : Finset (Wd d)) :
    trunc1 (shiftS S [c]) l (lev (l + 1) (shI c I)) =
      shiftS (trunc1 S (l + 1) (lev (l + 2) I)) [c] := by
  ext w
  simp only [trunc1, mem_filter, mem_shiftS_cons, List.length_cons, Nat.add_le_add_iff_right,
    lev_shI]
  constructor
  · rintro ⟨⟨hwS, hwl⟩, hno⟩
    refine ⟨⟨hwS, hwl⟩, fun t ht hdl => ?_⟩
    have htlen : t.length = l + 2 := (mem_filter.1 ht).2
    obtain ⟨t', rfl, _, hdl'⟩ := (dropLast_eq_cons_iff (by omega)).1 hdl
    exact hno t' (mem_shI.2 ht) hdl'
  · rintro ⟨⟨hwS, hwl⟩, hno⟩
    refine ⟨⟨hwS, hwl⟩, fun t' ht' hdl' => ?_⟩
    have ht : c :: t' ∈ lev (l + 2) I := mem_shI.1 ht'
    have htlen : (c :: t').length = l + 2 := (mem_filter.1 ht).2
    have ht'ne : t' ≠ [] := by intro h; simp [h] at htlen
    have hdl : (c :: t').dropLast = c :: w :=
      (dropLast_eq_cons_iff (by omega)).2 ⟨t', rfl, ht'ne, hdl'⟩
    exact hno (c :: t') ht hdl

private lemma truncPin_shiftS_cons (S : Finset (Wd d)) (c : Fin (d + 1)) {l : ℕ} (hl : 1 ≤ l)
    {β : Finset (Wd d)} (hβ : ∀ t ∈ β, t.length = l + 1) :
    truncPin (shiftS S [c]) l (shI c β) = shiftS (truncPin S (l + 1) β) [c] := by
  ext w
  simp only [truncPin, mem_filter, mem_shiftS_cons, List.length_cons, Nat.add_lt_add_iff_right]
  constructor
  · rintro ⟨⟨hwS, hwl⟩, hno⟩
    refine ⟨⟨hwS, hwl⟩, fun t ht hdl => ?_⟩
    have htlen : t.length = l + 1 := hβ t ht
    obtain ⟨t', rfl, _, hdl'⟩ := (dropLast_eq_cons_iff (by omega)).1 hdl
    exact hno t' (mem_shI.2 ht) hdl'
  · rintro ⟨⟨hwS, hwl⟩, hno⟩
    refine ⟨⟨hwS, hwl⟩, fun t' ht' hdl' => ?_⟩
    have ht : c :: t' ∈ β := mem_shI.1 ht'
    have htlen : (c :: t').length = l + 1 := hβ _ ht
    have ht'ne : t' ≠ [] := by intro h; simp [h] at htlen; omega
    have hdl : (c :: t').dropLast = c :: w :=
      (dropLast_eq_cons_iff (by omega)).2 ⟨t', rfl, ht'ne, hdl'⟩
    exact hno (c :: t') ht hdl

private lemma occMsg_empty (lam : Wd d → ℝ) (v : Wd d) :
    occMsg (∅ : Finset (Wd d)) lam v = 0 := by
  unfold occMsg marg hcE
  have hsub : subtree (∅ : Finset (Wd d)) v = ∅ := by simp [subtree]
  rw [hsub]
  have hnum : ∑ I : Cfg (∅ : Finset (Wd d)), wt ∅ lam I * ind v I.1 = 0 := by
    refine Finset.sum_eq_zero fun I _ => ?_
    have hI : I.1 = ∅ := Finset.subset_empty.1 ((mem_indepSets_iff _).1 I.2).1
    simp [hI, ind]
  rw [hnum, zero_div]

private lemma occMsg_shiftS_cons (T : Finset (Wd d)) (lam : Wd d → ℝ) (c : Fin (d + 1))
    (u : Wd d) :
    occMsg (shiftS T [c]) (shiftL lam [c]) u = occMsg T lam (c :: u) := by
  simpa using ((SCHeat.reroot_proof T lam [c]).2.2.1 u).symm

private lemma postMsg_shiftS_cons (T : Finset (Wd d)) (lam : Wd d → ℝ) (c : Fin (d + 1))
    {l' : ℕ} {β : Finset (Wd d)} (hβ : ∀ t ∈ β, t.length = l' + 1) (u : Wd d) :
    postMsg (shiftS T [c]) (shiftL lam [c]) l' (shI c β) u =
      postMsg T lam (l' + 1) β (c :: u) := by
  unfold postMsg
  have hlen : (c :: u).length = l' + 1 ↔ u.length = l' := by simp
  by_cases hu : u.length = l'
  · rw [if_pos hu, if_pos (hlen.2 hu)]
    unfold ind; simp [mem_shI]
  · rw [if_neg hu, if_neg (mt hlen.1 hu)]
    rcases Nat.eq_zero_or_pos l' with rfl | hl'
    · have hu_pos : 1 ≤ u.length := Nat.pos_of_ne_zero hu
      have h1 : truncPin (shiftS T [c]) 0 (shI c β) = ∅ := by
        ext w; simp [truncPin]
      rw [h1, occMsg_empty]
      have h2 : subtree (truncPin T 1 β) (c :: u) = ∅ := by
        ext w
        simp only [subtree, truncPin, mem_filter, notMem_empty, iff_false, not_and]
        intro hw hpre
        have hle := hpre.length_le
        simp at hle; omega
      unfold occMsg marg hcE
      rw [h2]
      have hnum : ∑ I : Cfg (∅ : Finset (Wd d)), wt ∅ lam I * ind (c :: u) I.1 = 0 := by
        refine Finset.sum_eq_zero fun I _ => ?_
        have hI : I.1 = ∅ := Finset.subset_empty.1 ((mem_indepSets_iff _).1 I.2).1
        simp [hI, ind]
      rw [hnum, zero_div]
    · rw [truncPin_shiftS_cons T c hl' hβ, occMsg_shiftS_cons]

private lemma cons_mem_insert_kids {T : Finset (Wd d)} {c : Fin (d + 1)} {u' u : Wd d}
    (hu : u ∈ insert u' (kids (shiftS T [c]) u')) :
    c :: u ∈ insert (c :: u') (kids T (c :: u')) := by
  rcases mem_insert.1 hu with rfl | hk
  · exact mem_insert_self _ _
  · refine mem_insert_of_mem ?_
    simp only [kids, mem_image, mem_filter, mem_univ, true_and, mem_shiftS_cons] at hk ⊢
    obtain ⟨j, hj, rfl⟩ := hk
    exact ⟨j, hj, rfl⟩

private lemma thetaB_shiftS_cons_le (T : Finset (Wd d)) (lam : Wd d → ℝ) (c : Fin (d + 1))
    {l' : ℕ} {β : Finset (Wd d)} (hβ : ∀ t ∈ β, t.length = l' + 1) (u' : Wd d) :
    thetaB d (shiftS T [c]) (shiftL lam [c]) l' (shI c β) u' ≤
      thetaB d T lam (l' + 1) β (c :: u') := by
  unfold thetaB
  refine sup'_le _ _ fun u hu => le_trans ?_ (le_sup' _ (cons_mem_insert_kids hu))
  rw [occMsg_shiftS_cons, postMsg_shiftS_cons T lam c hβ u]

private lemma thetaInf_shiftS_cons_le (T : Finset (Wd d)) (lam : Wd d → ℝ) (c : Fin (d + 1))
    (l' : ℕ) (u' : Wd d) :
    thetaInf d (shiftS T [c]) (shiftL lam [c]) l' u' ≤
      thetaInf d T lam (l' + 1) (c :: u') := by
  unfold thetaInf
  refine sup'_le _ _ fun u hu => le_trans ?_ (le_sup' _ (cons_mem_insert_kids hu))
  refine max_le_max (by rw [occMsg_shiftS_cons]) (sup'_le _ _ fun β' hβ' => ?_)
  have hβ'sub : β' ⊆ level (shiftS T [c]) l' := mem_powerset.1 hβ'
  let β : Finset (Wd d) := β'.image (fun w => c :: w)
  have hβ_mem : β ∈ (level T (l' + 1)).powerset := by
    rw [mem_powerset]
    intro t ht
    obtain ⟨w, hw, rfl⟩ := mem_image.1 ht
    have hwl := mem_filter.1 (hβ'sub hw)
    exact mem_filter.2 ⟨mem_shiftS_cons.1 hwl.1, by simp [hwl.2]⟩
  have hβ_len : ∀ t ∈ β, t.length = l' + 1 := fun t ht => (mem_filter.1 (mem_powerset.1 hβ_mem ht)).2
  have hsh : shI c β = β' := by
    ext w; simp [β, mem_shI]
  rw [← hsh, postMsg_shiftS_cons T lam c hβ_len u]
  exact le_sup' (fun β0 => |postMsg T lam (l' + 1) β0 (c :: u) - (d : ℝ)⁻¹|) hβ_mem

private lemma epsH_nonneg (C : ℝ) (h₀ h : ℕ) : 0 ≤ epsH d C h₀ h := by
  unfold epsH; split_ifs <;> positivity

private lemma h2RoughBound_nonneg {C K : ℝ} (hC : 0 ≤ C) (S : Finset (Wd d)) (lam : Wd d → ℝ)
    (l : ℕ) (s : Wd d) : 0 ≤ h2RoughBound d C K S lam l s := by
  unfold h2RoughBound; positivity

private lemma h2ShellBound_nonneg (h₀ : ℕ) {C K : ℝ} (hC : 0 ≤ C) (S : Finset (Wd d))
    (lam : Wd d → ℝ) (l : ℕ) (β : Finset (Wd d)) (s : Wd d) :
    0 ≤ h2ShellBound d h₀ C K S lam l β s := by
  unfold h2ShellBound
  refine mul_nonneg (mul_nonneg hC (by positivity)) (Finset.sum_nonneg fun t _ => ?_)
  exact mul_nonneg (epsH_nonneg C h₀ _) (Real.exp_pos _).le

private lemma weakPtBound_nonneg (K ε : ℝ) (L : ℕ) {C : ℝ} (hC : 0 ≤ C) (S : Finset (Wd d))
    (lam : Wd d → ℝ) (z : Wd d) : 0 ≤ weakPtBound d K ε L C S lam z := by
  unfold weakPtBound
  exact mul_nonneg (mul_nonneg hC (Real.rpow_nonneg (Nat.cast_nonneg d) _)) (Real.exp_pos _).le

private lemma rootWeakBound_nonneg (hd : 2 ≤ d) (h₀ : ℕ) {C_h2 K_h2 K_wk ε_wk C_wk : ℝ}
    (hCh2 : 0 ≤ C_h2) (hCwk : 0 ≤ C_wk) (L : ℕ) (S : Finset (Wd d)) (lam : Wd d → ℝ)
    (I : Finset (Wd d)) (z : Wd d) :
    0 ≤ rootWeakBound d h₀ C_h2 K_h2 K_wk ε_wk L C_wk S lam I z := by
  have hβ0 : 0 ≤ lamc d / (1 + lamc d) := by have := lamc_pos hd; positivity
  unfold rootWeakBound
  refine add_nonneg ?_ (Finset.sum_nonneg fun l _ => Finset.sum_nonneg fun a _ => ?_)
  · split_ifs
    · exact le_min (h2ShellBound_nonneg h₀ hCh2 _ _ _ _ _) (h2RoughBound_nonneg hCh2 _ _ _ _)
    · exact le_rfl
  · split_ifs
    · refine mul_nonneg (mul_nonneg (pow_nonneg hβ0 _) (weakPtBound_nonneg _ _ _ hCwk _ _ _))
        (Finset.sum_nonneg fun s _ =>
          le_min (h2ShellBound_nonneg h₀ hCh2 _ _ _ _ _) (h2RoughBound_nonneg hCh2 _ _ _ _))
    · exact le_rfl

private lemma h2RoughBound_shiftS_cons_le (hd : 2 ≤ d) {C K : ℝ} (hC : 0 ≤ C) (hK : 0 ≤ K)
    (T : Finset (Wd d)) (lam : Wd d → ℝ) (c : Fin (d + 1)) (l' : ℕ) (s' : Wd d) :
    h2RoughBound d C K (shiftS T [c]) (shiftL lam [c]) l' s' ≤
      (d : ℝ) * h2RoughBound d C K T lam (l' + 1) (c :: s') := by
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  have hsum : ∑ t ∈ range l', thetaInf d (shiftS T [c]) (shiftL lam [c]) l' (s'.take t) ≤
      ∑ t ∈ range (l' + 1), thetaInf d T lam (l' + 1) ((c :: s').take t) := by
    rw [Finset.sum_range_succ']
    have h0 : 0 ≤ thetaInf d T lam (l' + 1) ((c :: s').take 0) := thetaInf_nonneg _ _ _ _ _
    have h1 : ∑ t ∈ range l', thetaInf d (shiftS T [c]) (shiftL lam [c]) l' (s'.take t) ≤
        ∑ t ∈ range l', thetaInf d T lam (l' + 1) ((c :: s').take (t + 1)) :=
      Finset.sum_le_sum fun t _ => by
        simpa [List.take_succ_cons] using thetaInf_shiftS_cons_le T lam c l' (s'.take t)
    linarith
  unfold h2RoughBound
  have hpow : (d : ℝ) * (C * ((d : ℝ)⁻¹) ^ (l' + 1)) = C * ((d : ℝ)⁻¹) ^ l' := by
    rw [pow_succ]; field_simp
  calc C * ((d : ℝ)⁻¹) ^ l' *
        Real.exp (K * ∑ t ∈ range l', thetaInf d (shiftS T [c]) (shiftL lam [c]) l' (s'.take t))
      ≤ C * ((d : ℝ)⁻¹) ^ l' *
        Real.exp (K * ∑ t ∈ range (l' + 1), thetaInf d T lam (l' + 1) ((c :: s').take t)) :=
        mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hsum hK)) (by positivity)
    _ = (d : ℝ) * (C * ((d : ℝ)⁻¹) ^ (l' + 1) *
        Real.exp (K * ∑ t ∈ range (l' + 1), thetaInf d T lam (l' + 1) ((c :: s').take t))) := by
        rw [← mul_assoc, hpow]

private lemma h2ShellBound_shiftS_cons_le (hd : 2 ≤ d) (h₀ : ℕ) {C K : ℝ} (hC : 0 ≤ C)
    (hK : 0 ≤ K) (T : Finset (Wd d)) (lam : Wd d → ℝ) (c : Fin (d + 1))
    {l' : ℕ} {β : Finset (Wd d)} (hβ : ∀ t ∈ β, t.length = l' + 1) (s' : Wd d) :
    h2ShellBound d h₀ C K (shiftS T [c]) (shiftL lam [c]) l' (shI c β) s' ≤
      (d : ℝ) * h2ShellBound d h₀ C K T lam (l' + 1) β (c :: s') := by
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  have hpow : (d : ℝ) * (C * ((d : ℝ)⁻¹) ^ (l' + 1)) = C * ((d : ℝ)⁻¹) ^ l' := by
    rw [pow_succ]; field_simp
  unfold h2ShellBound
  rw [← mul_assoc, hpow]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  by_cases hl' : h₀ ≤ l'
  · have hlen_eq : l' + 1 - h₀ + 1 = (l' - h₀ + 1) + 1 := by omega
    conv_rhs => rw [hlen_eq, Finset.sum_range_succ']
    refine le_add_of_le_of_nonneg ?_ (mul_nonneg (epsH_nonneg C h₀ _) (Real.exp_pos _).le)
    refine Finset.sum_le_sum fun t _ => ?_
    have heps : epsH d C h₀ (l' - t) = epsH d C h₀ (l' + 1 - (t + 1)) := by
      congr 1; omega
    rw [heps]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (add_le_add ?_ ?_)) (epsH_nonneg C h₀ _)
    · refine mul_le_mul_of_nonneg_left ?_ hK
      conv_rhs => rw [Finset.sum_range_succ']
      refine le_add_of_le_of_nonneg (Finset.sum_le_sum fun u _ => ?_) (thetaB_nonneg _ _ _ _ _ _)
      simpa [List.take_succ_cons] using thetaB_shiftS_cons_le T lam c hβ (s'.take u)
    · refine mul_le_mul_of_nonneg_left ?_ hK
      have hbij : ∑ u ∈ Ioo (t + 1) (l' + 1), thetaInf d T lam (l' + 1) ((c :: s').take u) =
          ∑ u ∈ Ioo t l', thetaInf d T lam (l' + 1) ((c :: s').take (u + 1)) := by
        refine Finset.sum_bij (fun u _ => u - 1) ?_ ?_ ?_ ?_
        · intro u hu; simp only [mem_Ioo] at hu ⊢; omega
        · intro u₁ hu₁ u₂ hu₂ h; simp only [mem_Ioo] at hu₁ hu₂; omega
        · intro u hu; exact ⟨u + 1, by simp only [mem_Ioo] at hu ⊢; omega, by omega⟩
        · intro u hu; simp only [mem_Ioo] at hu; congr 2; omega
      rw [hbij]
      exact Finset.sum_le_sum fun u _ => by
        simpa [List.take_succ_cons] using thetaInf_shiftS_cons_le T lam c l' (s'.take u)
  · have h1 : l' - h₀ = 0 := Nat.sub_eq_zero_of_le (by omega)
    have h2 : l' + 1 - h₀ = 0 := Nat.sub_eq_zero_of_le (by omega)
    rw [h1, h2]
    simp only [Finset.sum_range_one, Nat.sub_zero, Finset.range_zero,
      Finset.sum_empty, mul_zero, zero_add]
    have he1 : epsH d C h₀ l' = 1 := by unfold epsH; rw [if_pos (by omega)]
    have he2 : epsH d C h₀ (l' + 1) = 1 := by unfold epsH; rw [if_pos (by omega)]
    rw [he1, he2, one_mul, one_mul]
    refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ hK)
    have hsub : ∑ u ∈ Ioo 0 l', thetaInf d (shiftS T [c]) (shiftL lam [c]) l' (s'.take u) ≤
        ∑ u ∈ Ioo 1 (l' + 1), thetaInf d T lam (l' + 1) ((c :: s').take u) := by
      have hbij : ∑ u ∈ Ioo 1 (l' + 1), thetaInf d T lam (l' + 1) ((c :: s').take u) =
          ∑ u ∈ Ioo 0 l', thetaInf d T lam (l' + 1) ((c :: s').take (u + 1)) := by
        refine Finset.sum_bij (fun u _ => u - 1) ?_ ?_ ?_ ?_
        · intro u hu; simp only [mem_Ioo] at hu ⊢; omega
        · intro u₁ hu₁ u₂ hu₂ h; simp only [mem_Ioo] at hu₁ hu₂; omega
        · intro u hu; exact ⟨u + 1, by simp only [mem_Ioo] at hu ⊢; omega, by omega⟩
        · intro u hu; simp only [mem_Ioo] at hu; congr 2; omega
      rw [hbij]
      exact Finset.sum_le_sum fun u _ => by
        simpa [List.take_succ_cons] using thetaInf_shiftS_cons_le T lam c l' (s'.take u)
    refine hsub.trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => thetaInf_nonneg _ _ _ _ _)
    intro u hu; simp only [mem_Ioo] at hu ⊢; omega

/-- Pointwise comparison of `rootWeakBound` under a 1-step shift `shiftS S [c]` (`overlap.md` §3.2). -/
private lemma rootWeakBound_shift_le (hd : 2 ≤ d) (h₀ : ℕ)
    {C_h2 K_h2 K_wk ε_wk C_wk : ℝ} (hCh2 : 0 ≤ C_h2) (hKh2 : 0 ≤ K_h2) (hCwk : 0 ≤ C_wk)
    (L : ℕ) (S : Finset (Wd d)) (lam : Wd d → ℝ) (Iocc : Finset (Wd d))
    (c : Fin (d + 1)) (z' : Wd d) (hz : c :: z' ∈ S) :
    rootWeakBound d h₀ C_h2 K_h2 K_wk ε_wk L C_wk
        (shiftS S [c]) (shiftL lam [c]) (shI c Iocc) z' ≤
      (d : ℝ) * rootWeakBound d h₀ C_h2 K_h2 K_wk ε_wk L C_wk S lam Iocc (c :: z') := by
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hβ0 : 0 ≤ lamc d / (1 + lamc d) := by have := lamc_pos hd; positivity
  unfold rootWeakBound
  rw [mul_add]
  refine add_le_add ?_ ?_
  · have hmem_iff : z' ∈ trunc1 (shiftS S [c]) z'.length (lev (z'.length + 1) (shI c Iocc)) ↔
        c :: z' ∈ trunc1 S (c :: z').length (lev ((c :: z').length + 1) Iocc) := by
      rw [trunc1_shiftS_cons, mem_shiftS_cons]; rfl
    by_cases hmem : c :: z' ∈ trunc1 S (c :: z').length (lev ((c :: z').length + 1) Iocc)
    · rw [if_pos (hmem_iff.2 hmem), if_pos hmem, trunc1_shiftS_cons, erase_lev_shI]
      have hβ_len : ∀ t ∈ (lev (c :: z').length Iocc).erase (c :: z'), t.length = z'.length + 1 :=
        fun t ht => by simpa using (mem_filter.1 (mem_erase.1 ht).2).2
      have h1 := h2ShellBound_shiftS_cons_le hd h₀ hCh2 hKh2
        (trunc1 S (c :: z').length (lev ((c :: z').length + 1) Iocc)) lam c hβ_len z'
      have h2 := h2RoughBound_shiftS_cons_le hd hCh2 hKh2
        (trunc1 S (c :: z').length (lev ((c :: z').length + 1) Iocc)) lam c z'.length z'
      rw [mul_min_of_nonneg _ _ hd0]
      exact min_le_min h1 h2
    · rw [if_neg (mt hmem_iff.1 hmem), if_neg hmem, mul_zero]
  · rw [Finset.mul_sum]
    have hsup : (shiftS S [c]).sup List.length + 1 ≤ S.sup List.length := by
      have hpos : 1 ≤ S.sup List.length := by
        have hle : (c :: z').length ≤ S.sup List.length := Finset.le_sup (f := List.length) hz
        simp only [List.length_cons] at hle; omega
      have hle : (shiftS S [c]).sup List.length ≤ S.sup List.length - 1 := by
        refine Finset.sup_le fun w hw => ?_
        have hcw := Finset.le_sup (f := List.length) (mem_shiftS_cons.1 hw)
        simp only [List.length_cons] at hcw; omega
      omega
    have houter : ∀ l' ∈ Ico (z'.length + 1) ((shiftS S [c]).sup List.length + 1),
        ∑ a' ∈ range (z'.length + 1),
          (if z' ∈ truncPin (shiftS S [c]) l' (lev l' (shI c Iocc)) then
            (lamc d / (1 + lamc d)) ^ (l' - a') *
              weakPtBound d K_wk ε_wk L C_wk
                (shiftS (truncPin (shiftS S [c]) l' (lev l' (shI c Iocc))) (z'.take a'))
                (shiftL (shiftL lam [c]) (z'.take a')) (z'.drop a') *
              ∑ s' ∈ (level (trunc1 (shiftS S [c]) l' (lev (l' + 1) (shI c Iocc))) l').filter
                  (fun s' => z'.take a' <+: s'),
                min (h2ShellBound d h₀ C_h2 K_h2
                      (trunc1 (shiftS S [c]) l' (lev (l' + 1) (shI c Iocc)))
                      (shiftL lam [c]) l' (lev l' (shI c Iocc)) s')
                    (h2RoughBound d C_h2 K_h2
                      (trunc1 (shiftS S [c]) l' (lev (l' + 1) (shI c Iocc)))
                      (shiftL lam [c]) l' s')
          else 0) ≤
        (d : ℝ) * ∑ a ∈ range ((c :: z').length + 1),
          (if c :: z' ∈ truncPin S (l' + 1) (lev (l' + 1) Iocc) then
            (lamc d / (1 + lamc d)) ^ ((l' + 1) - a) *
              weakPtBound d K_wk ε_wk L C_wk
                (shiftS (truncPin S (l' + 1) (lev (l' + 1) Iocc)) ((c :: z').take a))
                (shiftL lam ((c :: z').take a)) ((c :: z').drop a) *
              ∑ s ∈ (level (trunc1 S (l' + 1) (lev ((l' + 1) + 1) Iocc)) (l' + 1)).filter
                  (fun s => (c :: z').take a <+: s),
                min (h2ShellBound d h₀ C_h2 K_h2
                      (trunc1 S (l' + 1) (lev ((l' + 1) + 1) Iocc))
                      lam (l' + 1) (lev (l' + 1) Iocc) s)
                    (h2RoughBound d C_h2 K_h2
                      (trunc1 S (l' + 1) (lev ((l' + 1) + 1) Iocc)) lam (l' + 1) s)
          else 0) := by
      intro l' hl'
      have hl'1 : 1 ≤ l' := by simp only [mem_Ico] at hl'; omega
      have hβ_len : ∀ t ∈ lev (l' + 1) Iocc, t.length = l' + 1 := fun t ht => (mem_filter.1 ht).2
      have hpin : truncPin (shiftS S [c]) l' (lev l' (shI c Iocc)) =
          shiftS (truncPin S (l' + 1) (lev (l' + 1) Iocc)) [c] := by
        rw [lev_shI]; exact truncPin_shiftS_cons S c hl'1 hβ_len
      conv_rhs => rw [List.length_cons, Finset.sum_range_succ', mul_add]
      refine le_add_of_le_of_nonneg ?_ (mul_nonneg hd0 ?_)
      · rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun a' _ => ?_
        have hzp_iff : z' ∈ truncPin (shiftS S [c]) l' (lev l' (shI c Iocc)) ↔
            c :: z' ∈ truncPin S (l' + 1) (lev (l' + 1) Iocc) := by
          rw [hpin, mem_shiftS_cons]
        by_cases hzp : c :: z' ∈ truncPin S (l' + 1) (lev (l' + 1) Iocc)
        · rw [if_pos (hzp_iff.2 hzp), if_pos hzp, hpin]
          have hsub : l' + 1 - (a' + 1) = l' - a' := by omega
          have htake : (c :: z').take (a' + 1) = [c] ++ z'.take a' := rfl
          have hdrop : (c :: z').drop (a' + 1) = z'.drop a' := rfl
          rw [hsub, htake, hdrop, shiftS_shiftS, shiftL_shiftL]
          have hwp0 := weakPtBound_nonneg K_wk ε_wk L hCwk
            (shiftS (truncPin S (l' + 1) (lev (l' + 1) Iocc)) ([c] ++ z'.take a'))
            (shiftL lam ([c] ++ z'.take a')) (z'.drop a')
          have hmul : (d : ℝ) * ((lamc d / (1 + lamc d)) ^ (l' - a') *
              weakPtBound d K_wk ε_wk L C_wk
                (shiftS (truncPin S (l' + 1) (lev (l' + 1) Iocc)) ([c] ++ z'.take a'))
                (shiftL lam ([c] ++ z'.take a')) (z'.drop a') *
              ∑ s ∈ (level (trunc1 S (l' + 1) (lev ((l' + 1) + 1) Iocc)) (l' + 1)).filter
                  (fun s => [c] ++ z'.take a' <+: s),
                min (h2ShellBound d h₀ C_h2 K_h2
                      (trunc1 S (l' + 1) (lev ((l' + 1) + 1) Iocc))
                      lam (l' + 1) (lev (l' + 1) Iocc) s)
                    (h2RoughBound d C_h2 K_h2
                      (trunc1 S (l' + 1) (lev ((l' + 1) + 1) Iocc)) lam (l' + 1) s)) =
              (lamc d / (1 + lamc d)) ^ (l' - a') *
              weakPtBound d K_wk ε_wk L C_wk
                (shiftS (truncPin S (l' + 1) (lev (l' + 1) Iocc)) ([c] ++ z'.take a'))
                (shiftL lam ([c] ++ z'.take a')) (z'.drop a') *
              ((d : ℝ) * ∑ s ∈ (level (trunc1 S (l' + 1) (lev ((l' + 1) + 1) Iocc)) (l' + 1)).filter
                  (fun s => [c] ++ z'.take a' <+: s),
                min (h2ShellBound d h₀ C_h2 K_h2
                      (trunc1 S (l' + 1) (lev ((l' + 1) + 1) Iocc))
                      lam (l' + 1) (lev (l' + 1) Iocc) s)
                    (h2RoughBound d C_h2 K_h2
                      (trunc1 S (l' + 1) (lev ((l' + 1) + 1) Iocc)) lam (l' + 1) s)) := by ring
          rw [hmul]
          refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (pow_nonneg hβ0 _) hwp0)
          rw [trunc1_shiftS_cons, Finset.mul_sum]
          have hs_step : ∑ s' ∈ (level (shiftS (trunc1 S (l' + 1) (lev (l' + 2) Iocc)) [c]) l').filter
              (fun s' => z'.take a' <+: s'),
                min (h2ShellBound d h₀ C_h2 K_h2
                      (shiftS (trunc1 S (l' + 1) (lev (l' + 2) Iocc)) [c])
                      (shiftL lam [c]) l' (lev l' (shI c Iocc)) s')
                    (h2RoughBound d C_h2 K_h2
                      (shiftS (trunc1 S (l' + 1) (lev (l' + 2) Iocc)) [c])
                      (shiftL lam [c]) l' s') ≤
              ∑ s' ∈ (level (shiftS (trunc1 S (l' + 1) (lev (l' + 2) Iocc)) [c]) l').filter
                  (fun s' => z'.take a' <+: s'),
                (d : ℝ) * min (h2ShellBound d h₀ C_h2 K_h2
                      (trunc1 S (l' + 1) (lev (l' + 2) Iocc))
                      lam (l' + 1) (lev (l' + 1) Iocc) (c :: s'))
                    (h2RoughBound d C_h2 K_h2
                      (trunc1 S (l' + 1) (lev (l' + 2) Iocc)) lam (l' + 1) (c :: s')) := by
            refine Finset.sum_le_sum fun s' _ => ?_
            rw [lev_shI, mul_min_of_nonneg _ _ hd0]
            exact min_le_min
              (h2ShellBound_shiftS_cons_le hd h₀ hCh2 hKh2 _ lam c hβ_len s')
              (h2RoughBound_shiftS_cons_le hd hCh2 hKh2 _ lam c l' s')
          refine hs_step.trans ?_
          rw [← Finset.sum_image (f := fun s => (d : ℝ) * min
              (h2ShellBound d h₀ C_h2 K_h2 (trunc1 S (l' + 1) (lev (l' + 2) Iocc))
                lam (l' + 1) (lev (l' + 1) Iocc) s)
              (h2RoughBound d C_h2 K_h2 (trunc1 S (l' + 1) (lev (l' + 2) Iocc))
                lam (l' + 1) s)) (fun _ _ _ _ h => (List.cons.inj h).2)]
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
          · intro s hs
            obtain ⟨s', hs', rfl⟩ := mem_image.1 hs
            simp only [level, mem_filter, mem_shiftS_cons] at hs' ⊢
            exact ⟨⟨hs'.1.1, by simp [hs'.1.2]⟩, by simpa using hs'.2⟩
          · intro s _ _
            exact mul_nonneg hd0 (le_min (h2ShellBound_nonneg h₀ hCh2 _ _ _ _ _)
              (h2RoughBound_nonneg hCh2 _ _ _ _))
        · rw [if_neg (mt hzp_iff.1 hzp), if_neg hzp, mul_zero]
      · split_ifs
        · exact mul_nonneg (mul_nonneg (pow_nonneg hβ0 _) (weakPtBound_nonneg _ _ _ hCwk _ _ _))
            (Finset.sum_nonneg fun _ _ =>
              le_min (h2ShellBound_nonneg h₀ hCh2 _ _ _ _ _) (h2RoughBound_nonneg hCh2 _ _ _ _))
        · exact le_rfl
    have himg : ∑ l' ∈ Ico (z'.length + 1) ((shiftS S [c]).sup List.length + 1),
        (d : ℝ) * ∑ a ∈ range ((c :: z').length + 1),
          (if c :: z' ∈ truncPin S (l' + 1) (lev (l' + 1) Iocc) then
            (lamc d / (1 + lamc d)) ^ ((l' + 1) - a) *
              weakPtBound d K_wk ε_wk L C_wk
                (shiftS (truncPin S (l' + 1) (lev (l' + 1) Iocc)) ((c :: z').take a))
                (shiftL lam ((c :: z').take a)) ((c :: z').drop a) *
              ∑ s ∈ (level (trunc1 S (l' + 1) (lev ((l' + 1) + 1) Iocc)) (l' + 1)).filter
                  (fun s => (c :: z').take a <+: s),
                min (h2ShellBound d h₀ C_h2 K_h2
                      (trunc1 S (l' + 1) (lev ((l' + 1) + 1) Iocc))
                      lam (l' + 1) (lev (l' + 1) Iocc) s)
                    (h2RoughBound d C_h2 K_h2
                      (trunc1 S (l' + 1) (lev ((l' + 1) + 1) Iocc)) lam (l' + 1) s)
          else 0) ≤
        ∑ l ∈ Ico ((c :: z').length + 1) (S.sup List.length + 1),
        (d : ℝ) * ∑ a ∈ range ((c :: z').length + 1),
          (if c :: z' ∈ truncPin S l (lev l Iocc) then
            (lamc d / (1 + lamc d)) ^ (l - a) *
              weakPtBound d K_wk ε_wk L C_wk
                (shiftS (truncPin S l (lev l Iocc)) ((c :: z').take a))
                (shiftL lam ((c :: z').take a)) ((c :: z').drop a) *
              ∑ s ∈ (level (trunc1 S l (lev (l + 1) Iocc)) l).filter
                  (fun s => (c :: z').take a <+: s),
                min (h2ShellBound d h₀ C_h2 K_h2
                      (trunc1 S l (lev (l + 1) Iocc)) lam l (lev l Iocc) s)
                    (h2RoughBound d C_h2 K_h2
                      (trunc1 S l (lev (l + 1) Iocc)) lam l s)
          else 0) := by
      have hinj : Function.Injective (fun l' : ℕ => l' + 1) := Nat.succ_injective
      rw [← Finset.sum_image (f := fun l => (d : ℝ) * ∑ a ∈ range ((c :: z').length + 1),
          if c :: z' ∈ truncPin S l (lev l Iocc) then
            (lamc d / (1 + lamc d)) ^ (l - a) *
              weakPtBound d K_wk ε_wk L C_wk
                (shiftS (truncPin S l (lev l Iocc)) ((c :: z').take a))
                (shiftL lam ((c :: z').take a)) ((c :: z').drop a) *
              ∑ s ∈ (level (trunc1 S l (lev (l + 1) Iocc)) l).filter
                  (fun s => (c :: z').take a <+: s),
                min (h2ShellBound d h₀ C_h2 K_h2
                      (trunc1 S l (lev (l + 1) Iocc)) lam l (lev l Iocc) s)
                    (h2RoughBound d C_h2 K_h2
                      (trunc1 S l (lev (l + 1) Iocc)) lam l s)
          else 0) (fun _ _ _ _ h => hinj h)]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
      · intro l hl
        obtain ⟨l', hl', rfl⟩ := mem_image.1 hl
        simp only [mem_Ico, List.length_cons] at hl' ⊢; omega
      · intro l _ _
        refine mul_nonneg hd0 (Finset.sum_nonneg fun a _ => ?_)
        split_ifs
        · exact mul_nonneg (mul_nonneg (pow_nonneg hβ0 _) (weakPtBound_nonneg _ _ _ hCwk _ _ _))
            (Finset.sum_nonneg fun _ _ =>
              le_min (h2ShellBound_nonneg h₀ hCh2 _ _ _ _ _) (h2RoughBound_nonneg hCh2 _ _ _ _))
        · exact le_rfl
    exact (Finset.sum_le_sum houter).trans himg

end ShiftBound

/-! ## Section 2: Analytic bounds on `rootWeakBound` from (D5) -/

section Analytic

private lemma bfac_nonneg {V : Type} [Fintype V] [DecidableEq V] {d : ℕ} (ε : ℝ)
    (μ : (V → Bool) → ℝ) (L : List (Tst V d)) (σ : V → Bool) :
    0 ≤ bfac ε μ L σ := by
  unfold bfac
  have h0 : 0 ≤ (L.map (fun t => (d : ℝ) ^ (ε * (t.sc : ℝ)) * tfail μ t σ)).sum := by
    refine List.sum_nonneg fun y hy => ?_
    rcases List.mem_map.1 hy with ⟨t, _, rfl⟩
    refine mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg d) _) ?_
    unfold tfail; split_ifs <;> norm_num
  linarith

private lemma geom_sum_le_inv {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (N : ℕ) :
    ∑ k ∈ range N, q ^ k ≤ (1 - q)⁻¹ := by
  rw [geom_sum_eq hq1.ne]
  have h1q : 0 < 1 - q := by linarith
  have hqn : 0 ≤ q ^ N := pow_nonneg hq0 N
  have hrew : (q ^ N - 1) / (q - 1) = (1 - q ^ N) / (1 - q) := by
    rw [← neg_div_neg_eq]; ring_nf
  rw [hrew, inv_eq_one_div]
  exact div_le_div_of_nonneg_right (by linarith) h1q.le

private lemma double_geom_sum_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (m M : ℕ) :
    ∑ l ∈ Ico (m + 1) M, ∑ a ∈ range (m + 1), q ^ (l - a) ≤ (1 - q)⁻¹ ^ 2 := by
  have hfact : ∑ l ∈ Ico (m + 1) M, ∑ a ∈ range (m + 1), q ^ (l - a) =
      (∑ l ∈ Ico (m + 1) M, q ^ (l - m)) * ∑ a ∈ range (m + 1), q ^ (m - a) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    simp only [mem_Ico, mem_range] at hl ha
    rw [← pow_add]; congr 1; omega
  rw [hfact, sq]
  have h1 : ∑ l ∈ Ico (m + 1) M, q ^ (l - m) ≤ (1 - q)⁻¹ := by
    have hinj : Set.InjOn (fun l : ℕ => l - m) (Ico (m + 1) M : Set ℕ) := by
      intro l₁ hl₁ l₂ hl₂ h
      simp only [Finset.mem_coe, mem_Ico] at hl₁ hl₂
      dsimp at h; omega
    have hsub : (Ico (m + 1) M).image (fun l => l - m) ⊆ range M := by
      intro u hu
      obtain ⟨l, hl, rfl⟩ := mem_image.1 hu
      simp only [mem_Ico, mem_range] at hl ⊢; omega
    calc ∑ l ∈ Ico (m + 1) M, q ^ (l - m)
        = ∑ u ∈ (Ico (m + 1) M).image (fun l => l - m), q ^ u :=
          (Finset.sum_image (fun x hx y hy h => hinj hx hy h)).symm
      _ ≤ ∑ u ∈ range M, q ^ u :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => pow_nonneg hq0 _)
      _ ≤ (1 - q)⁻¹ := geom_sum_le_inv hq0 hq1 M
  have h2 : ∑ a ∈ range (m + 1), q ^ (m - a) ≤ (1 - q)⁻¹ := by
    have hbij : ∑ a ∈ range (m + 1), q ^ (m - a) = ∑ v ∈ range (m + 1), q ^ v := by
      refine Finset.sum_bij (fun a _ => m - a) ?_ ?_ ?_ ?_
      · intro a ha; simp only [mem_range] at ha ⊢; omega
      · intro a₁ ha₁ a₂ ha₂ h; simp only [mem_range] at ha₁ ha₂; omega
      · intro v hv; exact ⟨m - v, by simp only [mem_range] at hv ⊢; omega, by simp only [mem_range] at hv; omega⟩
      · intro _ _; rfl
    rw [hbij]
    exact geom_sum_le_inv hq0 hq1 (m + 1)
  exact mul_le_mul h1 h2 (Finset.sum_nonneg fun _ _ => pow_nonneg hq0 _)
    (inv_nonneg.2 (by linarith))

private def deltaBeta (d : ℕ) : ℝ :=
  Real.log ((1 + lamc d) / lamc d) / Real.log (d : ℝ)

private lemma deltaBeta_pos {d : ℕ} (hd : 2 ≤ d) : 0 < deltaBeta d := by
  have hd1 : (1 : ℝ) < d := by exact_mod_cast (show 1 < d by omega)
  have hlc : 0 < lamc d := lamc_pos hd
  have hgt : (1 : ℝ) < (1 + lamc d) / lamc d := by
    rw [one_lt_div hlc]; linarith
  exact div_pos (Real.log_pos hgt) (Real.log_pos hd1)

private lemma beta_eq_rpow_neg_deltaBeta {d : ℕ} (hd : 2 ≤ d) :
    lamc d / (1 + lamc d) = (d : ℝ) ^ (-deltaBeta d) := by
  have hd1 : (1 : ℝ) < d := by exact_mod_cast (show 1 < d by omega)
  have hd0 : (0 : ℝ) < d := by linarith
  have hlogd : 0 < Real.log (d : ℝ) := Real.log_pos hd1
  have hlc : 0 < lamc d := lamc_pos hd
  rw [Real.rpow_def_of_pos hd0]
  have h1 : Real.log (d : ℝ) * -deltaBeta d = -Real.log ((1 + lamc d) / lamc d) := by
    unfold deltaBeta; field_simp [hlogd.ne']
  rw [h1, Real.exp_neg, Real.exp_log (by positivity), inv_div]

private lemma beta_mul_rpow_lt_one {d : ℕ} (hd : 2 ≤ d) :
    (lamc d / (1 + lamc d)) * (d : ℝ) ^ (deltaBeta d / 4) < 1 := by
  have hd1 : (1 : ℝ) < d := by exact_mod_cast (show 1 < d by omega)
  have hd0 : (0 : ℝ) < d := by linarith
  have hδ : 0 < deltaBeta d := deltaBeta_pos hd
  rw [beta_eq_rpow_neg_deltaBeta hd, ← Real.rpow_add hd0, ← Real.rpow_zero (d : ℝ)]
  exact Real.rpow_lt_rpow_of_exponent_lt hd1 (by linarith)

/-- Core `(D4)` summation lemma (`overlap.md:98`, `C3-overlap.md` §4 (D4)): bounds `rootWeakBound`
(both rough and tested) from the `(D5)` shell/rough/defect-sum hypotheses and a branching count. -/
private lemma rootWeakBound_le_both {d h₀ L R j : ℕ} (hd : 2 ≤ d)
    {C_h2 K_h2 K_wk C_wk C_θ C_d5 ζ' ε' B : ℝ}
    (hCh2 : 0 ≤ C_h2) (hKwk : 0 ≤ K_wk) (hCwk : 0 ≤ C_wk) (hCθ : 0 ≤ C_θ)
    (hCd5 : 0 ≤ C_d5) (hB : 0 ≤ B)
    (hζ'0 : 0 < ζ') (hζ' : ζ' ≤ deltaBeta d / 8)
    (hε'0 : 0 < ε') (hε' : ε' ≤ deltaBeta d / 8)
    (hL_rate : K_wk * C_θ / (Real.log (d : ℝ) * Real.sqrt L) ≤ deltaBeta d / 4)
    (hR_rate : K_wk * C_θ / (Real.log (d : ℝ) * Real.sqrt R) ≤ deltaBeta d / 8)
    {S : Finset (Wd d)} {lam : Wd d → ℝ} {Iocc : Finset (Wd d)} {z : Wd d} (hz : z ∈ S)
    (hcard : ∀ l a : ℕ, a ≤ z.length → z.length < l →
      ((level (trunc1 S l (lev (l + 1) Iocc)) l).filter (fun s => z.take a <+: s)).card ≤
        (d + 1) * d ^ (l - a))
    (hH2 : ∀ l : ℕ, z.length ≤ l → ∀ a : ℕ, a ≤ z.length →
      ∀ s ∈ (level (trunc1 S l (lev (l + 1) Iocc)) l).filter (fun s => z.take a <+: s),
        h2RoughBound d C_h2 K_h2 (trunc1 S l (lev (l + 1) Iocc)) lam l s ≤
          C_d5 * (d : ℝ) ^ (-(1 - ζ') * (l : ℝ)) ∧
        h2ShellBound d h₀ C_h2 K_h2 (trunc1 S l (lev (l + 1) Iocc)) lam l
            (if l = z.length then (lev l Iocc).erase z else lev l Iocc) s ≤
          C_d5 * (d : ℝ) ^ (-(l : ℝ) + ε' * ((j + (l - a) : ℕ) : ℝ)) * B)
    (hTh : ∀ l : ℕ, z.length < l → ∀ a : ℕ, a ≤ z.length →
      z ∈ truncPin S l (lev l Iocc) →
      ∑ t ∈ range (L * ((z.drop a).length / L)),
        thetaInf d (shiftS (truncPin S l (lev l Iocc)) (z.take a))
          (shiftL lam (z.take a)) (L * (t / L + 1)) ((z.drop a).take t) ≤
        C_θ * (((z.drop a).length : ℝ) / Real.sqrt L +
          ((z.drop a).length : ℝ) / Real.sqrt R + 1)) :
    let q := (d : ℝ) ^ (-(deltaBeta d / 4))
    let M := C_d5 * (1 + C_wk * Real.exp (K_wk * C_θ) * ((d : ℝ) + 1) * (1 - q)⁻¹ ^ 2)
    rootWeakBound d h₀ C_h2 K_h2 K_wk (deltaBeta d / 4) L C_wk S lam Iocc z ≤
      M * (d : ℝ) ^ (-(1 - ζ') * (z.length : ℝ)) ∧
    rootWeakBound d h₀ C_h2 K_h2 K_wk (deltaBeta d / 4) L C_wk S lam Iocc z ≤
      M * (d : ℝ) ^ (-(z.length : ℝ) + ε' * (j : ℝ)) * B := by
  intro q M
  have hd1 : (1 : ℝ) < d := by exact_mod_cast (show 1 < d by omega)
  have hd0 : (0 : ℝ) < d := by linarith
  have hlogd : 0 < Real.log (d : ℝ) := Real.log_pos hd1
  have hδ : 0 < deltaBeta d := deltaBeta_pos hd
  have hq0 : 0 ≤ q := Real.rpow_nonneg hd0.le _
  have hq1 : q < 1 := by
    show (d : ℝ) ^ (-(deltaBeta d / 4)) < 1
    rw [← Real.rpow_zero (d : ℝ)]
    exact Real.rpow_lt_rpow_of_exponent_lt hd1 (by linarith)
  have hβ_eq := beta_eq_rpow_neg_deltaBeta hd
  have hL_mul : K_wk * C_θ / Real.sqrt L ≤ (deltaBeta d / 4) * Real.log (d : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left hL_rate hlogd.le
    have e : Real.log (d : ℝ) * (K_wk * C_θ / (Real.log (d : ℝ) * Real.sqrt L)) =
        K_wk * C_θ / Real.sqrt L := by
      rw [mul_div_assoc', div_mul_eq_div_div, mul_div_cancel_left₀ _ hlogd.ne']
    linarith [e]
  have hR_mul : K_wk * C_θ / Real.sqrt R ≤ (deltaBeta d / 8) * Real.log (d : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left hR_rate hlogd.le
    have e : Real.log (d : ℝ) * (K_wk * C_θ / (Real.log (d : ℝ) * Real.sqrt R)) =
        K_wk * C_θ / Real.sqrt R := by
      rw [mul_div_assoc', div_mul_eq_div_div, mul_div_cancel_left₀ _ hlogd.ne']
    linarith [e]
  -- Shared estimate on `β^(l-a) * weakPtBound`
  have hret_pref : ∀ l a : ℕ, z.length < l → a ≤ z.length → z ∈ truncPin S l (lev l Iocc) →
      (lamc d / (1 + lamc d)) ^ (l - a) *
        weakPtBound d K_wk (deltaBeta d / 4) L C_wk
          (shiftS (truncPin S l (lev l Iocc)) (z.take a)) (shiftL lam (z.take a)) (z.drop a) ≤
        C_wk * Real.exp (K_wk * C_θ) *
          (d : ℝ) ^ (-((z.length - a : ℕ) : ℝ) - (3 / 8 * deltaBeta d) * ((l - a : ℕ) : ℝ)) := by
    intro l a hlt ha hzp
    have hdrop_len : (z.drop a).length = z.length - a := List.length_drop
    have hth := hTh l hlt a ha hzp
    have hexp : Real.exp (K_wk * ∑ t ∈ range (L * ((z.length - a) / L)),
          thetaInf d (shiftS (truncPin S l (lev l Iocc)) (z.take a))
            (shiftL lam (z.take a)) (L * (t / L + 1)) ((z.drop a).take t)) ≤
        Real.exp (K_wk * C_θ) * (d : ℝ) ^ ((3 / 8 * deltaBeta d) * ((z.length - a : ℕ) : ℝ)) := by
      have harg : K_wk * ∑ t ∈ range (L * ((z.length - a) / L)),
            thetaInf d (shiftS (truncPin S l (lev l Iocc)) (z.take a))
              (shiftL lam (z.take a)) (L * (t / L + 1)) ((z.drop a).take t) ≤
          K_wk * C_θ + Real.log (d : ℝ) * ((3 / 8 * deltaBeta d) * ((z.length - a : ℕ) : ℝ)) := by
        have h1 : K_wk * ∑ t ∈ range (L * ((z.drop a).length / L)),
              thetaInf d (shiftS (truncPin S l (lev l Iocc)) (z.take a))
                (shiftL lam (z.take a)) (L * (t / L + 1)) ((z.drop a).take t) ≤
            K_wk * (C_θ * (((z.drop a).length : ℝ) / Real.sqrt L +
              ((z.drop a).length : ℝ) / Real.sqrt R + 1)) :=
          mul_le_mul_of_nonneg_left hth hKwk
        have h2 : K_wk * (C_θ * (((z.length - a : ℕ) : ℝ) / Real.sqrt L +
              ((z.length - a : ℕ) : ℝ) / Real.sqrt R + 1)) =
            K_wk * C_θ + (K_wk * C_θ / Real.sqrt L + K_wk * C_θ / Real.sqrt R) *
              ((z.length - a : ℕ) : ℝ) := by ring
        have h3 : (K_wk * C_θ / Real.sqrt L + K_wk * C_θ / Real.sqrt R) *
              ((z.length - a : ℕ) : ℝ) ≤
            ((3 / 8 * deltaBeta d) * Real.log (d : ℝ)) * ((z.length - a : ℕ) : ℝ) := by
          refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
          linarith
        rw [hdrop_len] at h1
        linarith
      calc Real.exp _ ≤ Real.exp (K_wk * C_θ +
            Real.log (d : ℝ) * ((3 / 8 * deltaBeta d) * ((z.length - a : ℕ) : ℝ))) :=
            Real.exp_le_exp.2 harg
        _ = Real.exp (K_wk * C_θ) *
            Real.exp (Real.log (d : ℝ) * ((3 / 8 * deltaBeta d) * ((z.length - a : ℕ) : ℝ))) :=
            Real.exp_add _ _
        _ = Real.exp (K_wk * C_θ) *
            (d : ℝ) ^ ((3 / 8 * deltaBeta d) * ((z.length - a : ℕ) : ℝ)) := by
            rw [Real.rpow_def_of_pos hd0]
    have hβpow : (lamc d / (1 + lamc d)) ^ (l - a) =
        (d : ℝ) ^ (-deltaBeta d * ((l - a : ℕ) : ℝ)) := by
      rw [hβ_eq, ← Real.rpow_natCast, ← Real.rpow_mul hd0.le]
    have hma_le : ((z.length - a : ℕ) : ℝ) ≤ ((l - a : ℕ) : ℝ) := by
      exact_mod_cast (show z.length - a ≤ l - a by omega)
    unfold weakPtBound
    rw [hdrop_len, hβpow]
    calc (d : ℝ) ^ (-deltaBeta d * ((l - a : ℕ) : ℝ)) *
          (C_wk * (d : ℝ) ^ (-(1 - deltaBeta d / 4) * ((z.length - a : ℕ) : ℝ)) *
            Real.exp _)
        ≤ (d : ℝ) ^ (-deltaBeta d * ((l - a : ℕ) : ℝ)) *
          (C_wk * (d : ℝ) ^ (-(1 - deltaBeta d / 4) * ((z.length - a : ℕ) : ℝ)) *
            (Real.exp (K_wk * C_θ) *
              (d : ℝ) ^ ((3 / 8 * deltaBeta d) * ((z.length - a : ℕ) : ℝ)))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hexp
              (mul_nonneg hCwk (Real.rpow_nonneg hd0.le _)))
            (Real.rpow_nonneg hd0.le _)
      _ = C_wk * Real.exp (K_wk * C_θ) *
            ((d : ℝ) ^ (-deltaBeta d * ((l - a : ℕ) : ℝ)) *
              (d : ℝ) ^ (-(1 - deltaBeta d / 4) * ((z.length - a : ℕ) : ℝ)) *
              (d : ℝ) ^ ((3 / 8 * deltaBeta d) * ((z.length - a : ℕ) : ℝ))) := by ring
      _ = C_wk * Real.exp (K_wk * C_θ) *
            (d : ℝ) ^ (-deltaBeta d * ((l - a : ℕ) : ℝ) +
              -(1 - deltaBeta d / 4) * ((z.length - a : ℕ) : ℝ) +
              (3 / 8 * deltaBeta d) * ((z.length - a : ℕ) : ℝ)) := by
            rw [← Real.rpow_add hd0, ← Real.rpow_add hd0]
      _ ≤ C_wk * Real.exp (K_wk * C_θ) *
            (d : ℝ) ^ (-((z.length - a : ℕ) : ℝ) - (3 / 8 * deltaBeta d) * ((l - a : ℕ) : ℝ)) := by
            refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hd1.le ?_)
              (mul_nonneg hCwk (Real.exp_pos _).le)
            nlinarith
  -- Direct term helper
  have hz_mem_lev : z ∈ trunc1 S z.length (lev (z.length + 1) Iocc) →
      z ∈ (level (trunc1 S z.length (lev (z.length + 1) Iocc)) z.length).filter
        (fun s => z.take z.length <+: s) := fun h => by
    simp [level, h]
  constructor
  · -- (1) Rough bound
    unfold rootWeakBound
    have hdir : (if z ∈ trunc1 S z.length (lev (z.length + 1) Iocc) then
        min (h2ShellBound d h₀ C_h2 K_h2 (trunc1 S z.length (lev (z.length + 1) Iocc))
              lam z.length ((lev z.length Iocc).erase z) z)
            (h2RoughBound d C_h2 K_h2 (trunc1 S z.length (lev (z.length + 1) Iocc))
              lam z.length z)
        else 0) ≤ C_d5 * (d : ℝ) ^ (-(1 - ζ') * (z.length : ℝ)) := by
      split_ifs with hzm
      · exact (min_le_right _ _).trans (hH2 z.length le_rfl z.length le_rfl z (hz_mem_lev hzm)).1
      · exact mul_nonneg hCd5 (Real.rpow_nonneg hd0.le _)
    have hret : ∑ l ∈ Ico (z.length + 1) (S.sup List.length + 1), ∑ a ∈ range (z.length + 1),
        (if z ∈ truncPin S l (lev l Iocc) then
          (lamc d / (1 + lamc d)) ^ (l - a) *
            weakPtBound d K_wk (deltaBeta d / 4) L C_wk
              (shiftS (truncPin S l (lev l Iocc)) (z.take a)) (shiftL lam (z.take a)) (z.drop a) *
            ∑ s ∈ (level (trunc1 S l (lev (l + 1) Iocc)) l).filter (fun s => z.take a <+: s),
              min (h2ShellBound d h₀ C_h2 K_h2 (trunc1 S l (lev (l + 1) Iocc)) lam l (lev l Iocc) s)
                  (h2RoughBound d C_h2 K_h2 (trunc1 S l (lev (l + 1) Iocc)) lam l s)
        else 0) ≤
        C_d5 * (C_wk * Real.exp (K_wk * C_θ) * ((d : ℝ) + 1) * (1 - q)⁻¹ ^ 2) *
          (d : ℝ) ^ (-(1 - ζ') * (z.length : ℝ)) := by
      have hterm : ∀ l ∈ Ico (z.length + 1) (S.sup List.length + 1), ∀ a ∈ range (z.length + 1),
          (if z ∈ truncPin S l (lev l Iocc) then
            (lamc d / (1 + lamc d)) ^ (l - a) *
              weakPtBound d K_wk (deltaBeta d / 4) L C_wk
                (shiftS (truncPin S l (lev l Iocc)) (z.take a)) (shiftL lam (z.take a)) (z.drop a) *
              ∑ s ∈ (level (trunc1 S l (lev (l + 1) Iocc)) l).filter (fun s => z.take a <+: s),
                min (h2ShellBound d h₀ C_h2 K_h2 (trunc1 S l (lev (l + 1) Iocc)) lam l (lev l Iocc) s)
                    (h2RoughBound d C_h2 K_h2 (trunc1 S l (lev (l + 1) Iocc)) lam l s)
          else 0) ≤
          (C_d5 * (C_wk * Real.exp (K_wk * C_θ) * ((d : ℝ) + 1)) *
            (d : ℝ) ^ (-(1 - ζ') * (z.length : ℝ))) * q ^ (l - a) := by
        intro l hl a ha
        simp only [mem_Ico, mem_range] at hl ha
        split_ifs with hzp
        · have hpre := hret_pref l a (by omega) (by omega) hzp
          have hs_sum : ∑ s ∈ (level (trunc1 S l (lev (l + 1) Iocc)) l).filter
              (fun s => z.take a <+: s),
                min (h2ShellBound d h₀ C_h2 K_h2 (trunc1 S l (lev (l + 1) Iocc)) lam l (lev l Iocc) s)
                    (h2RoughBound d C_h2 K_h2 (trunc1 S l (lev (l + 1) Iocc)) lam l s) ≤
              ((d : ℝ) + 1) * (d : ℝ) ^ ((l - a : ℕ) : ℝ) *
                (C_d5 * (d : ℝ) ^ (-(1 - ζ') * (l : ℝ))) := by
            calc _ ≤ ∑ _s ∈ (level (trunc1 S l (lev (l + 1) Iocc)) l).filter
                    (fun s => z.take a <+: s), C_d5 * (d : ℝ) ^ (-(1 - ζ') * (l : ℝ)) :=
                  Finset.sum_le_sum fun s hs =>
                    (min_le_right _ _).trans (hH2 l (by omega) a (by omega) s hs).1
              _ = (((level (trunc1 S l (lev (l + 1) Iocc)) l).filter
                    (fun s => z.take a <+: s)).card : ℝ) *
                    (C_d5 * (d : ℝ) ^ (-(1 - ζ') * (l : ℝ))) := by
                  rw [Finset.sum_const, nsmul_eq_mul]
              _ ≤ ((d : ℝ) + 1) * (d : ℝ) ^ ((l - a : ℕ) : ℝ) *
                    (C_d5 * (d : ℝ) ^ (-(1 - ζ') * (l : ℝ))) := by
                  refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hCd5 (Real.rpow_nonneg hd0.le _))
                  have hc : (((level (trunc1 S l (lev (l + 1) Iocc)) l).filter
                      (fun s => z.take a <+: s)).card : ℝ) ≤
                      (((d + 1) * d ^ (l - a) : ℕ) : ℝ) := by
                    exact_mod_cast hcard l a (by omega) (by omega)
                  simpa [Real.rpow_natCast] using hc
          have hs_nn : 0 ≤ ∑ s ∈ (level (trunc1 S l (lev (l + 1) Iocc)) l).filter
              (fun s => z.take a <+: s),
                min (h2ShellBound d h₀ C_h2 K_h2 (trunc1 S l (lev (l + 1) Iocc)) lam l (lev l Iocc) s)
                    (h2RoughBound d C_h2 K_h2 (trunc1 S l (lev (l + 1) Iocc)) lam l s) :=
            Finset.sum_nonneg fun _ _ =>
              le_min (h2ShellBound_nonneg h₀ hCh2 _ _ _ _ _) (h2RoughBound_nonneg hCh2 _ _ _ _)
          have hcast_ma : ((z.length - a : ℕ) : ℝ) = (z.length : ℝ) - (a : ℝ) := by
            rw [Nat.cast_sub (by omega)]
          have hcast_la : ((l - a : ℕ) : ℝ) = (l : ℝ) - (a : ℝ) := by
            rw [Nat.cast_sub (by omega)]
          have hl_ge : (z.length : ℝ) ≤ (l : ℝ) := by exact_mod_cast (show z.length ≤ l by omega)
          have ha_nn : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a
          have hqpow : q ^ (l - a) = (d : ℝ) ^ (-(deltaBeta d / 4) * ((l - a : ℕ) : ℝ)) := by
            show ((d : ℝ) ^ (-(deltaBeta d / 4))) ^ (l - a) = _
            rw [← Real.rpow_natCast, ← Real.rpow_mul hd0.le]
          calc _ ≤ (C_wk * Real.exp (K_wk * C_θ) *
                (d : ℝ) ^ (-((z.length - a : ℕ) : ℝ) - (3 / 8 * deltaBeta d) * ((l - a : ℕ) : ℝ))) *
                (((d : ℝ) + 1) * (d : ℝ) ^ ((l - a : ℕ) : ℝ) *
                  (C_d5 * (d : ℝ) ^ (-(1 - ζ') * (l : ℝ)))) :=
                mul_le_mul hpre hs_sum hs_nn
                  (mul_nonneg (mul_nonneg hCwk (Real.exp_pos _).le) (Real.rpow_nonneg hd0.le _))
            _ = (C_d5 * (C_wk * Real.exp (K_wk * C_θ) * ((d : ℝ) + 1))) *
                ((d : ℝ) ^ (-((z.length - a : ℕ) : ℝ) - (3 / 8 * deltaBeta d) * ((l - a : ℕ) : ℝ)) *
                  (d : ℝ) ^ ((l - a : ℕ) : ℝ) * (d : ℝ) ^ (-(1 - ζ') * (l : ℝ))) := by ring
            _ = (C_d5 * (C_wk * Real.exp (K_wk * C_θ) * ((d : ℝ) + 1))) *
                (d : ℝ) ^ (-((z.length - a : ℕ) : ℝ) - (3 / 8 * deltaBeta d) * ((l - a : ℕ) : ℝ) +
                  ((l - a : ℕ) : ℝ) + -(1 - ζ') * (l : ℝ)) := by
                rw [← Real.rpow_add hd0, ← Real.rpow_add hd0]
            _ ≤ (C_d5 * (C_wk * Real.exp (K_wk * C_θ) * ((d : ℝ) + 1))) *
                (d : ℝ) ^ (-(1 - ζ') * (z.length : ℝ) + -(deltaBeta d / 4) * ((l - a : ℕ) : ℝ)) := by
                refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hd1.le ?_)
                  (mul_nonneg hCd5 (mul_nonneg (mul_nonneg hCwk (Real.exp_pos _).le) (by positivity)))
                rw [hcast_ma, hcast_la]
                have hlm : (0 : ℝ) ≤ (l : ℝ) - (z.length : ℝ) := by linarith
                nlinarith
            _ = _ := by rw [Real.rpow_add hd0, ← hqpow]; ring
        · exact mul_nonneg (mul_nonneg (mul_nonneg hCd5
            (mul_nonneg (mul_nonneg hCwk (Real.exp_pos _).le) (by positivity)))
            (Real.rpow_nonneg hd0.le _)) (pow_nonneg hq0 _)
      calc _ ≤ ∑ l ∈ Ico (z.length + 1) (S.sup List.length + 1), ∑ a ∈ range (z.length + 1),
              (C_d5 * (C_wk * Real.exp (K_wk * C_θ) * ((d : ℝ) + 1)) *
                (d : ℝ) ^ (-(1 - ζ') * (z.length : ℝ))) * q ^ (l - a) :=
            Finset.sum_le_sum fun l hl => Finset.sum_le_sum fun a ha => hterm l hl a ha
        _ = (C_d5 * (C_wk * Real.exp (K_wk * C_θ) * ((d : ℝ) + 1)) *
              (d : ℝ) ^ (-(1 - ζ') * (z.length : ℝ))) *
              ∑ l ∈ Ico (z.length + 1) (S.sup List.length + 1),
                ∑ a ∈ range (z.length + 1), q ^ (l - a) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ => (Finset.mul_sum _ _ _).symm
        _ ≤ (C_d5 * (C_wk * Real.exp (K_wk * C_θ) * ((d : ℝ) + 1)) *
              (d : ℝ) ^ (-(1 - ζ') * (z.length : ℝ))) * (1 - q)⁻¹ ^ 2 :=
            mul_le_mul_of_nonneg_left (double_geom_sum_le hq0 hq1 _ _)
              (mul_nonneg (mul_nonneg hCd5 (mul_nonneg (mul_nonneg hCwk (Real.exp_pos _).le)
                (by positivity))) (Real.rpow_nonneg hd0.le _))
        _ = _ := by ring
    calc _ ≤ C_d5 * (d : ℝ) ^ (-(1 - ζ') * (z.length : ℝ)) +
            C_d5 * (C_wk * Real.exp (K_wk * C_θ) * ((d : ℝ) + 1) * (1 - q)⁻¹ ^ 2) *
              (d : ℝ) ^ (-(1 - ζ') * (z.length : ℝ)) := add_le_add hdir hret
      _ = M * (d : ℝ) ^ (-(1 - ζ') * (z.length : ℝ)) := by simp only [M]; ring
  · -- (2) Tested bound
    unfold rootWeakBound
    have hdir : (if z ∈ trunc1 S z.length (lev (z.length + 1) Iocc) then
        min (h2ShellBound d h₀ C_h2 K_h2 (trunc1 S z.length (lev (z.length + 1) Iocc))
              lam z.length ((lev z.length Iocc).erase z) z)
            (h2RoughBound d C_h2 K_h2 (trunc1 S z.length (lev (z.length + 1) Iocc))
              lam z.length z)
        else 0) ≤ C_d5 * (d : ℝ) ^ (-(z.length : ℝ) + ε' * (j : ℝ)) * B := by
      split_ifs with hzm
      · have h2 := (hH2 z.length le_rfl z.length le_rfl z (hz_mem_lev hzm)).2
        simp only [↓reduceIte, Nat.sub_self, Nat.add_zero] at h2
        exact (min_le_left _ _).trans h2
      · exact mul_nonneg (mul_nonneg hCd5 (Real.rpow_nonneg hd0.le _)) hB
    have hret : ∑ l ∈ Ico (z.length + 1) (S.sup List.length + 1), ∑ a ∈ range (z.length + 1),
        (if z ∈ truncPin S l (lev l Iocc) then
          (lamc d / (1 + lamc d)) ^ (l - a) *
            weakPtBound d K_wk (deltaBeta d / 4) L C_wk
              (shiftS (truncPin S l (lev l Iocc)) (z.take a)) (shiftL lam (z.take a)) (z.drop a) *
            ∑ s ∈ (level (trunc1 S l (lev (l + 1) Iocc)) l).filter (fun s => z.take a <+: s),
              min (h2ShellBound d h₀ C_h2 K_h2 (trunc1 S l (lev (l + 1) Iocc)) lam l (lev l Iocc) s)
                  (h2RoughBound d C_h2 K_h2 (trunc1 S l (lev (l + 1) Iocc)) lam l s)
        else 0) ≤
        C_d5 * (C_wk * Real.exp (K_wk * C_θ) * ((d : ℝ) + 1) * (1 - q)⁻¹ ^ 2) *
          (d : ℝ) ^ (-(z.length : ℝ) + ε' * (j : ℝ)) * B := by
      have hterm : ∀ l ∈ Ico (z.length + 1) (S.sup List.length + 1), ∀ a ∈ range (z.length + 1),
          (if z ∈ truncPin S l (lev l Iocc) then
            (lamc d / (1 + lamc d)) ^ (l - a) *
              weakPtBound d K_wk (deltaBeta d / 4) L C_wk
                (shiftS (truncPin S l (lev l Iocc)) (z.take a)) (shiftL lam (z.take a)) (z.drop a) *
              ∑ s ∈ (level (trunc1 S l (lev (l + 1) Iocc)) l).filter (fun s => z.take a <+: s),
                min (h2ShellBound d h₀ C_h2 K_h2 (trunc1 S l (lev (l + 1) Iocc)) lam l (lev l Iocc) s)
                    (h2RoughBound d C_h2 K_h2 (trunc1 S l (lev (l + 1) Iocc)) lam l s)
          else 0) ≤
          (C_d5 * (C_wk * Real.exp (K_wk * C_θ) * ((d : ℝ) + 1)) *
            (d : ℝ) ^ (-(z.length : ℝ) + ε' * (j : ℝ)) * B) * q ^ (l - a) := by
        intro l hl a ha
        simp only [mem_Ico, mem_range] at hl ha
        split_ifs with hzp
        · have hpre := hret_pref l a (by omega) (by omega) hzp
          have hne_l : l ≠ z.length := by omega
          have hs_sum : ∑ s ∈ (level (trunc1 S l (lev (l + 1) Iocc)) l).filter
              (fun s => z.take a <+: s),
                min (h2ShellBound d h₀ C_h2 K_h2 (trunc1 S l (lev (l + 1) Iocc)) lam l (lev l Iocc) s)
                    (h2RoughBound d C_h2 K_h2 (trunc1 S l (lev (l + 1) Iocc)) lam l s) ≤
              ((d : ℝ) + 1) * (d : ℝ) ^ ((l - a : ℕ) : ℝ) *
                (C_d5 * (d : ℝ) ^ (-(l : ℝ) + ε' * ((j + (l - a) : ℕ) : ℝ)) * B) := by
            calc _ ≤ ∑ _s ∈ (level (trunc1 S l (lev (l + 1) Iocc)) l).filter
                    (fun s => z.take a <+: s),
                    C_d5 * (d : ℝ) ^ (-(l : ℝ) + ε' * ((j + (l - a) : ℕ) : ℝ)) * B := by
                  refine Finset.sum_le_sum fun s hs => (min_le_left _ _).trans ?_
                  have h2 := (hH2 l (by omega) a (by omega) s hs).2
                  rwa [if_neg hne_l] at h2
              _ = (((level (trunc1 S l (lev (l + 1) Iocc)) l).filter
                    (fun s => z.take a <+: s)).card : ℝ) *
                    (C_d5 * (d : ℝ) ^ (-(l : ℝ) + ε' * ((j + (l - a) : ℕ) : ℝ)) * B) := by
                  rw [Finset.sum_const, nsmul_eq_mul]
              _ ≤ ((d : ℝ) + 1) * (d : ℝ) ^ ((l - a : ℕ) : ℝ) *
                    (C_d5 * (d : ℝ) ^ (-(l : ℝ) + ε' * ((j + (l - a) : ℕ) : ℝ)) * B) := by
                  refine mul_le_mul_of_nonneg_right ?_
                    (mul_nonneg (mul_nonneg hCd5 (Real.rpow_nonneg hd0.le _)) hB)
                  have hc : (((level (trunc1 S l (lev (l + 1) Iocc)) l).filter
                      (fun s => z.take a <+: s)).card : ℝ) ≤
                      (((d + 1) * d ^ (l - a) : ℕ) : ℝ) := by
                    exact_mod_cast hcard l a (by omega) (by omega)
                  simpa [Real.rpow_natCast] using hc
          have hs_nn : 0 ≤ ∑ s ∈ (level (trunc1 S l (lev (l + 1) Iocc)) l).filter
              (fun s => z.take a <+: s),
                min (h2ShellBound d h₀ C_h2 K_h2 (trunc1 S l (lev (l + 1) Iocc)) lam l (lev l Iocc) s)
                    (h2RoughBound d C_h2 K_h2 (trunc1 S l (lev (l + 1) Iocc)) lam l s) :=
            Finset.sum_nonneg fun _ _ =>
              le_min (h2ShellBound_nonneg h₀ hCh2 _ _ _ _ _) (h2RoughBound_nonneg hCh2 _ _ _ _)
          have hcast_ma : ((z.length - a : ℕ) : ℝ) = (z.length : ℝ) - (a : ℝ) := by
            rw [Nat.cast_sub (by omega)]
          have hcast_la : ((l - a : ℕ) : ℝ) = (l : ℝ) - (a : ℝ) := by
            rw [Nat.cast_sub (by omega)]
          have hqpow : q ^ (l - a) = (d : ℝ) ^ (-(deltaBeta d / 4) * ((l - a : ℕ) : ℝ)) := by
            show ((d : ℝ) ^ (-(deltaBeta d / 4))) ^ (l - a) = _
            rw [← Real.rpow_natCast, ← Real.rpow_mul hd0.le]
          calc _ ≤ (C_wk * Real.exp (K_wk * C_θ) *
                (d : ℝ) ^ (-((z.length - a : ℕ) : ℝ) - (3 / 8 * deltaBeta d) * ((l - a : ℕ) : ℝ))) *
                (((d : ℝ) + 1) * (d : ℝ) ^ ((l - a : ℕ) : ℝ) *
                  (C_d5 * (d : ℝ) ^ (-(l : ℝ) + ε' * ((j + (l - a) : ℕ) : ℝ)) * B)) :=
                mul_le_mul hpre hs_sum hs_nn
                  (mul_nonneg (mul_nonneg hCwk (Real.exp_pos _).le) (Real.rpow_nonneg hd0.le _))
            _ = (C_d5 * (C_wk * Real.exp (K_wk * C_θ) * ((d : ℝ) + 1)) * B) *
                ((d : ℝ) ^ (-((z.length - a : ℕ) : ℝ) - (3 / 8 * deltaBeta d) * ((l - a : ℕ) : ℝ)) *
                  (d : ℝ) ^ ((l - a : ℕ) : ℝ) *
                  (d : ℝ) ^ (-(l : ℝ) + ε' * ((j + (l - a) : ℕ) : ℝ))) := by ring
            _ = (C_d5 * (C_wk * Real.exp (K_wk * C_θ) * ((d : ℝ) + 1)) * B) *
                (d : ℝ) ^ (-((z.length - a : ℕ) : ℝ) - (3 / 8 * deltaBeta d) * ((l - a : ℕ) : ℝ) +
                  ((l - a : ℕ) : ℝ) + (-(l : ℝ) + ε' * ((j + (l - a) : ℕ) : ℝ))) := by
                rw [← Real.rpow_add hd0, ← Real.rpow_add hd0]
            _ ≤ (C_d5 * (C_wk * Real.exp (K_wk * C_θ) * ((d : ℝ) + 1)) * B) *
                (d : ℝ) ^ ((-(z.length : ℝ) + ε' * (j : ℝ)) +
                  -(deltaBeta d / 4) * ((l - a : ℕ) : ℝ)) := by
                refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hd1.le ?_)
                  (mul_nonneg (mul_nonneg hCd5 (mul_nonneg (mul_nonneg hCwk (Real.exp_pos _).le)
                    (by positivity))) hB)
                push_cast
                have hla_nn : (0 : ℝ) ≤ ((l - a : ℕ) : ℝ) := Nat.cast_nonneg _
                rw [hcast_ma]
                have hdiff : ((l - a : ℕ) : ℝ) - (l : ℝ) = -(a : ℝ) := by rw [hcast_la]; ring
                nlinarith
            _ = _ := by rw [Real.rpow_add hd0, ← hqpow]; ring
        · exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hCd5
            (mul_nonneg (mul_nonneg hCwk (Real.exp_pos _).le) (by positivity)))
            (Real.rpow_nonneg hd0.le _)) hB) (pow_nonneg hq0 _)
      calc _ ≤ ∑ l ∈ Ico (z.length + 1) (S.sup List.length + 1), ∑ a ∈ range (z.length + 1),
              (C_d5 * (C_wk * Real.exp (K_wk * C_θ) * ((d : ℝ) + 1)) *
                (d : ℝ) ^ (-(z.length : ℝ) + ε' * (j : ℝ)) * B) * q ^ (l - a) :=
            Finset.sum_le_sum fun l hl => Finset.sum_le_sum fun a ha => hterm l hl a ha
        _ = (C_d5 * (C_wk * Real.exp (K_wk * C_θ) * ((d : ℝ) + 1)) *
              (d : ℝ) ^ (-(z.length : ℝ) + ε' * (j : ℝ)) * B) *
              ∑ l ∈ Ico (z.length + 1) (S.sup List.length + 1),
                ∑ a ∈ range (z.length + 1), q ^ (l - a) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ => (Finset.mul_sum _ _ _).symm
        _ ≤ (C_d5 * (C_wk * Real.exp (K_wk * C_θ) * ((d : ℝ) + 1)) *
              (d : ℝ) ^ (-(z.length : ℝ) + ε' * (j : ℝ)) * B) * (1 - q)⁻¹ ^ 2 :=
            mul_le_mul_of_nonneg_left (double_geom_sum_le hq0 hq1 _ _)
              (mul_nonneg (mul_nonneg (mul_nonneg hCd5
                (mul_nonneg (mul_nonneg hCwk (Real.exp_pos _).le) (by positivity)))
                (Real.rpow_nonneg hd0.le _)) hB)
        _ = _ := by ring
    calc _ ≤ C_d5 * (d : ℝ) ^ (-(z.length : ℝ) + ε' * (j : ℝ)) * B +
            C_d5 * (C_wk * Real.exp (K_wk * C_θ) * ((d : ℝ) + 1) * (1 - q)⁻¹ ^ 2) *
              (d : ℝ) ^ (-(z.length : ℝ) + ε' * (j : ℝ)) * B := add_le_add hdir hret
      _ = M * (d : ℝ) ^ (-(z.length : ℝ) + ε' * (j : ℝ)) * B := by simp only [M]; ring

end Analytic

/-! ## Section 3: Slot-word, `freeS`, `occW`, branching count, and `hbField` bridge -/

section FreeSBridge

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ)

private lemma slotStep_slot (sl : Walks.SlotLabel G d) {y u : V} (h : G.Adj y u) :
    slotStep G d sl y (sl.slot y u) = u := by
  have hex : ∃ u', G.Adj y u' ∧ sl.slot y u' = sl.slot y u := ⟨u, h, rfl⟩
  unfold slotStep; rw [dif_pos hex]
  exact sl.inj (Classical.choose_spec hex).1 h (Classical.choose_spec hex).2

private lemma pword_append_singleton (sl : Walks.SlotLabel G d) {γ : List V} (hγ : γ ≠ [])
    (r u : V) :
    pword G d sl (γ ++ [u]) = pword G d sl γ ++ [sl.slot (γ.getLastD r) u] := by
  induction γ with
  | nil => exact absurd rfl hγ
  | cons a t ih =>
    cases t with
    | nil => rfl
    | cons b t' =>
      change sl.slot a b :: pword G d sl ((b :: t') ++ [u]) =
        sl.slot a b :: (pword G d sl (b :: t') ++ [sl.slot ((a :: b :: t').getLastD r) u])
      rw [ih (List.cons_ne_nil b t')]; simp

private lemma pword_length (sl : Walks.SlotLabel G d) {γ : List V} (hγ : γ ≠ []) :
    (pword G d sl γ).length = γ.length - 1 := by
  cases γ with
  | nil => exact absurd rfl hγ
  | cons a t => simp [pword, List.length_zip]

private lemma pword_dropLast (sl : Walks.SlotLabel G d) {γ : List V} (hγ : 2 ≤ γ.length) :
    pword G d sl γ.dropLast = (pword G d sl γ).dropLast := by
  have hne : γ ≠ [] := by intro h; rw [h] at hγ; simp at hγ
  have hdl : γ.dropLast ≠ [] := by
    intro h; have := congrArg List.length h; simp at this; omega
  conv_rhs => rw [← List.dropLast_append_getLast hne]
  rw [pword_append_singleton G d sl hdl (γ.getLast hne) (γ.getLast hne), List.dropLast_concat]

private lemma wlab_pword (sl : Walks.SlotLabel G d) :
    ∀ {γ : List V} {r : V}, γ.head? = some r → γ.IsChain G.Adj →
      wlab G d sl r (pword G d sl γ) = γ.getLastD r := by
  intro γ
  induction γ with
  | nil => intro _ h; simp at h
  | cons a t ih =>
    intro r hhd hch
    simp only [List.head?_cons, Option.some.injEq] at hhd; subst hhd
    cases t with
    | nil => rfl
    | cons b t' =>
      obtain ⟨hab, ht⟩ := List.isChain_cons_cons.1 hch
      change wlab G d sl (slotStep G d sl a (sl.slot a b)) (pword G d sl (b :: t')) = _
      rw [slotStep_slot G d sl hab, ih rfl ht]
      simp [List.getLast?_eq_some_getLast (List.cons_ne_nil b t')]

private lemma pword_inj (sl : Walks.SlotLabel G d) :
    ∀ {γ₁ γ₂ : List V} {r : V}, γ₁.head? = some r → γ₂.head? = some r →
      γ₁.IsChain G.Adj → γ₂.IsChain G.Adj →
      pword G d sl γ₁ = pword G d sl γ₂ → γ₁ = γ₂ := by
  intro γ₁
  induction γ₁ with
  | nil => intro _ _ h; simp at h
  | cons a t₁ ih =>
    intro γ₂ r h1 h2 hc1 hc2 hp
    simp only [List.head?_cons, Option.some.injEq] at h1; subst h1
    cases γ₂ with
    | nil => simp at h2
    | cons a₂ t₂ =>
      simp only [List.head?_cons, Option.some.injEq] at h2; subst h2
      cases t₁ with
      | nil =>
        cases t₂ with
        | nil => rfl
        | cons _ _ => simp [pword] at hp
      | cons b₁ t₁' =>
        cases t₂ with
        | nil => simp [pword] at hp
        | cons b₂ t₂' =>
          change sl.slot a₂ b₁ :: pword G d sl (b₁ :: t₁') =
            sl.slot a₂ b₂ :: pword G d sl (b₂ :: t₂') at hp
          simp only [List.cons.injEq] at hp
          obtain ⟨hab1, ht1⟩ := List.isChain_cons_cons.1 hc1
          obtain ⟨hab2, ht2⟩ := List.isChain_cons_cons.1 hc2
          have hb : b₁ = b₂ := sl.inj hab1 hab2 hp.1
          subst hb
          rw [ih rfl rfl ht1 ht2 hp.2]

private lemma mem_ipath_iff {I : Finset V} {r : V} {γ : List V} :
    γ ∈ ipath G I r ↔
      γ.head? = some r ∧ γ.Nodup ∧ γ.IsChain G.Adj ∧ ∀ y ∈ γ, y ∈ I := by
  unfold ipath; rw [mem_filter, Walks.mem_pfrom]; tauto

private lemma prefix_mem_ipath {I : Finset V} {r : V} {γ γ₀ : List V}
    (hγ : γ ∈ ipath G I r) (hpre : γ₀ <+: γ) (hne : γ₀ ≠ []) : γ₀ ∈ ipath G I r := by
  obtain ⟨hhd, hnd, hch, hall⟩ := (mem_ipath_iff G).1 hγ
  obtain ⟨s, rfl⟩ := hpre
  rw [mem_ipath_iff]
  refine ⟨?_, (List.nodup_append.1 hnd).1, (List.isChain_append.1 hch).1,
    fun y hy => hall y (List.mem_append_left s hy)⟩
  cases γ₀ with
  | nil => exact absurd rfl hne
  | cons a t => simpa using hhd

private lemma mem_freeS_iff (sl : Walks.SlotLabel G d) (lam : V → ℝ) (I : Finset V) (r : V)
    (σ : V → Bool) (z : Wd d) :
    z ∈ freeS G d sl lam I r σ ↔
      ∃ γ ∈ ipath G I r, (0 < lam (γ.getLastD r) ∧
        ∀ y, G.Adj (γ.getLastD r) y → y ∉ I → σ y = false) ∧ pword G d sl γ = z := by
  simp [freeS, and_assoc]

/-- Noninitial branching bound for `P_w = (ipath G I r).image (pword G d sl)`. -/
private lemma ipath_pword_branch (hdeg : ∀ v, G.degree v ≤ d + 1) (sl : Walks.SlotLabel G d)
    (I : Finset V) (r : V) {v : Wd d} (hv : v ≠ []) :
    (univ.filter (fun i : Fin (d + 1) => v ++ [i] ∈ (ipath G I r).image (pword G d sl))).card ≤
      d := by
  set Pw := (ipath G I r).image (pword G d sl) with hPw
  set T := univ.filter (fun i : Fin (d + 1) => v ++ [i] ∈ Pw) with hT
  rcases T.eq_empty_or_nonempty with hemp | ⟨i₀, hi₀⟩
  · rw [hemp]; simp
  · obtain ⟨γ₀, hγ₀, hp₀⟩ := mem_image.1 (mem_filter.1 hi₀).2
    have hγ₀ne : γ₀ ≠ [] := Walks.ne_nil_of_head ((mem_ipath_iff G).1 hγ₀).1
    have hvpos : 1 ≤ v.length := List.length_pos_of_ne_nil hv
    have hγ₀len : 3 ≤ γ₀.length := by
      have h1 := pword_length G d sl hγ₀ne
      have h2 := congrArg List.length hp₀; simp at h2; omega
    set γp := γ₀.dropLast with hγp
    have hγplen : 2 ≤ γp.length := by simp [hγp]; omega
    have hγpne : γp ≠ [] := by intro h; rw [h] at hγplen; simp at hγplen
    have hγpmem : γp ∈ ipath G I r := prefix_mem_ipath G hγ₀ (List.dropLast_prefix γ₀) hγpne
    have hγpword : pword G d sl γp = v := by
      rw [hγp, pword_dropLast G d sl (by omega), hp₀, List.dropLast_concat]
    have hppne : γp.dropLast ≠ [] := by
      intro h; have := congrArg List.length h; simp at this; omega
    set u := γp.getLastD r with hu
    set p := γp.dropLast.getLastD r with hp
    have hp_mem_γp : p ∈ γp :=
      (List.dropLast_prefix γp).subset (List.mem_of_getLast? ((Walks.getLastD_eq_iff hppne).1 rfl))
    have hp_adj : G.Adj u p := by
      have hch := ((mem_ipath_iff G).1 hγpmem).2.2.1
      rw [← List.dropLast_append_getLast hγpne, List.isChain_append] at hch
      have hlast2 : γp.getLast hγpne = u :=
        Option.some.inj ((List.getLast?_eq_some_getLast hγpne).symm.trans
          ((Walks.getLastD_eq_iff hγpne).1 rfl))
      rw [← hlast2]
      exact (hch.2.2 p ((Walks.getLastD_eq_iff hppne).1 rfl) (γp.getLast hγpne) rfl).symm
    have hp_nbr : p ∈ G.neighborFinset u := (SimpleGraph.mem_neighborFinset G u p).2 hp_adj
    have hsub : T ⊆ ((G.neighborFinset u).erase p).image (fun w => sl.slot u w) := by
      intro i hi
      obtain ⟨γ, hγ, hpγ⟩ := mem_image.1 (mem_filter.1 hi).2
      have hγne : γ ≠ [] := Walks.ne_nil_of_head ((mem_ipath_iff G).1 hγ).1
      have hγlen : 3 ≤ γ.length := by
        have h1 := pword_length G d sl hγne
        have h2 := congrArg List.length hpγ; simp at h2; omega
      have hdlne : γ.dropLast ≠ [] := by
        intro h; have := congrArg List.length h; simp at this; omega
      have hdlmem : γ.dropLast ∈ ipath G I r := prefix_mem_ipath G hγ (List.dropLast_prefix γ) hdlne
      have hdlword : pword G d sl γ.dropLast = v := by
        rw [pword_dropLast G d sl (by omega), hpγ, List.dropLast_concat]
      have hdleq : γ.dropLast = γp :=
        pword_inj G d sl ((mem_ipath_iff G).1 hdlmem).1 ((mem_ipath_iff G).1 hγpmem).1
          ((mem_ipath_iff G).1 hdlmem).2.2.1 ((mem_ipath_iff G).1 hγpmem).2.2.1
          (hdlword.trans hγpword.symm)
      set w := γ.getLast hγne with hw
      have hγeq : γ = γp ++ [w] := by rw [← hdleq, List.dropLast_append_getLast hγne]
      have hadj_uw : G.Adj u w := by
        have hch := ((mem_ipath_iff G).1 hγ).2.2.1
        rw [hγeq, List.isChain_append] at hch
        exact hch.2.2 u ((Walks.getLastD_eq_iff hγpne).1 rfl) w rfl
      have hw_notin : w ∉ γp := by
        have hnd := ((mem_ipath_iff G).1 hγ).2.1
        rw [hγeq, List.nodup_append] at hnd
        intro h; exact hnd.2.2 w h w (List.mem_singleton_self w) rfl
      have hw_ne_p : w ≠ p := fun h => hw_notin (h ▸ hp_mem_γp)
      have hslot : sl.slot u w = i := by
        have hpw := pword_append_singleton G d sl hγpne r w
        rw [← hγeq, hpγ, hγpword] at hpw
        rw [hu]; simpa using hpw.symm
      exact mem_image.2 ⟨w, mem_erase.2 ⟨hw_ne_p, (SimpleGraph.mem_neighborFinset G u w).2 hadj_uw⟩,
        hslot⟩
    calc T.card ≤ (((G.neighborFinset u).erase p).image (fun w => sl.slot u w)).card :=
          card_le_card hsub
      _ ≤ ((G.neighborFinset u).erase p).card := card_image_le
      _ = (G.neighborFinset u).card - 1 := card_erase_of_mem hp_nbr
      _ = G.degree u - 1 := by rw [SimpleGraph.card_neighborFinset_eq_degree]
      _ ≤ d := by have := hdeg u; omega

/-- `freeS` is always a `HeatTree` (from `hdeg` and `LamOK`, without requiring `TreeReg`). -/
private lemma freeS_heatTree (hdeg : ∀ v, G.degree v ≤ d + 1) {lamLo : ℝ} {lam : V → ℝ}
    (hlam : SCCutsPre.LamOK d lamLo lam) (sl : Walks.SlotLabel G d) (I : Finset V) (r : V)
    (σ : V → Bool) :
    HeatTree d lamLo (freeS G d sl lam I r σ) (fun z => lam (wlab G d sl r z)) where
  card_le := by simp
  branch v hv := by
    refine le_trans (card_le_card fun i hi => ?_) (ipath_pword_branch G d hdeg sl I r hv)
    simp only [mem_filter, mem_univ, true_and, mem_image] at hi ⊢
    obtain ⟨γ, hγ, _, hp⟩ := (mem_freeS_iff G d sl lam I r σ _).1 hi
    exact ⟨γ, hγ, hp⟩
  lam_lo z hz := by
    obtain ⟨γ, hγ, ⟨hpos, _⟩, rfl⟩ := (mem_freeS_iff G d sl lam I r σ z).1 hz
    rw [wlab_pword G d sl ((mem_ipath_iff G).1 hγ).1 ((mem_ipath_iff G).1 hγ).2.2.1]
    rcases hlam (γ.getLastD r) with h0 | hok
    · exact absurd h0 hpos.ne'
    · exact hok.1
  lam_hi z hz := by
    obtain ⟨γ, hγ, ⟨hpos, _⟩, rfl⟩ := (mem_freeS_iff G d sl lam I r σ z).1 hz
    rw [wlab_pword G d sl ((mem_ipath_iff G).1 hγ).1 ((mem_ipath_iff G).1 hγ).2.2.1]
    rcases hlam (γ.getLastD r) with h0 | hok
    · exact absurd h0 hpos.ne'
    · exact hok.2

/-- `occW` is an independent subset of `freeS` in `treeG` whenever `0 < hcMu G lam σ`. -/
private lemma occW_indep (sl : Walks.SlotLabel G d) {lam : V → ℝ} (I : Finset V) (r : V)
    {σ : V → Bool} (hσ : 0 < SCProb.hcMu G lam σ) :
    occW G d sl lam I r σ ∈ indepSets (treeG (Fin (d + 1))) (freeS G d sl lam I r σ) := by
  have hindG : IsIndep G (SCProb.occSet σ) := by
    by_contra hnot
    have hw : SCProb.hcWeight G lam σ = 0 := by unfold SCProb.hcWeight; rw [if_neg hnot]
    have hmu : SCProb.hcMu G lam σ = 0 := by unfold SCProb.hcMu; rw [hw, zero_div]
    linarith
  have hadj_tree : ∀ z₁ z₂ : Wd d, z₁ ∈ freeS G d sl lam I r σ → z₂ ∈ freeS G d sl lam I r σ →
      (∃ i, z₂ = z₁ ++ [i]) → G.Adj (wlab G d sl r z₁) (wlab G d sl r z₂) := by
    rintro z₁ z₂ _ hz₂ ⟨i, rfl⟩
    obtain ⟨γ₂, hγ₂, _, hp₂⟩ := (mem_freeS_iff G d sl lam I r σ _).1 hz₂
    have hγ₂ne : γ₂ ≠ [] := Walks.ne_nil_of_head ((mem_ipath_iff G).1 hγ₂).1
    have hγ₂len : 2 ≤ γ₂.length := by
      have h1 := pword_length G d sl hγ₂ne
      have h2 := congrArg List.length hp₂; simp at h2; omega
    have hdlne : γ₂.dropLast ≠ [] := by
      intro h; have := congrArg List.length h; simp at this; omega
    have hdlmem : γ₂.dropLast ∈ ipath G I r :=
      prefix_mem_ipath G hγ₂ (List.dropLast_prefix γ₂) hdlne
    have hdlw : pword G d sl γ₂.dropLast = z₁ := by
      rw [pword_dropLast G d sl hγ₂len, hp₂, List.dropLast_concat]
    rw [← hp₂, ← hdlw,
      wlab_pword G d sl ((mem_ipath_iff G).1 hdlmem).1 ((mem_ipath_iff G).1 hdlmem).2.2.1,
      wlab_pword G d sl ((mem_ipath_iff G).1 hγ₂).1 ((mem_ipath_iff G).1 hγ₂).2.2.1]
    have hch := ((mem_ipath_iff G).1 hγ₂).2.2.1
    rw [← List.dropLast_append_getLast hγ₂ne, List.isChain_append] at hch
    have hlast2 : γ₂.getLast hγ₂ne = γ₂.getLastD r :=
      Option.some.inj ((List.getLast?_eq_some_getLast hγ₂ne).symm.trans
        ((Walks.getLastD_eq_iff hγ₂ne).1 rfl))
    rw [← hlast2]
    exact hch.2.2 (γ₂.dropLast.getLastD r) ((Walks.getLastD_eq_iff hdlne).1 rfl)
      (γ₂.getLast hγ₂ne) rfl
  rw [mem_indepSets_iff]
  refine ⟨Finset.filter_subset _ _, fun z₁ hz₁ z₂ hz₂ hadj => ?_⟩
  have h1 := mem_filter.1 hz₁
  have h2 := mem_filter.1 hz₂
  have hg : G.Adj (wlab G d sl r z₁) (wlab G d sl r z₂) := by
    rcases hadj with h | h
    · exact hadj_tree z₁ z₂ h1.1 h2.1 h
    · exact (hadj_tree z₂ z₁ h2.1 h1.1 h).symm
  exact hindG (wlab G d sl r z₁) (by simp [SCProb.occSet, h1.2])
    (wlab G d sl r z₂) (by simp [SCProb.occSet, h2.2]) hg

private lemma obsW_norm_le (sl : Walks.SlotLabel G d) (r : V) (a0 : ℝ) (wv : V → ℝ)
    (hw_le : |a0| + ∑ y, |wv y| ≤ 1) :
    |a0| + ∑ i, |obsW G d sl r wv i| ≤ 1 := by
  have h1 : ∑ i : Fin (d + 1), |obsW G d sl r wv i| ≤ ∑ y ∈ G.neighborFinset r, |wv y| := by
    calc ∑ i, |obsW G d sl r wv i|
        ≤ ∑ i, ∑ y ∈ (G.neighborFinset r).filter (fun y => sl.slot r y = i), |wv y| :=
          sum_le_sum fun i _ => abs_sum_le_sum_abs _ _
      _ = ∑ y ∈ G.neighborFinset r, |wv y| :=
          Finset.sum_fiberwise (G.neighborFinset r) (fun y => sl.slot r y) (fun y => |wv y|)
  have h2 : ∑ y ∈ G.neighborFinset r, |wv y| ≤ ∑ y, |wv y| :=
    sum_le_univ_sum_of_nonneg fun y => abs_nonneg _
  linarith

/-- Branching count for level-`l` words in `trunc1 (freeS ...)` sharing a prefix `p`. -/
private lemma freeS_level_prefix_card_le (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1)
    (sl : Walks.SlotLabel G d) (lam : V → ℝ) (I : Finset V) (r : V) (σ : V → Bool)
    {p : Wd d} {l : ℕ} (hpl : p.length ≤ l) :
    ((level (trunc1 (freeS G d sl lam I r σ) l (lev (l + 1) (occW G d sl lam I r σ))) l).filter
      (fun s => p <+: s)).card ≤ (d + 1) * d ^ (l - p.length) := by
  set Pw := (ipath G I r).image (pword G d sl) with hPw
  have hPw_drop : ∀ w ∈ Pw, w ≠ [] → w.dropLast ∈ Pw := by
    intro w hw hne
    obtain ⟨γ, hγ, rfl⟩ := mem_image.1 hw
    have hγne : γ ≠ [] := Walks.ne_nil_of_head ((mem_ipath_iff G).1 hγ).1
    have hγlen : 2 ≤ γ.length := by
      have h1 := pword_length G d sl hγne
      have h2 := List.length_pos_of_ne_nil hne; omega
    have hdlne : γ.dropLast ≠ [] := by
      intro h; have := congrArg List.length h; simp at this; omega
    exact mem_image.2 ⟨γ.dropLast, prefix_mem_ipath G hγ (List.dropLast_prefix γ) hdlne,
      pword_dropLast G d sl hγlen⟩
  have hne_bound : ∀ (p0 : Wd d), p0 ≠ [] → ∀ k : ℕ,
      (Pw.filter (fun s => s.length = p0.length + k ∧ p0 <+: s)).card ≤ d ^ k := by
    intro p0 hp0 k
    induction k with
    | zero =>
      have hsub : Pw.filter (fun s => s.length = p0.length + 0 ∧ p0 <+: s) ⊆ {p0} := by
        intro s hs
        obtain ⟨_, hlen, hpre⟩ := mem_filter.1 hs
        obtain ⟨t, rfl⟩ := hpre
        have ht : t = [] := by
          have := hlen; simp at this; exact this
        simp [ht]
      exact (card_le_card hsub).trans (by simp)
    | succ k ih =>
      set Sk := Pw.filter (fun s => s.length = p0.length + k ∧ p0 <+: s) with hSk
      set Sk1 := Pw.filter (fun s => s.length = p0.length + (k + 1) ∧ p0 <+: s) with hSk1
      have hsub : Sk1 ⊆ Sk.biUnion (fun v =>
          (univ.filter (fun i : Fin (d + 1) => v ++ [i] ∈ Pw)).image (fun i => v ++ [i])) := by
        intro s hs
        obtain ⟨hsP, hlen, hpre⟩ := mem_filter.1 hs
        have hsne : s ≠ [] := by intro h; simp [h] at hlen
        have hdlP : s.dropLast ∈ Pw := hPw_drop s hsP hsne
        have hdl_len : s.dropLast.length = p0.length + k := by simp [hlen]
        have hdl_pre : p0 <+: s.dropLast := by
          obtain ⟨t, rfl⟩ := hpre
          have htne : t ≠ [] := by intro h; simp [h] at hlen
          rw [List.dropLast_append_of_ne_nil htne]
          exact List.prefix_append _ _
        refine mem_biUnion.2 ⟨s.dropLast, mem_filter.2 ⟨hdlP, hdl_len, hdl_pre⟩, ?_⟩
        refine mem_image.2 ⟨s.getLast hsne, mem_filter.2 ⟨mem_univ _, ?_⟩,
          List.dropLast_append_getLast hsne⟩
        rwa [List.dropLast_append_getLast hsne]
      calc Sk1.card
          ≤ (Sk.biUnion (fun v => (univ.filter (fun i => v ++ [i] ∈ Pw)).image
              (fun i => v ++ [i]))).card := card_le_card hsub
        _ ≤ ∑ v ∈ Sk, ((univ.filter (fun i => v ++ [i] ∈ Pw)).image (fun i => v ++ [i])).card :=
            card_biUnion_le
        _ ≤ ∑ _v ∈ Sk, d := Finset.sum_le_sum fun v hv => by
            have hvne : v ≠ [] := by
              have hlen := (mem_filter.1 hv).2.1
              have hp0pos := List.length_pos_of_ne_nil hp0
              intro h; simp [h] at hlen; omega
            exact card_image_le.trans (ipath_pword_branch G d hdeg sl I r hvne)
        _ = Sk.card * d := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ d ^ k * d := Nat.mul_le_mul_right d ih
        _ = d ^ (k + 1) := by rw [pow_succ]
  have hsub_all : (level (trunc1 (freeS G d sl lam I r σ) l
      (lev (l + 1) (occW G d sl lam I r σ))) l).filter (fun s => p <+: s) ⊆
      Pw.filter (fun s => s.length = p.length + (l - p.length) ∧ p <+: s) := by
    intro s hs
    simp only [level, trunc1, mem_filter] at hs
    refine mem_filter.2 ⟨?_, by omega, hs.2⟩
    obtain ⟨γ, hγ, _, hp⟩ := (mem_freeS_iff G d sl lam I r σ s).1 hs.1.1.1.1
    exact mem_image.2 ⟨γ, hγ, hp⟩
  refine (card_le_card hsub_all).trans ?_
  by_cases hp : p = []
  · subst hp
    cases hkl : l with
    | zero =>
      have hsub0 : Pw.filter (fun s => s.length = ([] : Wd d).length + (0 - ([] : Wd d).length) ∧
          ([] : Wd d) <+: s) ⊆ {[]} := by
        intro s hs; have hlen := (mem_filter.1 hs).2.1; simp at hlen; simp [hlen]
      exact (card_le_card hsub0).trans (by simp)
    | succ k =>
      have hsub1 : Pw.filter (fun s => s.length = ([] : Wd d).length + (k + 1 - ([] : Wd d).length) ∧
          ([] : Wd d) <+: s) ⊆
          (univ : Finset (Fin (d + 1))).biUnion (fun i =>
            Pw.filter (fun s => s.length = [i].length + k ∧ [i] <+: s)) := by
        intro s hs
        obtain ⟨hsP, hlen, _⟩ := mem_filter.1 hs
        cases s with
        | nil => simp at hlen
        | cons a rest =>
          refine mem_biUnion.2 ⟨a, mem_univ _, mem_filter.2 ⟨hsP, ?_, by simp⟩⟩
          simp at hlen ⊢; omega
      calc _ ≤ ((univ : Finset (Fin (d + 1))).biUnion (fun i =>
              Pw.filter (fun s => s.length = [i].length + k ∧ [i] <+: s))).card := card_le_card hsub1
        _ ≤ ∑ i : Fin (d + 1), (Pw.filter (fun s => s.length = [i].length + k ∧ [i] <+: s)).card :=
            card_biUnion_le
        _ ≤ ∑ _i : Fin (d + 1), d ^ k := Finset.sum_le_sum fun i _ => hne_bound [i] (by simp) k
        _ = (d + 1) * d ^ k := by simp
        _ ≤ (d + 1) * d ^ (k + 1 - ([] : Wd d).length) :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hd (by simp))
  · calc (Pw.filter (fun s => s.length = p.length + (l - p.length) ∧ p <+: s)).card
        ≤ d ^ (l - p.length) := hne_bound p hp (l - p.length)
      _ ≤ (d + 1) * d ^ (l - p.length) := Nat.le_mul_of_pos_left _ (Nat.succ_pos d)

/-- Pointwise bound on `|hbField … ζ|` from `WeakRetTreeFor` and `ipath` uniqueness. -/
private lemma abs_hbField_le_of_uniq (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1)
    {lamLo : ℝ} {h₀ L : ℕ} {C_h2 K_h2 K_wk ε_wk C_wk : ℝ}
    (hCh2 : 0 ≤ C_h2) (hKh2 : 0 ≤ K_h2) (hCwk : 0 ≤ C_wk)
    {P : HBProv d} (hW : WeakRetTreeFor d lamLo h₀ C_h2 K_h2 K_wk ε_wk L C_wk P)
    (sl : Walks.SlotLabel G d) {lam : V → ℝ} (hlam : SCCutsPre.LamOK d lamLo lam)
    {I : Finset V} {r : V}
    (huniq : ∀ γ₁ ∈ ipath G I r, ∀ γ₂ ∈ ipath G I r, γ₁.getLastD r = γ₂.getLastD r → γ₁ = γ₂)
    {a0 : ℝ} {wv : V → ℝ} (ha0w : |a0| + ∑ y, |wv y| ≤ 1)
    {σ : V → Bool} (hσ : 0 < SCProb.hcMu G lam σ) {ζ : V} {Bnd : ℝ} (hBnd : 0 ≤ Bnd)
    (hbound : ∀ z ∈ freeS G d sl lam I r σ, wlab G d sl r z = ζ →
      rootWeakBound d h₀ C_h2 K_h2 K_wk ε_wk L C_wk
        (freeS G d sl lam I r σ) (fun z' => lam (wlab G d sl r z'))
        (occW G d sl lam I r σ) z ≤ Bnd) :
    |hbField G d sl P lam I r a0 wv σ ζ| ≤ ((d : ℝ) + 1) * Bnd := by
  set S := freeS G d sl lam I r σ with hS
  set F := S.filter (fun z => wlab G d sl r z = ζ) with hF
  rcases F.eq_empty_or_nonempty with hemp | ⟨z, hzF⟩
  · unfold hbField; rw [← hS, ← hF, hemp, Finset.sum_empty, abs_zero]
    exact mul_nonneg (by positivity) hBnd
  · have hsub : F = {z} := by
      ext z'
      simp only [mem_singleton]
      constructor
      · intro hz'
        obtain ⟨hz'S, heq'⟩ := mem_filter.1 hz'
        obtain ⟨hzS, heq⟩ := mem_filter.1 hzF
        obtain ⟨γ', hγ', _, rfl⟩ := (mem_freeS_iff G d sl lam I r σ z').1 hz'S
        obtain ⟨γ, hγ, _, rfl⟩ := (mem_freeS_iff G d sl lam I r σ z).1 hzS
        rw [wlab_pword G d sl ((mem_ipath_iff G).1 hγ').1 ((mem_ipath_iff G).1 hγ').2.2.1] at heq'
        rw [wlab_pword G d sl ((mem_ipath_iff G).1 hγ).1 ((mem_ipath_iff G).1 hγ).2.2.1] at heq
        rw [huniq γ' hγ' γ hγ (heq'.trans heq.symm)]
      · rintro rfl; exact hzF
    unfold hbField
    rw [← hS, ← hF, hsub, Finset.sum_singleton]
    obtain ⟨hzS, hzl⟩ := mem_filter.1 hzF
    have hHT := freeS_heatTree G d hdeg hlam sl I r σ
    have hobs := obsW_norm_le G d sl r a0 wv ha0w
    have hIocc := occW_indep G d sl I r hσ
    have hP := hW S (fun z' => lam (wlab G d sl r z')) hHT a0 (obsW G d sl r wv) hobs
      ⟨occW G d sl lam I r σ, hIocc⟩ z hzS
    have hrw_le : rootWeakBound d h₀ C_h2 K_h2 K_wk ε_wk L C_wk S
        (fun z' => lam (wlab G d sl r z')) (occW G d sl lam I r σ) z ≤ Bnd :=
      hbound z hzS hzl
    have hrw0 : 0 ≤ rootWeakBound d h₀ C_h2 K_h2 K_wk ε_wk L C_wk S
        (fun z' => lam (wlab G d sl r z')) (occW G d sl lam I r σ) z :=
      rootWeakBound_nonneg hd h₀ hCh2 hCwk L S _ _ z
    cases hz_eq : z with
    | nil =>
      rw [hz_eq] at hP hrw_le hrw0
      have h1 : (1 : ℝ) ≤ (d : ℝ) + 1 := by linarith [show (0 : ℝ) ≤ d from Nat.cast_nonneg d]
      nlinarith
    | cons c z' =>
      rw [hz_eq] at hP hzS hrw_le hrw0
      have hsh := rootWeakBound_shift_le hd h₀ (K_wk := K_wk) (ε_wk := ε_wk) hCh2 hKh2 hCwk L S
        (fun z' => lam (wlab G d sl r z')) (occW G d sl lam I r σ) c z' hzS
      have hsh' : rootWeakBound d h₀ C_h2 K_h2 K_wk ε_wk L C_wk (shiftS S [c])
          (shiftL (fun z' => lam (wlab G d sl r z')) [c])
          (((occW G d sl lam I r σ).filter (fun γ => [c] <+: γ)).image (fun γ => γ.drop 1)) z' ≤
          (d : ℝ) * rootWeakBound d h₀ C_h2 K_h2 K_wk ε_wk L C_wk S
            (fun z' => lam (wlab G d sl r z')) (occW G d sl lam I r σ) (c :: z') := hsh
      nlinarith

end FreeSBridge

/-! ## Section 4: Batch-tree geometry (`bInt`, `I_w`, `finInt`) -/

section BatchGeom

/-! ### Batch partition arithmetic -/

private def BatChain : ℕ → ℕ → List Bat → Prop
  | a, b, [] => a = b
  | a, b, B :: rest => B.start = a ∧ 1 ≤ B.len ∧ BatChain (a + B.len) b rest

private lemma batChain_append {a b c : ℕ} {L₁ L₂ : List Bat}
    (h₁ : BatChain a b L₁) (h₂ : BatChain b c L₂) : BatChain a c (L₁ ++ L₂) := by
  induction L₁ generalizing a with
  | nil => simpa [BatChain] using h₁ ▸ h₂
  | cons B rest ih => exact ⟨h₁.1, h₁.2.1, ih h₁.2.2⟩

private lemma batChain_get_len_pos {a b : ℕ} {L : List Bat} (h : BatChain a b L)
    (dB : Bat) {k : ℕ} (hk : k < L.length) : 1 ≤ (L.getD k dB).len := by
  induction L generalizing a k with
  | nil => simp at hk
  | cons B rest ih =>
    cases k with
    | zero => simpa using h.2.1
    | succ k' => exact ih h.2.2 (by simpa using hk)

private lemma batChain_get_start_zero {a b : ℕ} {L : List Bat} (h : BatChain a b L)
    (dB : Bat) (hpos : 0 < L.length) : (L.getD 0 dB).start = a := by
  cases L with
  | nil => simp at hpos
  | cons B rest => simpa using h.1

private lemma batChain_get_start_succ {a b : ℕ} {L : List Bat} (h : BatChain a b L)
    (dB : Bat) {k : ℕ} (hk : k + 1 < L.length) :
    (L.getD k dB).start + (L.getD k dB).len = (L.getD (k + 1) dB).start := by
  induction L generalizing a k with
  | nil => simp at hk
  | cons B rest ih =>
    cases k with
    | zero =>
      cases rest with
      | nil => simp at hk
      | cons B' rest' => simpa [h.1] using h.2.2.1.symm
    | succ k' => exact ih h.2.2 (by simpa using hk)

private lemma batChain_get_start_le {a b : ℕ} {L : List Bat} (h : BatChain a b L)
    (dB : Bat) {k₁ k₂ : ℕ} (h12 : k₁ ≤ k₂) (hk₂ : k₂ < L.length) :
    (L.getD k₁ dB).start ≤ (L.getD k₂ dB).start := by
  induction k₂ with
  | zero =>
    have : k₁ = 0 := by omega
    subst this; exact le_rfl
  | succ m ih =>
    rcases eq_or_lt_of_le h12 with rfl | hlt
    · exact le_rfl
    · have := ih (by omega) (by omega)
      have := batChain_get_start_succ h dB hk₂
      omega

private lemma blkStart_zero {K NB : ℕ} (θ : RPar K NB) : blkStart θ 0 = 0 := by
  simp [blkStart]

private lemma blkStart_succ {K NB : ℕ} (θ : RPar K NB) (h : Fin K) :
    blkStart θ (h.1 + 1) = blkStart θ h.1 + θ.1 h := by
  unfold blkStart
  have e : ∀ h' : Fin K,
      (if h'.1 < h.1 + 1 then θ.1 h' else 0) =
        (if h'.1 < h.1 then θ.1 h' else 0) + (if h' = h then θ.1 h' else 0) := by
    intro h'
    by_cases h1 : h'.1 < h.1
    · have hne : h' ≠ h := fun he => by subst he; omega
      have h2 : h'.1 < h.1 + 1 := by omega
      simp [h1, h2, hne]
    · by_cases h2 : h' = h
      · subst h2; simp
      · have h3 : ¬ h'.1 < h.1 + 1 := by
          have : h'.1 ≠ h.1 := fun he => h2 (Fin.ext he)
          omega
        simp [h1, h2, h3]
  calc ∑ h' : Fin K, (if h'.1 < h.1 + 1 then θ.1 h' else 0)
      = ∑ h' : Fin K, ((if h'.1 < h.1 then θ.1 h' else 0) + (if h' = h then θ.1 h' else 0)) :=
        Finset.sum_congr rfl fun h' _ => e h'
    _ = ∑ h' : Fin K, (if h'.1 < h.1 then θ.1 h' else 0) +
          ∑ h' : Fin K, (if h' = h then θ.1 h' else 0) := Finset.sum_add_distrib
    _ = _ := by simp

private lemma batChain_range_aux {K NB : ℕ} (R : ℕ) (hR : 1 ≤ R) (θ : RPar K NB) (h : Fin K) :
    ∀ (n b0 rem : ℕ), rem = θ.1 h - b0 * R → n = nbIn R rem →
      BatChain (blkStart θ h + b0 * R) (blkStart θ h + b0 * R + rem)
        ((List.range n).map (fun j =>
          ⟨h, blkStart θ h + (b0 + j) * R, min R (θ.1 h - (b0 + j) * R),
            depAt θ R h (b0 + j), decide (b0 + j + 1 = nbIn R (θ.1 h))⟩))
  | 0, b0, rem, hrem, hn => by
    have hrem0 : rem = 0 := by
      by_contra hne
      have : 1 ≤ nbIn R rem := by unfold nbIn; exact Nat.div_pos (by omega) (by omega)
      omega
    simp [BatChain, hrem0]
  | n' + 1, b0, rem, hrem, hn => by
    have hrem_pos : 1 ≤ rem := by
      by_contra hle
      have h0 : rem = 0 := by omega
      have : nbIn R rem = 0 := by unfold nbIn; rw [h0]; exact Nat.div_eq_of_lt (by omega)
      omega
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    refine ⟨by simp, by simpa [← hrem] using le_min hR hrem_pos, ?_⟩
    by_cases hle : rem ≤ R
    · have hn0 : n' = 0 := by
        have h1 : nbIn R rem = 1 := by
          unfold nbIn
          have hdecomp : rem + R - 1 = R * 1 + (rem - 1) := by omega
          rw [hdecomp, Nat.mul_add_div (by omega : 0 < R), Nat.div_eq_of_lt (by omega)]
        omega
      subst hn0
      have hmin : min R (θ.1 h - b0 * R) = rem := by rw [← hrem]; exact min_eq_right hle
      simp [BatChain, hmin]
    · have hmin : min R (θ.1 h - (b0 + 0) * R) = R := by
        simpa [← hrem] using min_eq_left (by omega : R ≤ rem)
      have hrem' : rem - R = θ.1 h - (b0 + 1) * R := by
        rw [Nat.add_mul, one_mul, ← Nat.sub_sub, ← hrem]
      have hn' : n' = nbIn R (rem - R) := by
        have hdiv : nbIn R rem = nbIn R (rem - R) + 1 := by
          unfold nbIn
          have e : rem + R - 1 = (rem - R + R - 1) + R := by omega
          rw [e, Nat.add_div_right _ (by omega : 0 < R)]
        omega
      have hrec := batChain_range_aux R hR θ h n' (b0 + 1) (rem - R) hrem' hn'
      have hs1 : blkStart θ h + b0 * R + min R (θ.1 h - (b0 + 0) * R) =
          blkStart θ h + (b0 + 1) * R := by rw [hmin]; ring
      have hs2 : blkStart θ h + (b0 + 1) * R + (rem - R) =
          blkStart θ h + b0 * R + rem := by omega
      rw [hs1, ← hs2]
      convert hrec using 2
      funext j; dsimp; rw [show b0 + j.succ = b0 + 1 + j by omega]

private lemma batChain_batches {K NB : ℕ} (R : ℕ) (hR : 1 ≤ R) (θ : RPar K NB) :
    BatChain 0 (totLen θ) (batches R θ) := by
  have htake : ∀ m ≤ K, BatChain 0 (blkStart θ m)
      (((List.finRange K).take m).flatMap (fun h => (List.range (nbIn R (θ.1 h))).map (fun b =>
        ⟨h, blkStart θ h + b * R, min R (θ.1 h - b * R), depAt θ R h b,
          decide (b + 1 = nbIn R (θ.1 h))⟩))) := by
    intro m hm
    induction m with
    | zero => simp [BatChain, blkStart_zero]
    | succ m ih =>
      have hmK : m < K := by omega
      have htake_eq : (List.finRange K).take (m + 1) =
          (List.finRange K).take m ++ [⟨m, hmK⟩] := by
        rw [List.take_succ_eq_append_getElem (by simpa using hmK)]; simp
      rw [htake_eq, List.flatMap_append, List.flatMap_singleton]
      refine batChain_append (ih (by omega)) ?_
      have hb := batChain_range_aux R hR θ ⟨m, hmK⟩ (nbIn R (θ.1 ⟨m, hmK⟩)) 0 (θ.1 ⟨m, hmK⟩)
        (by simp) rfl
      rw [blkStart_succ θ ⟨m, hmK⟩]; simpa using hb
  have hK := htake K le_rfl
  rwa [List.take_of_length_le (by simp), ← totLen] at hK

private lemma batAt_bounds {c0 : ℝ} {K R : ℕ} (hR : 1 ≤ R) {θ : RPar K (nbMax c0)}
    (hθ : θ ∈ parSet c0 K R) {k : ℕ} (hk : k < nBat R θ) :
    1 ≤ (batAt R θ k).len ∧ (batAt R θ k).len ≤ R ∧
      2 * R ≤ (batAt R θ k).dep ∧ (batAt R θ k).dep ≤ 3 * R := by
  have hbc := batChain_batches R hR θ
  have hpos : 1 ≤ (batAt R θ k).len := batChain_get_len_pos hbc _ hk
  have hmem : batAt R θ k ∈ batches R θ := by
    unfold batAt nBat at *
    rw [List.getD_eq_getElem _ _ hk]
    exact List.getElem_mem hk
  simp only [batches, List.mem_flatMap, List.mem_map, List.mem_range] at hmem
  obtain ⟨h, _, b, _, hB⟩ := hmem
  rw [← hB]
  refine ⟨by rw [hB]; exact hpos, min_le_left _ _, ?_⟩
  unfold depAt
  split_ifs with hb
  · simp only [parSet, mem_product, Fintype.mem_piFinset, depSet, mem_Icc] at hθ
    exact hθ.2 h ⟨b, hb⟩
  · dsimp; omega

private lemma batAt_start_zero {K NB : ℕ} (R : ℕ) (hR : 1 ≤ R) (θ : RPar K NB)
    (hpos : 0 < nBat R θ) : (batAt R θ 0).start = 0 :=
  batChain_get_start_zero (batChain_batches R hR θ) _ hpos

private lemma batAt_start_succ {K NB : ℕ} (R : ℕ) (hR : 1 ≤ R) (θ : RPar K NB)
    {k : ℕ} (hk : k + 1 < nBat R θ) :
    (batAt R θ k).start + (batAt R θ k).len = (batAt R θ (k + 1)).start :=
  batChain_get_start_succ (batChain_batches R hR θ) _ hk

private lemma batAt_start_le {K NB : ℕ} (R : ℕ) (hR : 1 ≤ R) (θ : RPar K NB)
    {k₁ k₂ : ℕ} (h12 : k₁ ≤ k₂) (hk₂ : k₂ < nBat R θ) :
    (batAt R θ k₁).start ≤ (batAt R θ k₂).start :=
  batChain_get_start_le (batChain_batches R hR θ) _ h12 hk₂

/-! ### Forward-path and tree-region lemmas -/

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

private lemma getLastD_eq_getElem {l : List V} {dv : V} (hl : l ≠ []) :
    l.getLastD dv = l[l.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hl) Nat.one_pos) := by
  rw [Walks.getLastD_eq_iff hl, List.getLast?_eq_some_getLast hl, List.getLast_eq_getElem]

private lemma isChain_adj_getElem {l : List V} (h : l.IsChain G.Adj) {i : ℕ}
    (hi : i + 1 < l.length) : G.Adj (l[i]'(by omega)) (l[i + 1]'hi) := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a t ih =>
    cases t with
    | nil => simp at hi
    | cons b t' =>
      obtain ⟨hab, ht⟩ := List.isChain_cons_cons.1 h
      cases i with
      | zero => simpa using hab
      | succ i' => exact ih ht (by simpa using hi)

private lemma isChain_take {l : List V} (n : ℕ) (h : l.IsChain G.Adj) :
    (l.take n).IsChain G.Adj := by
  have heq : l.take n ++ l.drop n = l := List.take_append_drop n l
  rw [← heq] at h
  exact (List.isChain_append.1 h).1

private lemma isChain_drop {l : List V} (n : ℕ) (h : l.IsChain G.Adj) :
    (l.drop n).IsChain G.Adj := by
  have heq : l.take n ++ l.drop n = l := List.take_append_drop n l
  rw [← heq] at h
  exact (List.isChain_append.1 h).2.1

private lemma list_first_mem (S : Finset V) {l : List V} (h : ∃ w ∈ l, w ∈ S) :
    ∃ A z B, l = A ++ z :: B ∧ z ∈ S ∧ ∀ w ∈ A, w ∉ S := by
  induction l with
  | nil => obtain ⟨w, hw, _⟩ := h; simp at hw
  | cons x rest ih =>
    by_cases hx : x ∈ S
    · exact ⟨[], x, rest, rfl, hx, by simp⟩
    · have hrest : ∃ w ∈ rest, w ∈ S := by
        obtain ⟨w, hw, hwS⟩ := h
        rcases List.mem_cons.1 hw with rfl | hmr
        · exact absurd hwS hx
        · exact ⟨w, hmr, hwS⟩
      obtain ⟨A, z, B, heq, hzS, hA⟩ := ih hrest
      refine ⟨x :: A, z, B, by rw [heq]; rfl, hzS, fun w hw => ?_⟩
      rcases List.mem_cons.1 hw with rfl | hwA
      · exact hx
      · exact hA w hwA

private lemma mem_fwdPaths_iff {p v : V} {j : ℕ} {q : List V} :
    q ∈ SCLarge.fwdPaths G p v j ↔
      q.head? = some p ∧ q.Nodup ∧ q.IsChain G.Adj ∧ q.length = j + 2 ∧ q[1]? = some v := by
  unfold SCLarge.fwdPaths; rw [mem_filter, Walks.mem_pfrom]; tauto

private lemma fwdPaths_zero {p v : V} (hadj : G.Adj p v) :
    [p, v] ∈ SCLarge.fwdPaths G p v 0 := by
  rw [mem_fwdPaths_iff]
  exact ⟨rfl, by simp [G.ne_of_adj hadj], List.isChain_pair.2 hadj, rfl, rfl⟩

private lemma fwdPaths_getLast_ne_head {p v : V} {j : ℕ} {q : List V}
    (hq : q ∈ SCLarge.fwdPaths G p v j) : q.getLastD p ≠ p := by
  obtain ⟨hh, hnd, _, hlen, _⟩ := (mem_fwdPaths_iff G).1 hq
  have hne : q ≠ [] := Walks.ne_nil_of_head hh
  rw [getLastD_eq_getElem hne]
  have h0 : q[0]'(by omega) = p := by
    cases q with
    | nil => exact absurd rfl hne
    | cons a rest => simp at hh; exact hh
  intro heq; rw [← h0] at heq
  have := (List.Nodup.getElem_inj_iff hnd).1 heq; omega

private lemma fwdPaths_take {p v : V} {j i : ℕ} {q : List V}
    (hq : q ∈ SCLarge.fwdPaths G p v j) (hi : i ≤ j) :
    q.take (i + 2) ∈ SCLarge.fwdPaths G p v i := by
  obtain ⟨hh, hnd, hch, hlen, h1⟩ := (mem_fwdPaths_iff G).1 hq
  rw [mem_fwdPaths_iff]
  refine ⟨?_, hnd.sublist (List.take_sublist _ _), isChain_take G (i + 2) hch,
    by rw [List.length_take]; omega, ?_⟩
  · cases q with | nil => simp at hh | cons a rest => simpa using hh
  · rcases q with _ | ⟨a, _ | ⟨b, rest⟩⟩
    · simp at hlen
    · simp at hlen
    · simpa using h1

private lemma fwdPaths_append {p v z : V} {j : ℕ} {q : List V}
    (hq : q ∈ SCLarge.fwdPaths G p v j) (hadj : G.Adj (q.getLastD p) z) (hz : z ∉ q) :
    q ++ [z] ∈ SCLarge.fwdPaths G p v (j + 1) := by
  obtain ⟨hh, hnd, hch, hlen, h1⟩ := (mem_fwdPaths_iff G).1 hq
  have hne : q ≠ [] := Walks.ne_nil_of_head hh
  rw [mem_fwdPaths_iff]
  refine ⟨by rw [List.head?_append_of_ne_nil _ hne]; exact hh,
    List.nodup_append.2 ⟨hnd, List.nodup_singleton _, fun w hw w' hw' => by
      simp at hw'; subst hw'; exact fun he => hz (he ▸ hw)⟩,
    List.isChain_append.2 ⟨hch, List.isChain_singleton _, fun a ha b hb => by
      simp at hb; subst hb
      have hlast : a = q.getLastD p := ((Walks.getLastD_eq_iff hne).2 ha).symm
      rwa [hlast]⟩,
    by simp [hlen],
    by rw [List.getElem?_append_left (by omega : 1 < q.length)]; exact h1⟩

private lemma fwdPaths_no_back_edge {p v z : V} {j i Dmax : ℕ} {q : List V}
    (hinj : ∀ j₁ ≤ Dmax, ∀ j₂ ≤ Dmax, ∀ q₁ ∈ SCLarge.fwdPaths G p v j₁,
      ∀ q₂ ∈ SCLarge.fwdPaths G p v j₂, q₁.getLastD p = q₂.getLastD p → q₁ = q₂)
    (hq : q ∈ SCLarge.fwdPaths G p v j) (hjD : j ≤ Dmax)
    (hadj : G.Adj (q.getLastD p) z) (hi1 : 1 ≤ i) (hij : i < j)
    (hz : z = q[i]'(by have := ((mem_fwdPaths_iff G).1 hq).2.2.2.1; omega)) : False := by
  obtain ⟨hh, hnd, hch, hlen, h1⟩ := (mem_fwdPaths_iff G).1 hq
  have hne : q ≠ [] := Walks.ne_nil_of_head hh
  have hγ1 : q.take (i + 2) ∈ SCLarge.fwdPaths G p v i := fwdPaths_take G hq (le_of_lt hij)
  set A := q.take (i + 1) with hA
  set B := q.drop (i + 1) with hB
  have hqAB : A ++ B = q := List.take_append_drop (i + 1) q
  have hAlen : A.length = i + 1 := by rw [hA, List.length_take, hlen]; omega
  have hBlen : B.length = j + 1 - i := by rw [hB, List.length_drop, hlen]; omega
  have hAne : A ≠ [] := by intro he; rw [he] at hAlen; simp at hAlen
  have hBne : B ≠ [] := by intro he; rw [he] at hBlen; simp at hBlen; omega
  have hndAB : A.Nodup ∧ B.Nodup ∧ ∀ a ∈ A, ∀ b ∈ B, a ≠ b := by
    rw [← List.nodup_append, hqAB]; exact hnd
  have hγ2_nd : (A ++ B.reverse).Nodup := by
    rw [List.nodup_append]
    exact ⟨hndAB.1, List.nodup_reverse.2 hndAB.2.1, fun a ha b hb =>
      hndAB.2.2 a ha b (List.mem_reverse.1 hb)⟩
  have hAlast : A.getLast? = some z := by
    rw [List.getLast?_eq_some_getLast hAne, List.getLast_eq_getElem]
    congr 1; trans A[i]'(by omega)
    · congr 1; omega
    · simp [hA, hz]
  have hBrev_head : B.reverse.head? = some (q.getLastD p) := by
    rw [List.head?_reverse]
    have : B.getLast? = q.getLast? := by rw [← hqAB, List.getLast?_append_of_ne_nil _ hBne]
    rw [this, (Walks.getLastD_eq_iff hne).1 rfl]
  have hγ2_ch : (A ++ B.reverse).IsChain G.Adj := by
    rw [List.isChain_append]
    refine ⟨isChain_take G (i + 1) hch,
      List.isChain_reverse.2 ((isChain_drop G (i + 1) hch).imp fun _ _ h => h.symm),
      fun a ha b hb => ?_⟩
    rw [hAlast] at ha; rw [hBrev_head] at hb
    injection ha with ha'; injection hb with hb'
    subst ha'; subst hb'; exact hadj.symm
  have hγ2_head : (A ++ B.reverse).head? = some p := by
    rw [List.head?_append_of_ne_nil _ hAne]
    rcases q with _ | ⟨a, rest⟩
    · exact absurd rfl hne
    · simpa [hA] using hh
  have hγ2_idx1 : (A ++ B.reverse)[1]? = some v := by
    rw [List.getElem?_append_left (by omega : 1 < A.length)]
    rcases q with _ | ⟨a, _ | ⟨b, rest⟩⟩
    · simp at hlen
    · simp at hlen
    · have htake2 : (a :: b :: rest).take (i + 1) = a :: b :: rest.take (i - 1) := by
        cases i with | zero => omega | succ m => simp
      rw [hA, htake2]; simpa using h1
  have hγ2 : A ++ B.reverse ∈ SCLarge.fwdPaths G p v j :=
    (mem_fwdPaths_iff G).2 ⟨hγ2_head, hγ2_nd, hγ2_ch, by simp [hAlen, hBlen]; omega, hγ2_idx1⟩
  have hlast1 : (q.take (i + 2)).getLastD p = q[i + 1]'(by omega) := by
    have hne1 : q.take (i + 2) ≠ [] := by
      intro he; have := congrArg List.length he; simp [hlen] at this
    rw [getLastD_eq_getElem hne1]
    simp [List.getElem_take, List.length_take, hlen, show min (i + 2) (j + 2) = i + 2 by omega]
  have hlast2 : (A ++ B.reverse).getLastD p = q[i + 1]'(by omega) := by
    have hne2 : A ++ B.reverse ≠ [] := by simp [hAne]
    rw [Walks.getLastD_eq_iff hne2, List.getLast?_append_of_ne_nil _ (by simp [hBne]),
      List.getLast?_reverse, hB, List.head?_drop, List.getElem?_eq_getElem (by omega)]
  have heq := hinj i (by omega) j hjD _ hγ1 _ hγ2 (by rw [hlast1, hlast2])
  have hlen_eq := congrArg List.length heq
  simp [hAlen, hBlen, hlen] at hlen_eq; omega

private lemma fwdPaths_child_not_mem {d : ℕ} {O Inc : Finset V} {p v z : V} {j Dmax : ℕ}
    {q : List V} (hfwd : chkFwd G d O Inc p v Dmax) (hp : p ∈ Inc)
    (hq : q ∈ SCLarge.fwdPaths G p v j) (hjD : j ≤ Dmax)
    (hadj : G.Adj (q.getLastD p) z)
    (hne_pred : z ≠ q[j]'(by have := ((mem_fwdPaths_iff G).1 hq).2.2.2.1; omega)) : z ∉ q := by
  obtain ⟨hh, hnd, _, hlen, _⟩ := (mem_fwdPaths_iff G).1 hq
  have hne : q ≠ [] := Walks.ne_nil_of_head hh
  intro hz
  rw [List.mem_iff_getElem] at hz
  obtain ⟨i, hi, hzi⟩ := hz
  by_cases hi0 : i = 0
  · subst hi0
    have hq0 : q[0]'hi = p := by
      cases q with | nil => exact absurd rfl hne | cons a rest => simp at hh; exact hh
    have hzp : z = p := by rw [← hzi, hq0]
    by_cases hj0 : j = 0
    · subst hj0; exact hne_pred hzi.symm
    · exact (hfwd.2.2 j (by omega) hjD q hq).2.2 p hp (hzp ▸ hadj)
  · by_cases hij : i < j
    · exact fwdPaths_no_back_edge G hfwd.2.1 hq hjD hadj (by omega) hij hzi.symm
    · by_cases hijeq : i = j
      · subst hijeq; exact hne_pred hzi.symm
      · have hi_last : i = j + 1 := by omega
        subst hi_last
        have hqlast : q.getLastD p = q[j + 1]'hi := by
          rw [getLastD_eq_getElem hne]; congr 1; omega
        rw [hqlast, hzi] at hadj
        exact G.loopless.irrefl z hadj

private lemma fwdSet_adj_classify {p v : V} {D Dmax : ℕ} (hDD : D ≤ Dmax)
    (hinj : ∀ j₁ ≤ Dmax, ∀ j₂ ≤ Dmax, ∀ q₁ ∈ SCLarge.fwdPaths G p v j₁,
      ∀ q₂ ∈ SCLarge.fwdPaths G p v j₂, q₁.getLastD p = q₂.getLastD p → q₁ = q₂)
    {j₁ j₂ : ℕ} (hj₁ : j₁ < D) (hj₂ : j₂ < D)
    {q₁ q₂ : List V} (hq₁ : q₁ ∈ SCLarge.fwdPaths G p v j₁) (hq₂ : q₂ ∈ SCLarge.fwdPaths G p v j₂)
    (hadj : G.Adj (q₁.getLastD p) (q₂.getLastD p)) :
    q₂ = q₁ ++ [q₂.getLastD p] ∨ q₁ = q₂ ++ [q₁.getLastD p] := by
  by_cases hmem : q₂.getLastD p ∈ q₁
  · right
    rw [List.mem_iff_getElem] at hmem
    obtain ⟨i, hi, hqi⟩ := hmem
    have hlen₁ : q₁.length = j₁ + 2 := ((mem_fwdPaths_iff G).1 hq₁).2.2.2.1
    have hne₁ : q₁ ≠ [] := Walks.ne_nil_of_head ((mem_fwdPaths_iff G).1 hq₁).1
    have hi0 : i ≠ 0 := by
      intro h0; subst h0
      have hq10 : q₁[0]'hi = p := by
        cases q₁ with
        | nil => exact absurd rfl hne₁
        | cons a rest => have := ((mem_fwdPaths_iff G).1 hq₁).1; simp at this; exact this
      exact fwdPaths_getLast_ne_head G hq₂ (by rw [← hqi, hq10])
    have hi_lt : i < j₁ + 1 := by
      by_contra hge
      have hieq : i = j₁ + 1 := by omega
      subst hieq
      have hlast1 : q₁.getLastD p = q₁[j₁ + 1]'hi := by
        rw [getLastD_eq_getElem hne₁]; congr 1; omega
      rw [hlast1, hqi] at hadj; exact G.loopless.irrefl _ hadj
    have htake : q₁.take (i + 1) ∈ SCLarge.fwdPaths G p v (i - 1) := by
      have e : i - 1 + 2 = i + 1 := by omega
      rw [← e]; exact fwdPaths_take G hq₁ (by omega)
    have htake_last : (q₁.take (i + 1)).getLastD p = q₂.getLastD p := by
      have hnet : q₁.take (i + 1) ≠ [] := by
        intro he; have := congrArg List.length he
        rw [List.length_take, hlen₁, List.length_nil] at this; omega
      rw [getLastD_eq_getElem hnet]
      simp [List.getElem_take, List.length_take, hlen₁,
        show min (i + 1) (j₁ + 2) = i + 1 by omega, hqi]
    have hq2eq : q₂ = q₁.take (i + 1) :=
      hinj j₂ (by omega) (i - 1) (by omega) q₂ hq₂ _ htake htake_last.symm
    have hnotmem : q₁.getLastD p ∉ q₂ := by
      rw [hq2eq, List.mem_iff_getElem]
      rintro ⟨r, hr, hqr⟩
      have hlen_t : (q₁.take (i + 1)).length = i + 1 := by rw [List.length_take]; omega
      rw [List.getElem_take, getLastD_eq_getElem hne₁] at hqr
      have := (List.Nodup.getElem_inj_iff ((mem_fwdPaths_iff G).1 hq₁).2.1).1 hqr; omega
    have hj2_eq : j₂ = i - 1 := by
      have h1 := ((mem_fwdPaths_iff G).1 hq₂).2.2.2.1
      have h2 := ((mem_fwdPaths_iff G).1 htake).2.2.2.1
      rw [hq2eq] at h1; omega
    have happ : q₂ ++ [q₁.getLastD p] ∈ SCLarge.fwdPaths G p v (j₂ + 1) :=
      fwdPaths_append G hq₂ hadj.symm hnotmem
    exact hinj j₁ (by omega) (j₂ + 1) (by omega) q₁ hq₁ _ happ (by simp)
  · left
    have happ : q₁ ++ [q₂.getLastD p] ∈ SCLarge.fwdPaths G p v (j₁ + 1) :=
      fwdPaths_append G hq₁ hadj hmem
    exact hinj j₂ (by omega) (j₁ + 1) (by omega) q₂ hq₂ _ happ (by simp)

private def IsTree (I : Finset V) (r : V) : Prop :=
  r ∈ I ∧
  (∀ y ∈ I, ∃ γ ∈ ipath G I r, γ.getLastD r = y) ∧
  (∀ γ ∈ ipath G I r, ∀ γ' ∈ ipath G I r, γ.getLastD r = γ'.getLastD r → γ = γ')

private lemma fwdPaths_tail_mem_ipath {p v : V} {D j : ℕ} {q : List V}
    (hjD : j < D) (hq : q ∈ SCLarge.fwdPaths G p v j) :
    q.tail ∈ ipath G (fwdSet G p v D) v ∧ q.tail.length = j + 1 ∧ q.tail.getLastD v = q.getLastD p := by
  obtain ⟨hh, hnd, hch, hlen, h1⟩ := (mem_fwdPaths_iff G).1 hq
  rcases q with _ | ⟨a, _ | ⟨b, rest⟩⟩
  · simp at hlen
  · simp at hlen
  · simp only [List.head?_cons, Option.some.injEq] at hh
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at h1
    subst hh; subst h1
    refine ⟨(mem_ipath_iff G).2 ⟨rfl, hnd.of_cons, hch.tail, ?_⟩, by simpa using hlen, ?_⟩
    · intro w hw
      rw [List.mem_iff_getElem] at hw
      obtain ⟨idx, hidx, rfl⟩ := hw
      have hidx_le : idx ≤ j := by simp only [List.tail_cons, List.length_cons] at hlen hidx; omega
      simp only [fwdSet, mem_biUnion, mem_range, mem_image]
      refine ⟨idx, by omega, (a :: b :: rest).take (idx + 2), fwdPaths_take G hq hidx_le, ?_⟩
      have hnet : (a :: b :: rest).take (idx + 2) ≠ [] := by simp
      rw [getLastD_eq_getElem hnet]
      have hlt : ((a :: b :: rest).take (idx + 2)).length = idx + 2 := by
        rw [List.length_take, hlen]; omega
      trans ((a :: b :: rest).take (idx + 2))[idx + 1]'(by omega)
      · congr 1; omega
      · rw [List.getElem_take]; rfl
    · rw [List.tail_cons, Walks.getLastD_eq_iff (List.cons_ne_nil b rest),
        ← List.getLast?_cons_of_ne_nil (x := a) (List.cons_ne_nil b rest),
        ← Walks.getLastD_eq_iff (List.cons_ne_nil a _)]

private lemma isTree_fwdSet {p v : V} {D Dmax : ℕ} (hadj : G.Adj p v)
    (hD1 : 1 ≤ D) (hDD : D ≤ Dmax)
    (hinj : ∀ j₁ ≤ Dmax, ∀ j₂ ≤ Dmax, ∀ q₁ ∈ SCLarge.fwdPaths G p v j₁,
      ∀ q₂ ∈ SCLarge.fwdPaths G p v j₂, q₁.getLastD p = q₂.getLastD p → q₁ = q₂) :
    IsTree G (fwdSet G p v D) v ∧
      ∀ γ ∈ ipath G (fwdSet G p v D) v, ∃ j < D, p :: γ ∈ SCLarge.fwdPaths G p v j := by
  have hv_mem : v ∈ fwdSet G p v D := by
    simp only [fwdSet, mem_biUnion, mem_range, mem_image]
    exact ⟨0, hD1, [p, v], fwdPaths_zero G hadj, rfl⟩
  have hpath_eq : ∀ γ ∈ ipath G (fwdSet G p v D) v,
      ∃ j < D, p :: γ ∈ SCLarge.fwdPaths G p v j := by
    intro γ hγ
    obtain ⟨hh, hnd, hch, hsub⟩ := (mem_ipath_iff G).1 hγ
    have hne : γ ≠ [] := Walks.ne_nil_of_head hh
    have hstep : ∀ i (hi : i < γ.length),
        ∃ j < D, p :: γ.take (i + 1) ∈ SCLarge.fwdPaths G p v j := by
      intro i
      induction i with
      | zero =>
        intro hi
        refine ⟨0, hD1, ?_⟩
        cases γ with
        | nil => exact absurd rfl hne
        | cons a rest => simp at hh; subst hh; simpa using fwdPaths_zero G hadj
      | succ m ih =>
        intro hi
        obtain ⟨jm, hjmD, hqm⟩ := ih (by omega)
        have hm1_mem := hsub _ (List.getElem_mem hi)
        simp only [fwdSet, mem_biUnion, mem_range, mem_image] at hm1_mem
        obtain ⟨j', hj'D, q', hq', hq'last⟩ := hm1_mem
        have hqm_last : (p :: γ.take (m + 1)).getLastD p = γ[m]'(by omega) := by
          rw [getLastD_eq_getElem (List.cons_ne_nil _ _)]
          have hlt : (γ.take (m + 1)).length = m + 1 := by rw [List.length_take]; omega
          simp [hlt, List.getElem_take]
        have hadj_m : G.Adj ((p :: γ.take (m + 1)).getLastD p) (q'.getLastD p) := by
          rw [hqm_last, hq'last]; exact isChain_adj_getElem G hch hi
        rcases fwdSet_adj_classify G hDD hinj hjmD hj'D hqm hq' hadj_m with hcase | hcase
        · refine ⟨j', hj'D, ?_⟩
          have htake_eq : p :: γ.take (m + 2) = (p :: γ.take (m + 1)) ++ [q'.getLastD p] := by
            rw [hq'last, List.take_succ_eq_append_getElem hi]; simp
          rw [htake_eq, ← hcase]; exact hq'
        · exfalso
          cases m with
          | zero =>
            have h1 := ((mem_fwdPaths_iff G).1 hq').2.2.2.1
            have h2 := congrArg List.length hcase; simp at h2; omega
          | succ m' =>
            have hq'_eq : q' = p :: γ.take (m' + 1) := by
              have hdrop := congrArg List.dropLast hcase
              rw [List.dropLast_concat] at hdrop
              have hdl : (p :: γ.take (m' + 2)).dropLast = p :: γ.take (m' + 1) := by
                have e : γ.take (m' + 2) = γ.take (m' + 1) ++ [γ[m' + 1]'(by omega)] :=
                  List.take_succ_eq_append_getElem (by omega)
                rw [e, ← List.cons_append, List.dropLast_concat]
              rw [hdl] at hdrop; exact hdrop.symm
            have hq'_last : q'.getLastD p = γ[m']'(by omega) := by
              rw [hq'_eq, getLastD_eq_getElem (List.cons_ne_nil _ _)]
              have hlt : (γ.take (m' + 1)).length = m' + 1 := by rw [List.length_take]; omega
              simp [hlt, List.getElem_take]
            have hcoll : γ[m']'(by omega) = γ[m' + 2]'hi := by rw [← hq'_last, hq'last]
            have := (List.Nodup.getElem_inj_iff hnd).1 hcoll; omega
    obtain ⟨j, hjD, hq⟩ := hstep (γ.length - 1)
      (Nat.sub_lt (List.length_pos_of_ne_nil hne) Nat.one_pos)
    have htake_all : γ.take (γ.length - 1 + 1) = γ := by
      rw [Nat.sub_add_cancel (List.length_pos_of_ne_nil hne), List.take_length]
    rw [htake_all] at hq
    exact ⟨j, hjD, hq⟩
  refine ⟨⟨hv_mem, ?_, ?_⟩, hpath_eq⟩
  · intro y hy
    simp only [fwdSet, mem_biUnion, mem_range, mem_image] at hy
    obtain ⟨j, hjD, q, hq, hqlast⟩ := hy
    obtain ⟨htail, _, htl⟩ := fwdPaths_tail_mem_ipath G hjD hq
    exact ⟨q.tail, htail, htl.trans hqlast⟩
  · intro γ hγ γ' hγ' hlast
    obtain ⟨j, hjD, hq⟩ := hpath_eq γ hγ
    obtain ⟨j', hj'D, hq'⟩ := hpath_eq γ' hγ'
    have hne : γ ≠ [] := Walks.ne_nil_of_head ((mem_ipath_iff G).1 hγ).1
    have hne' : γ' ≠ [] := Walks.ne_nil_of_head ((mem_ipath_iff G).1 hγ').1
    have hl1 : (p :: γ).getLastD p = γ.getLastD v := by
      rw [Walks.getLastD_eq_iff (List.cons_ne_nil _ _), List.getLast?_cons_of_ne_nil hne,
        ← Walks.getLastD_eq_iff hne]
    have hl2 : (p :: γ').getLastD p = γ'.getLastD v := by
      rw [Walks.getLastD_eq_iff (List.cons_ne_nil _ _), List.getLast?_cons_of_ne_nil hne',
        ← Walks.getLastD_eq_iff hne']
    exact List.cons.inj
      (hinj j (by omega) j' (by omega) (p :: γ) hq (p :: γ') hq' (by rw [hl1, hl2, hlast])) |>.2

private lemma isTree_prune {I I' : Finset V} {r : V} (hT : IsTree G I r)
    (hsub : I' ⊆ I) (hr : r ∈ I')
    (hclosed : ∀ γ ∈ ipath G I r, γ.getLastD r ∈ I' → ∀ w ∈ γ, w ∈ I') :
    IsTree G I' r := by
  refine ⟨hr, ?_, ?_⟩
  · intro y hy
    obtain ⟨γ, hγ, hlast⟩ := hT.2.1 y (hsub hy)
    have h1 := (mem_ipath_iff G).1 hγ
    exact ⟨γ, (mem_ipath_iff G).2 ⟨h1.1, h1.2.1, h1.2.2.1, hclosed γ hγ (hlast.symm ▸ hy)⟩, hlast⟩
  · intro γ hγ γ' hγ' hlast
    have lift : ∀ l ∈ ipath G I' r, l ∈ ipath G I r := fun l hl => by
      have h1 := (mem_ipath_iff G).1 hl
      exact (mem_ipath_iff G).2 ⟨h1.1, h1.2.1, h1.2.2.1, fun w hw => hsub (h1.2.2.2 w hw)⟩
    exact hT.2.2 γ (lift γ hγ) γ' (lift γ' hγ') hlast

private lemma isTree_glue {T₁ T₂ : Finset V} {r₁ p₂ v₂ : V}
    (hT1 : IsTree G T₁ r₁) (hT2 : IsTree G T₂ v₂) (hdisj : Disjoint T₁ T₂)
    (hp2 : p₂ ∈ T₁) (hadj : G.Adj p₂ v₂)
    (hbridge : ∀ y₁ ∈ T₁, ∀ y₂ ∈ T₂, G.Adj y₁ y₂ → y₁ = p₂ ∧ y₂ = v₂) :
    IsTree G (T₁ ∪ T₂) r₁ ∧
      ∀ γ ∈ ipath G (T₁ ∪ T₂) r₁,
        (γ ∈ ipath G T₁ r₁) ∨
        (∃ γ₁ γ₂, γ = γ₁ ++ γ₂ ∧ γ₁ ∈ ipath G T₁ r₁ ∧ γ₁.getLastD r₁ = p₂ ∧
          γ₂ ∈ ipath G T₂ v₂) := by
  have hclass : ∀ γ ∈ ipath G (T₁ ∪ T₂) r₁,
      (γ ∈ ipath G T₁ r₁) ∨
      (∃ γ₁ γ₂, γ = γ₁ ++ γ₂ ∧ γ₁ ∈ ipath G T₁ r₁ ∧ γ₁.getLastD r₁ = p₂ ∧
        γ₂ ∈ ipath G T₂ v₂) := by
    intro γ hγ
    obtain ⟨hh, hnd, hch, hsub⟩ := (mem_ipath_iff G).1 hγ
    by_cases hall : ∀ w ∈ γ, w ∈ T₁
    · left; exact (mem_ipath_iff G).2 ⟨hh, hnd, hch, hall⟩
    · right
      push Not at hall
      obtain ⟨w0, hw0, hw0_not⟩ := hall
      have hw0_T2 : w0 ∈ T₂ := by
        rcases mem_union.1 (hsub w0 hw0) with h1 | h2
        · exact absurd h1 hw0_not
        · exact h2
      obtain ⟨A, z, B, hγeq, hzT2, hA_notT2⟩ := list_first_mem T₂ ⟨w0, hw0, hw0_T2⟩
      have hA_T1 : ∀ w ∈ A, w ∈ T₁ := fun w hw => by
        rcases mem_union.1 (hsub w (by rw [hγeq]; exact List.mem_append_left _ hw)) with h1 | h2
        · exact h1
        · exact absurd h2 (hA_notT2 w hw)
      have hAne : A ≠ [] := by
        intro hAnil
        rw [hAnil, List.nil_append] at hγeq; rw [hγeq] at hh
        simp only [List.head?_cons, Option.some.injEq] at hh; subst hh
        exact Finset.disjoint_left.1 hdisj hT1.1 hzT2
      have hA_head : A.head? = some r₁ := by rwa [hγeq, List.head?_append_of_ne_nil _ hAne] at hh
      have hch_split := List.isChain_append.1 (hγeq ▸ hch)
      have hnd_split := List.nodup_append.1 (hγeq ▸ hnd)
      have hAlast_mem : A.getLastD r₁ ∈ A :=
        List.mem_of_getLast? ((Walks.getLastD_eq_iff hAne).1 rfl)
      have hAlast_adj : G.Adj (A.getLastD r₁) z :=
        hch_split.2.2 (A.getLastD r₁) ((Walks.getLastD_eq_iff hAne).1 rfl) z (by simp)
      obtain ⟨hAp2, hzv2⟩ := hbridge (A.getLastD r₁) (hA_T1 _ hAlast_mem) z hzT2 hAlast_adj
      have hB_T2 : ∀ w ∈ z :: B, w ∈ T₂ := by
        intro w hw
        by_contra hw_notT2
        have hw_T1 : w ∈ T₁ := by
          rcases mem_union.1 (hsub w (by rw [hγeq]; exact List.mem_append_right _ hw)) with h1 | h2
          · exact h1
          · exact absurd h2 hw_notT2
        obtain ⟨C, u, D, hzBeq, huT1, hC_notT1⟩ := list_first_mem T₁ ⟨w, hw, hw_T1⟩
        have hC_T2 : ∀ y ∈ C, y ∈ T₂ := fun y hy => by
          have hyU := hsub y (by rw [hγeq, hzBeq]; exact List.mem_append_right _ (List.mem_append_left _ hy))
          rcases mem_union.1 hyU with h1 | h2
          · exact absurd h1 (hC_notT1 y hy)
          · exact h2
        have hCne : C ≠ [] := by
          intro hCnil; rw [hCnil, List.nil_append] at hzBeq
          have : z = u := List.cons.inj hzBeq |>.1
          exact Finset.disjoint_left.1 hdisj (this ▸ huT1) hzT2
        have hchC := List.isChain_append.1 (hzBeq ▸ hch_split.2.1)
        have hClast_mem : C.getLastD z ∈ C :=
          List.mem_of_getLast? ((Walks.getLastD_eq_iff hCne).1 rfl)
        have hClast_adj : G.Adj (C.getLastD z) u :=
          hchC.2.2 (C.getLastD z) ((Walks.getLastD_eq_iff hCne).1 rfl) u (by simp)
        obtain ⟨hup2, _⟩ := hbridge u huT1 (C.getLastD z) (hC_T2 _ hClast_mem) hClast_adj.symm
        have hu_in_zB : u ∈ z :: B := by rw [hzBeq]; exact List.mem_append_right _ (List.mem_cons_self)
        exact hnd_split.2.2 (A.getLastD r₁) hAlast_mem u hu_in_zB (by rw [hAp2, hup2])
      refine ⟨A, z :: B, hγeq, (mem_ipath_iff G).2 ⟨hA_head, hnd_split.1, hch_split.1, hA_T1⟩,
        hAp2, (mem_ipath_iff G).2 ⟨by simp [hzv2], hnd_split.2.1, hch_split.2.1, hB_T2⟩⟩
  refine ⟨⟨mem_union_left _ hT1.1, ?_, ?_⟩, hclass⟩
  · intro y hy
    rcases mem_union.1 hy with hy1 | hy2
    · obtain ⟨γ, hγ, hlast⟩ := hT1.2.1 y hy1
      have h1 := (mem_ipath_iff G).1 hγ
      exact ⟨γ, (mem_ipath_iff G).2 ⟨h1.1, h1.2.1, h1.2.2.1,
        fun w hw => mem_union_left _ (h1.2.2.2 w hw)⟩, hlast⟩
    · obtain ⟨γ₁, hγ1, hlast1⟩ := hT1.2.1 p₂ hp2
      obtain ⟨γ₂, hγ2, hlast2⟩ := hT2.2.1 y hy2
      obtain ⟨hh1, hnd1, hch1, hsub1⟩ := (mem_ipath_iff G).1 hγ1
      obtain ⟨hh2, hnd2, hch2, hsub2⟩ := (mem_ipath_iff G).1 hγ2
      have hne1 : γ₁ ≠ [] := Walks.ne_nil_of_head hh1
      have hne2 : γ₂ ≠ [] := Walks.ne_nil_of_head hh2
      refine ⟨γ₁ ++ γ₂, (mem_ipath_iff G).2 ⟨?_, ?_, ?_, ?_⟩, ?_⟩
      · rwa [List.head?_append_of_ne_nil _ hne1]
      · exact List.nodup_append.2 ⟨hnd1, hnd2, fun a ha b hb he =>
          Finset.disjoint_left.1 hdisj (hsub1 a ha) (he ▸ hsub2 b hb)⟩
      · refine List.isChain_append.2 ⟨hch1, hch2, fun a ha b hb => ?_⟩
        have ha' : a = p₂ := by rw [← hlast1]; exact ((Walks.getLastD_eq_iff hne1).2 ha).symm
        have hb' : b = v₂ := by rw [hh2] at hb; exact Option.some.inj hb.symm
        rw [ha', hb']; exact hadj
      · intro w hw
        rcases List.mem_append.1 hw with hw1 | hw2
        · exact mem_union_left _ (hsub1 w hw1)
        · exact mem_union_right _ (hsub2 w hw2)
      · rw [Walks.getLastD_eq_iff (by simp [hne1]), List.getLast?_append_of_ne_nil _ hne2,
          ← Walks.getLastD_eq_iff hne2]
        exact hlast2
  · intro γ hγ γ' hγ' hlast
    have hlast_mem_T1 : ∀ l ∈ ipath G T₁ r₁, l.getLastD r₁ ∈ T₁ := fun l hl => by
      have h1 := (mem_ipath_iff G).1 hl
      exact h1.2.2.2 _ (List.mem_of_getLast? ((Walks.getLastD_eq_iff (Walks.ne_nil_of_head h1.1)).1 rfl))
    have hlast_mem_T2 : ∀ l₁ l₂, l₁ ∈ ipath G T₁ r₁ → l₂ ∈ ipath G T₂ v₂ →
        (l₁ ++ l₂).getLastD r₁ = l₂.getLastD v₂ ∧ l₂.getLastD v₂ ∈ T₂ := fun l₁ l₂ hl1 hl2 => by
      have h1 := (mem_ipath_iff G).1 hl1
      have h2 := (mem_ipath_iff G).1 hl2
      have hne1 : l₁ ≠ [] := Walks.ne_nil_of_head h1.1
      have hne2 : l₂ ≠ [] := Walks.ne_nil_of_head h2.1
      refine ⟨?_, h2.2.2.2 _ (List.mem_of_getLast? ((Walks.getLastD_eq_iff hne2).1 rfl))⟩
      rw [Walks.getLastD_eq_iff (by simp [hne1]), List.getLast?_append_of_ne_nil _ hne2,
        ← Walks.getLastD_eq_iff hne2]
    rcases hclass γ hγ with h1 | ⟨γ₁, γ₂, rfl, h1, hl1, h2⟩ <;>
    rcases hclass γ' hγ' with h1' | ⟨γ₁', γ₂', rfl, h1', hl1', h2'⟩
    · exact hT1.2.2 γ h1 γ' h1' hlast
    · obtain ⟨hl', hm'⟩ := hlast_mem_T2 γ₁' γ₂' h1' h2'
      exfalso; exact Finset.disjoint_left.1 hdisj (hlast_mem_T1 γ h1) (by rw [hlast, hl']; exact hm')
    · obtain ⟨hl, hm⟩ := hlast_mem_T2 γ₁ γ₂ h1 h2
      exfalso; exact Finset.disjoint_left.1 hdisj (hlast_mem_T1 γ' h1') (by rw [← hlast, hl]; exact hm)
    · obtain ⟨hl, _⟩ := hlast_mem_T2 γ₁ γ₂ h1 h2
      obtain ⟨hl', _⟩ := hlast_mem_T2 γ₁' γ₂' h1' h2'
      rw [hT1.2.2 γ₁ h1 γ₁' h1' (by rw [hl1, hl1']),
        hT2.2.2 γ₂ h2 γ₂' h2' (by rw [← hl, ← hl', hlast])]

/-- Re-rooting `IsTree` uniqueness: any simple path in `I` from `r` is uniquely determined by its
endpoint (through LCA decomposition in the `x`-rooted tree). -/
private lemma commonPrefixLen_append {α : Type*} [DecidableEq α] (u a b : List α)
    (h : a = [] ∨ b = [] ∨ a.head? ≠ b.head?) :
    commonPrefixLen (u ++ a) (u ++ b) = u.length := by
  induction u with
  | nil =>
    simp only [List.nil_append, List.length_nil]
    cases a with
    | nil => simp [commonPrefixLen]
    | cons x xs =>
      cases b with
      | nil => simp [commonPrefixLen]
      | cons y ys =>
        have hxy : x ≠ y := by
          rcases h with h1 | h2 | h3
          · simp at h1
          · simp at h2
          · simpa using h3
        simp [commonPrefixLen, hxy]
  | cons c u' ih =>
    simp [commonPrefixLen, ih]; omega

private lemma isTree_reroot_uniq {I : Finset V} {x r : V} (hT : IsTree G I x) :
    ∀ γ₁ ∈ ipath G I r, ∀ γ₂ ∈ ipath G I r, γ₁.getLastD r = γ₂.getLastD r → γ₁ = γ₂ := by
  classical
  let px : V → List V := fun y => if hy : y ∈ I then Classical.choose (hT.2.1 y hy) else []
  have hpx_mem : ∀ {y}, y ∈ I → px y ∈ ipath G I x := fun {y} hy => by
    simp only [px, dif_pos hy]; exact (Classical.choose_spec (hT.2.1 y hy)).1
  have hpx_last : ∀ {y}, y ∈ I → (px y).getLastD x = y := fun {y} hy => by
    simp only [px, dif_pos hy]; exact (Classical.choose_spec (hT.2.1 y hy)).2
  have hpx_eq : ∀ {y} {α : List V}, y ∈ I → α ∈ ipath G I x → α.getLastD x = y → α = px y :=
    fun {y α} hy hα hl => hT.2.2 α hα (px y) (hpx_mem hy) (hl.trans (hpx_last hy).symm)
  have hedge : ∀ {u v}, u ∈ I → v ∈ I → G.Adj u v →
      px v = px u ++ [v] ∨ px u = px v ++ [u] := by
    intro u v hu hv hadj
    by_cases hv_in : v ∈ px u
    · right
      obtain ⟨l₁, l₂, hl⟩ := List.append_of_mem hv_in
      set γ₀ := l₁ ++ [v] with hγ₀
      have hγ₀_mem : γ₀ ∈ ipath G I x :=
        prefix_mem_ipath G (hpx_mem hu) (by rw [hl]; exact ⟨l₂, by simp [hγ₀]⟩) (by simp [hγ₀])
      have hγ₀_eq : px v = γ₀ := (hpx_eq hv hγ₀_mem (by simp [hγ₀])).symm
      have hneuv : u ≠ v := G.ne_of_adj hadj
      have hu_not : u ∉ γ₀ := by
        have hnd := ((mem_ipath_iff G).1 (hpx_mem hu)).2.1
        have hne := Walks.ne_nil_of_head ((mem_ipath_iff G).1 (hpx_mem hu)).1
        have hlast_u : (px u).getLast? = some u := (Walks.getLastD_eq_iff hne).1 (hpx_last hu)
        have hl2ne : l₂ ≠ [] := by
          intro h2
          rw [hl, h2, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil v [])] at hlast_u
          simp at hlast_u; exact hneuv hlast_u.symm
        have hu_l2 : u ∈ l₂ := by
          rw [hl, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil v l₂),
            List.getLast?_cons_of_ne_nil hl2ne] at hlast_u
          exact List.mem_of_getLast? hlast_u
        rw [hl] at hnd
        have hnd' : (γ₀ ++ l₂).Nodup := by simpa [hγ₀] using hnd
        exact fun h => (List.nodup_append.1 hnd').2.2 u h u hu_l2 rfl
      have hγ₀u : γ₀ ++ [u] ∈ ipath G I x := by
        obtain ⟨hh, hnd, hch, hsub⟩ := (mem_ipath_iff G).1 hγ₀_mem
        have hne0 : γ₀ ≠ [] := by simp [hγ₀]
        refine (mem_ipath_iff G).2 ⟨by rwa [List.head?_append_of_ne_nil _ hne0],
          List.nodup_append.2 ⟨hnd, List.nodup_singleton u, fun a ha b hb => by
            simp at hb; subst hb; exact fun he => hu_not (he ▸ ha)⟩,
          List.isChain_append.2 ⟨hch, List.isChain_singleton u, fun a ha b hb => by
            simp at hb; subst hb
            have ha' : a = v := by
              have : γ₀.getLastD x = v := by simp [hγ₀]
              rw [← this]; exact ((Walks.getLastD_eq_iff hne0).2 ha).symm
            rw [ha']; exact hadj.symm⟩,
          fun y hy => by
            rcases List.mem_append.1 hy with hy1 | hy2
            · exact hsub y hy1
            · simp at hy2; exact hy2 ▸ hu⟩
      rw [hγ₀_eq]; exact (hpx_eq hu hγ₀u (by simp)).symm
    · left
      have hpu_v : px u ++ [v] ∈ ipath G I x := by
        obtain ⟨hh, hnd, hch, hsub⟩ := (mem_ipath_iff G).1 (hpx_mem hu)
        have hne0 : px u ≠ [] := Walks.ne_nil_of_head hh
        refine (mem_ipath_iff G).2 ⟨by rwa [List.head?_append_of_ne_nil _ hne0],
          List.nodup_append.2 ⟨hnd, List.nodup_singleton v, fun a ha b hb => by
            simp at hb; subst hb; exact fun he => hv_in (he ▸ ha)⟩,
          List.isChain_append.2 ⟨hch, List.isChain_singleton v, fun a ha b hb => by
            simp at hb; subst hb
            have ha' : a = u := by
              rw [← hpx_last hu]; exact ((Walks.getLastD_eq_iff hne0).2 ha).symm
            rw [ha']; exact hadj⟩,
          fun y hy => by
            rcases List.mem_append.1 hy with hy1 | hy2
            · exact hsub y hy1
            · simp at hy2; exact hy2 ▸ hv⟩
      exact (hpx_eq hv hpu_v (by simp)).symm
  -- Canonical formula for any `γ ∈ ipath G I r`
  have hcanon : ∀ γ ∈ ipath G I r,
      γ = ((px r).drop (commonPrefixLen (px r) (px (γ.getLastD r)))).reverse ++
          (px (γ.getLastD r)).drop (commonPrefixLen (px r) (px (γ.getLastD r)) - 1) := by
    intro γ hγ
    obtain ⟨hh, hnd, hch, hsub⟩ := (mem_ipath_iff G).1 hγ
    have hne : γ ≠ [] := Walks.ne_nil_of_head hh
    have hγ0 : γ[0]'(List.length_pos_of_ne_nil hne) = r := by
      cases γ with | nil => exact absurd rfl hne | cons a rest => simp at hh; exact hh
    have hstep : ∀ t (ht : t + 1 < γ.length),
        px (γ[t + 1]'ht) = px (γ[t]'(by omega)) ++ [γ[t + 1]'ht] ∨
        px (γ[t]'(by omega)) = px (γ[t + 1]'ht) ++ [γ[t]'(by omega)] := fun t ht =>
      hedge (hsub _ (List.getElem_mem (by omega))) (hsub _ (List.getElem_mem ht))
        (isChain_adj_getElem G hch ht)
    -- Once a step goes down, every subsequent step goes down
    have hdown_prop : ∀ t (ht : t + 1 < γ.length),
        px (γ[t + 1]'ht) = px (γ[t]'(by omega)) ++ [γ[t + 1]'ht] →
        ∀ s (hs : s + 1 < γ.length), t ≤ s →
          px (γ[s + 1]'hs) = px (γ[s]'(by omega)) ++ [γ[s + 1]'hs] := by
      intro t ht hdt s hs hts
      induction s with
      | zero =>
        have : t = 0 := by omega
        subst this; exact hdt
      | succ s' ih =>
        rcases eq_or_lt_of_le hts with rfl | hlt
        · exact hdt
        · have hprev := ih (by omega) (by omega)
          rcases hstep (s' + 1) hs with hdn | hup
          · exact hdn
          · exfalso
            have heq : px (γ[s']'(by omega)) ++ [γ[s' + 1]'(by omega)] =
                px (γ[s' + 2]'hs) ++ [γ[s' + 1]'(by omega)] := hprev.symm.trans hup
            have hpx_eq' : px (γ[s']'(by omega)) = px (γ[s' + 2]'hs) :=
              List.append_cancel_right heq
            have hv_eq : γ[s']'(by omega) = γ[s' + 2]'hs := by
              rw [← hpx_last (hsub _ (List.getElem_mem (by omega))), hpx_eq',
                hpx_last (hsub _ (List.getElem_mem hs))]
            have := (List.Nodup.getElem_inj_iff hnd).1 hv_eq; omega
    -- Find split index `t₀ < γ.length`: all `< t₀` go up, all `≥ t₀` go down
    have hex_t0 : ∃ t₀ : ℕ, ∃ ht0 : t₀ < γ.length,
        (∀ t (ht : t < t₀), px (γ[t]'(by omega)) = px (γ[t + 1]'(by omega)) ++ [γ[t]'(by omega)]) ∧
        (∀ t (ht : t + 1 < γ.length), t₀ ≤ t →
          px (γ[t + 1]'ht) = px (γ[t]'(by omega)) ++ [γ[t + 1]'ht]) := by
      by_cases hex : ∃ t, ∃ ht : t + 1 < γ.length,
          px (γ[t + 1]'ht) = px (γ[t]'(by omega)) ++ [γ[t + 1]'ht]
      · let P : ℕ → Prop := fun t => ∃ ht : t + 1 < γ.length,
          px (γ[t + 1]'ht) = px (γ[t]'(by omega)) ++ [γ[t + 1]'ht]
        have hP : ∃ t, P t := hex
        let t₀ := Nat.find hP
        obtain ⟨ht0_1, hdt0⟩ := Nat.find_spec hP
        refine ⟨t₀, by omega, ?_, fun t ht hle => hdown_prop t₀ ht0_1 hdt0 t ht hle⟩
        intro t ht
        rcases hstep t (by omega) with hdn | hup
        · exact absurd ⟨by omega, hdn⟩ (Nat.find_min hP ht)
        · exact hup
      · refine ⟨γ.length - 1, Nat.sub_lt (List.length_pos_of_ne_nil hne) Nat.one_pos, ?_,
          fun t ht hle => by omega⟩
        intro t ht
        rcases hstep t (by omega) with hdn | hup
        · exact absurd ⟨t, by omega, hdn⟩ hex
        · exact hup
    obtain ⟨t₀, ht0, hup_all, hdn_all⟩ := hex_t0
    -- Walking up from `0` to `t₀`
    have hpx_up : ∀ s (hs : s ≤ t₀),
        px r = px (γ[s]'(by omega)) ++ (γ.take s).reverse := by
      intro s
      induction s with
      | zero => intro _; simp [hγ0]
      | succ s' ih =>
        intro hs
        rw [ih (by omega), hup_all s' (by omega),
          List.take_succ_eq_append_getElem (by omega : s' < γ.length),
          List.reverse_append, List.reverse_singleton, List.append_assoc]
    -- Walking down from `t₀` to `s`
    have hpx_dn : ∀ s (hs : t₀ ≤ s) (hsl : s < γ.length),
        px (γ[s]'hsl) = px (γ[t₀]'ht0) ++ (γ.take (s + 1)).drop (t₀ + 1) := by
      intro s
      induction s with
      | zero =>
        intro hs hsl
        have ht00 : t₀ = 0 := by omega
        subst ht00; simp
      | succ s' ih =>
        intro hs hsl
        rcases eq_or_lt_of_le hs with rfl | hlt
        · have hdrop0 : (γ.take (s' + 1 + 1)).drop (s' + 1 + 1) = [] :=
            List.drop_eq_nil_of_le (by rw [List.length_take]; omega)
          simp [hdrop0]
        · rw [hdn_all s' hsl (by omega), ih (by omega) (by omega), List.append_assoc]
          congr 1
          rw [List.take_succ_eq_append_getElem hsl, List.drop_append_of_le_length
            (by rw [List.length_take]; omega)]
    have hpx_r : px r = px (γ[t₀]'ht0) ++ (γ.take t₀).reverse := hpx_up t₀ le_rfl
    have hpx_end : px (γ.getLastD r) = px (γ[t₀]'ht0) ++ γ.drop (t₀ + 1) := by
      have hlast_eq : γ.getLastD r = γ[γ.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hne)
          Nat.one_pos) := getLastD_eq_getElem hne
      rw [hlast_eq, hpx_dn (γ.length - 1) (by omega) _,
        Nat.sub_add_cancel (List.length_pos_of_ne_nil hne), List.take_length]
    have hdiff : (γ.take t₀).reverse = [] ∨ γ.drop (t₀ + 1) = [] ∨
        (γ.take t₀).reverse.head? ≠ (γ.drop (t₀ + 1)).head? := by
      by_cases ht00 : t₀ = 0
      · left; simp [ht00]
      · by_cases ht0end : t₀ + 1 < γ.length
        · right; right
          have h1 : (γ.take t₀).reverse.head? = some (γ[t₀ - 1]'(by omega)) := by
            rw [List.head?_reverse]
            have hne' : γ.take t₀ ≠ [] := by simp [List.take_eq_nil_iff, ht00, hne]
            rw [List.getLast?_eq_some_getLast hne', List.getLast_eq_getElem]
            congr 1
            have hlt : (γ.take t₀).length = t₀ := by rw [List.length_take]; omega
            trans (γ.take t₀)[t₀ - 1]'(by omega)
            · congr 1; omega
            · rw [List.getElem_take]
          have h2 : (γ.drop (t₀ + 1)).head? = some (γ[t₀ + 1]'ht0end) := by
            rw [List.head?_drop, List.getElem?_eq_getElem ht0end]
          rw [h1, h2]
          intro heq
          have hv := Option.some.inj heq
          have := (List.Nodup.getElem_inj_iff hnd).1 hv; omega
        · right; left; exact List.drop_eq_nil_of_le (by omega)
    have hL : commonPrefixLen (px r) (px (γ.getLastD r)) = (px (γ[t₀]'ht0)).length := by
      rw [hpx_r, hpx_end]
      exact commonPrefixLen_append _ _ _ hdiff
    have hu_ne : px (γ[t₀]'ht0) ≠ [] :=
      Walks.ne_nil_of_head ((mem_ipath_iff G).1 (hpx_mem (hsub _ (List.getElem_mem ht0)))).1
    have hu_pos : 1 ≤ (px (γ[t₀]'ht0)).length := List.length_pos_of_ne_nil hu_ne
    have hu_last : (px (γ[t₀]'ht0)).getLast hu_ne = γ[t₀]'ht0 :=
      Option.some.inj ((List.getLast?_eq_some_getLast hu_ne).symm.trans
        ((Walks.getLastD_eq_iff hu_ne).1 (hpx_last (hsub _ (List.getElem_mem ht0)))))
    have hdrop1 : ((px r).drop (px (γ[t₀]'ht0)).length).reverse = γ.take t₀ := by
      rw [hpx_r, List.drop_left, List.reverse_reverse]
    have hdrop2 : (px (γ.getLastD r)).drop ((px (γ[t₀]'ht0)).length - 1) = γ.drop t₀ := by
      rw [hpx_end, List.drop_append_of_le_length (by omega)]
      have htail : (px (γ[t₀]'ht0)).drop ((px (γ[t₀]'ht0)).length - 1) = [γ[t₀]'ht0] := by
        conv_lhs => rw [← List.dropLast_append_getLast hu_ne]
        rw [List.drop_append_of_le_length (by simp)]
        simp [hu_last]
      rw [htail, List.singleton_append, List.cons_getElem_drop_succ (h := ht0)]
    rw [hL, hdrop1, hdrop2, List.take_append_drop]
  intro γ₁ hγ₁ γ₂ hγ₂ hlast
  rw [hcanon γ₁ hγ₁, hcanon γ₂ hγ₂, hlast]

/-! ### `rtPre` / `extSet` / `retInt` / `bInt` tree induction -/

private lemma mem_rtPre_iff {a₀ x : V} {t : ℕ} {u : List V} :
    u ∈ rtPre G a₀ x t ↔
      u.head? = some x ∧ u.Nodup ∧ u.IsChain G.Adj ∧ u.length = t + 1 ∧ a₀ ∉ u := by
  unfold rtPre; rw [mem_filter, Walks.mem_pfrom]; tauto

private lemma vtx_eq_getElem {x : V} {u : List V} {s : ℕ} (hs : s < u.length) :
    vtx x u s = u[s]'hs := by
  unfold vtx; exact List.getD_eq_getElem u x hs

private lemma prd_eq_getElem {a₀ : V} {u : List V} {s : ℕ} (hs0 : 0 < s) (hs : s ≤ u.length) :
    prd a₀ u s = u[s - 1]'(by omega) := by
  unfold prd; simp only [show s ≠ 0 by omega, ↓reduceIte]
  exact List.getD_eq_getElem u a₀ (by omega)

private lemma prd_adj_vtx_of_rtPre {a₀ x : V} {t s : ℕ} {u : List V}
    (hadj0 : G.Adj a₀ x) (hu : u ∈ rtPre G a₀ x t) (hs : s ≤ t) :
    G.Adj (prd a₀ u s) (vtx x u s) := by
  obtain ⟨hh, _, hch, hlen, _⟩ := (mem_rtPre_iff G).1 hu
  cases s with
  | zero =>
    unfold prd vtx; simp only [↓reduceIte]
    cases u with | nil => simp at hh | cons a rest => simp at hh; subst hh; simpa using hadj0
  | succ s' =>
    rw [prd_eq_getElem (by omega) (by omega), vtx_eq_getElem (by omega)]
    exact isChain_adj_getElem G hch (by omega)

private lemma spine_mem_fwdPaths {a₀ x : V} {t t₀ len : ℕ} {u : List V}
    (hadj0 : G.Adj a₀ x) (hu : u ∈ rtPre G a₀ x t) (hbound : t₀ + len ≤ t) :
    prd a₀ u t₀ :: (u.drop t₀).take (len + 1) ∈
      SCLarge.fwdPaths G (prd a₀ u t₀) (vtx x u t₀) len := by
  obtain ⟨hh, hnd, hch, hlen, ha0⟩ := (mem_rtPre_iff G).1 hu
  set seg := (u.drop t₀).take (len + 1) with hseg
  have hseglen : seg.length = len + 1 := by
    simp [hseg, List.length_take, List.length_drop, hlen]; omega
  have hseg_head : seg.head? = some (vtx x u t₀) := by
    have hne : seg ≠ [] := by intro he; simp [he] at hseglen
    rw [List.head?_eq_some_head hne, List.head_eq_getElem]
    simp only [hseg, List.getElem_take, List.getElem_drop, Nat.add_zero]
    rw [vtx_eq_getElem (by omega)]
  have hp_not_seg : prd a₀ u t₀ ∉ seg := by
    intro hmem
    cases t₀ with
    | zero =>
      simp only [prd, ↓reduceIte] at hmem
      exact ha0 (List.mem_of_mem_take (by simpa [hseg] using hmem))
    | succ t₀' =>
      rw [prd_eq_getElem (by omega) (by omega)] at hmem
      rw [List.mem_iff_getElem] at hmem
      obtain ⟨r, hr, hreq⟩ := hmem
      simp only [hseg, List.getElem_take, List.getElem_drop] at hreq
      have := (List.Nodup.getElem_inj_iff hnd).1 hreq; omega
  have hseg_nd : seg.Nodup :=
    (hnd.sublist (List.drop_sublist _ _)).sublist (List.take_sublist _ _)
  have hseg_ch : seg.IsChain G.Adj := isChain_take G (len + 1) (isChain_drop G t₀ hch)
  rw [mem_fwdPaths_iff]
  refine ⟨rfl, List.nodup_cons.2 ⟨hp_not_seg, hseg_nd⟩, ?_, by simp [hseglen],
    by rw [List.getElem?_cons_succ, ← List.head?_eq_getElem?]; exact hseg_head⟩
  rcases seg with _ | ⟨b, rest⟩
  · simp at hseglen
  · simp only [List.head?_cons, Option.some.injEq] at hseg_head
    rw [List.isChain_cons_cons]
    exact ⟨hseg_head ▸ prd_adj_vtx_of_rtPre G hadj0 hu (by omega), hseg_ch⟩

private lemma fwdPaths_subtree_embed {d : ℕ} {O Inc : Finset V} {p' v' p_end v_end : V}
    {l' Dmax : ℕ} {α : List V}
    (hfwd : chkFwd G d O Inc p' v' Dmax) (hp' : p' ∈ Inc)
    (hα : α ∈ SCLarge.fwdPaths G p' v' l') (hl1 : 1 ≤ l')
    (hpend : p_end = α[l']'(by have := ((mem_fwdPaths_iff G).1 hα).2.2.2.1; omega))
    (hvend : v_end = α[l' + 1]'(by have := ((mem_fwdPaths_iff G).1 hα).2.2.2.1; omega)) :
    ∀ j, l' + j ≤ Dmax → ∀ r ∈ SCLarge.fwdPaths G p_end v_end j,
      α ++ r.drop 2 ∈ SCLarge.fwdPaths G p' v' (l' + j) ∧
        (α ++ r.drop 2).getLastD p' = r.getLastD p_end := by
  have hαlen : α.length = l' + 2 := ((mem_fwdPaths_iff G).1 hα).2.2.2.1
  have hαne : α ≠ [] := Walks.ne_nil_of_head ((mem_fwdPaths_iff G).1 hα).1
  have hαlast : α.getLastD p' = v_end := by
    rw [getLastD_eq_getElem hαne, hvend]; congr 1; omega
  intro j
  induction j with
  | zero =>
    intro hj r hr
    obtain ⟨hh, _, _, hlen, h1⟩ := (mem_fwdPaths_iff G).1 hr
    have hdrop : r.drop 2 = [] := List.drop_eq_nil_of_le (by omega)
    have hr_eq : r = [p_end, v_end] := by
      rcases r with _ | ⟨a, _ | ⟨b, rest⟩⟩
      · simp at hlen
      · simp at hlen
      · simp at hh h1 hlen; subst hh; subst h1; simp [hlen]
    rw [hdrop, List.append_nil]
    exact ⟨hα, by rw [hαlast, hr_eq]; rfl⟩
  | succ j ih =>
    intro hj r hr
    obtain ⟨hh, hnd, hch, hlen, h1⟩ := (mem_fwdPaths_iff G).1 hr
    have hrne : r ≠ [] := Walks.ne_nil_of_head hh
    set r₀ := r.dropLast with hr0_def
    set z := r.getLast hrne with hz_def
    have hr_eq : r = r₀ ++ [z] := (List.dropLast_append_getLast hrne).symm
    have hr0_mem : r₀ ∈ SCLarge.fwdPaths G p_end v_end j := by
      have : r₀ = r.take (j + 2) := by rw [hr0_def, List.dropLast_eq_take, hlen]; rfl
      rw [this]; exact fwdPaths_take G hr (Nat.le_succ j)
    have hr0_len : r₀.length = j + 2 := ((mem_fwdPaths_iff G).1 hr0_mem).2.2.2.1
    have hr0_ne : r₀ ≠ [] := Walks.ne_nil_of_head ((mem_fwdPaths_iff G).1 hr0_mem).1
    have hch_s := List.isChain_append.1 (hr_eq ▸ hch)
    have hadj_z : G.Adj (r₀.getLastD p_end) z :=
      hch_s.2.2 (r₀.getLastD p_end) ((Walks.getLastD_eq_iff hr0_ne).1 rfl) z (by simp)
    have hz_not_r0 : z ∉ r₀ := by
      have hnd_s := List.nodup_append.1 (hr_eq ▸ hnd)
      intro hmem; exact hnd_s.2.2 z hmem z (by simp) rfl
    obtain ⟨hβ, hβlast⟩ := ih (by omega) r₀ hr0_mem
    set β := α ++ r₀.drop 2 with hβ_def
    have hβ_len : β.length = l' + j + 2 := ((mem_fwdPaths_iff G).1 hβ).2.2.2.1
    have hβ_pred_in_r0 : β[l' + j]'(by omega) ∈ r₀ := by
      cases j with
      | zero =>
        have hd0 : r₀.drop 2 = [] := List.drop_eq_nil_of_le (by omega)
        have hβ_eq : β = α := by simp [hβ_def, hd0]
        have : β[l' + 0]'(by omega) = p_end := by simp only [Nat.add_zero, hpend]; congr 1
        rw [this]; exact List.mem_of_mem_head? ((mem_fwdPaths_iff G).1 hr0_mem).1
      | succ j' =>
        by_cases hj'0 : j' = 0
        · subst hj'0
          have : β[l' + 1]'(by omega) = v_end := by
            simp only [hβ_def, List.getElem_append_left (by omega : l' + 1 < α.length), hvend]
          rw [this]
          have h1' := ((mem_fwdPaths_iff G).1 hr0_mem).2.2.2.2
          have : r₀[1]'(by omega) = v_end := by
            rw [List.getElem?_eq_getElem (by omega)] at h1'; exact Option.some.inj h1'
          rw [← this]; exact List.getElem_mem (by omega)
        · have hge : α.length ≤ l' + (j' + 1) := by omega
          have heq : β[l' + (j' + 1)]'(by omega) = r₀[j' + 1]'(by omega) := by
            simp only [hβ_def, List.getElem_append_right hge, List.getElem_drop]; congr 1; omega
          rw [heq]; exact List.getElem_mem (by omega)
    have hne_pred : z ≠ β[l' + j]'(by omega) := fun he => hz_not_r0 (he ▸ hβ_pred_in_r0)
    have hz_not_β : z ∉ β :=
      fwdPaths_child_not_mem G hfwd hp' hβ (by omega) (hβlast.symm ▸ hadj_z) hne_pred
    have hdrop_eq : r.drop 2 = r₀.drop 2 ++ [z] := by
      rw [hr_eq, List.drop_append_of_le_length (by omega)]
    have hβz_eq : α ++ r.drop 2 = β ++ [z] := by rw [hdrop_eq, ← List.append_assoc]
    rw [hβz_eq]
    refine ⟨fwdPaths_append G hβ (hβlast.symm ▸ hadj_z) hz_not_β, ?_⟩
    rw [List.getLastD_concat, hr_eq, List.getLastD_concat]

private lemma mem_dropSub_iff {d : ℕ} {O Inc : Finset V} {p' v' p_end v_end : V}
    {l' T' Dmax : ℕ} {α q : List V}
    (hfwd : chkFwd G d O Inc p' v' Dmax) (hp' : p' ∈ Inc)
    (hl1 : 1 ≤ l') (hlT : l' < T') (hTD : T' ≤ Dmax)
    (hα : α ∈ SCLarge.fwdPaths G p' v' l')
    (hpend : p_end = α[l']'(by have := ((mem_fwdPaths_iff G).1 hα).2.2.2.1; omega))
    (hvend : v_end = α[l' + 1]'(by have := ((mem_fwdPaths_iff G).1 hα).2.2.2.1; omega))
    {m : ℕ} (hmT : m < T') (hq : q ∈ SCLarge.fwdPaths G p' v' m) :
    q.getLastD p' ∈ fwdSet G p_end v_end (T' - l') ↔ α <+: q := by
  have hαlen : α.length = l' + 2 := ((mem_fwdPaths_iff G).1 hα).2.2.2.1
  have hqlen : q.length = m + 2 := ((mem_fwdPaths_iff G).1 hq).2.2.2.1
  constructor
  · intro hy
    simp only [fwdSet, mem_biUnion, mem_range, mem_image] at hy
    obtain ⟨j, hj, r, hr, hrlast⟩ := hy
    obtain ⟨hmem, hlast⟩ := fwdPaths_subtree_embed G hfwd hp' hα hl1 hpend hvend j (by omega) r hr
    have hq_eq : q = α ++ r.drop 2 :=
      hfwd.2.1 m (by omega) (l' + j) (by omega) q hq _ hmem (by rw [hlast, hrlast])
    exact ⟨r.drop 2, hq_eq.symm⟩
  · rintro ⟨tail, hqeq⟩
    have hm_ge : l' ≤ m := by
      have := congrArg List.length hqeq; simp [hαlen, hqlen] at this; omega
    set r := q.drop l' with hr_def
    have hr_len : r.length = (m - l') + 2 := by simp [hr_def, List.length_drop, hqlen]; omega
    obtain ⟨_, hnd, hch, _, _⟩ := (mem_fwdPaths_iff G).1 hq
    have hr_head : r.head? = some p_end := by
      rw [hr_def, List.head?_drop, ← hqeq,
        List.getElem?_append_left (by omega : l' < α.length),
        List.getElem?_eq_getElem (by omega), hpend]
    have hr_idx1 : r[1]? = some v_end := by
      rw [hr_def, List.getElem?_drop, ← hqeq,
        List.getElem?_append_left (by omega : l' + 1 < α.length),
        List.getElem?_eq_getElem (by omega), hvend]
    have hr_mem : r ∈ SCLarge.fwdPaths G p_end v_end (m - l') :=
      (mem_fwdPaths_iff G).2 ⟨hr_head, hnd.sublist (List.drop_sublist _ _),
        isChain_drop G l' hch, hr_len, hr_idx1⟩
    have hr_last : r.getLastD p_end = q.getLastD p' := by
      have hne_r : r ≠ [] := Walks.ne_nil_of_head hr_head
      have hne_q : q ≠ [] := Walks.ne_nil_of_head ((mem_fwdPaths_iff G).1 hq).1
      rw [getLastD_eq_getElem hne_r, getLastD_eq_getElem hne_q]
      trans r[m - l' + 1]'(by omega)
      · congr 1; omega
      · simp only [hr_def, List.getElem_drop]; congr 1; omega
    simp only [fwdSet, mem_biUnion, mem_range, mem_image]
    exact ⟨m - l', by omega, r, hr_mem, hr_last⟩

private lemma retInt_bInt_tree_ind (d : ℕ) {c0 : ℝ} {K R : ℕ} (hR : 1 ≤ R)
    {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R)
    {O : Finset V} {W : V → ℝ} {a₀ x : V} (hadj0 : G.Adj a₀ x)
    {k : ℕ} (hk : k < nBat R θ) {u : List V} (hu : u ∈ rtPre G a₀ x (batAt R θ k).start)
    (hlive : liveAt G d c0 W O R θ a₀ x u k) :
    ∀ k' ≤ k,
      (0 < k' →
        IsTree G (retInt G R θ a₀ x u k') x ∧
        (∀ s < (batAt R θ k').start, vtx x u s ∈ retInt G R θ a₀ x u k') ∧
        vtx x u (batAt R θ k').start ∉ retInt G R θ a₀ x u k' ∧
        (∀ y ∈ retInt G R θ a₀ x u k',
          G.Adj (vtx x u (batAt R θ k').start) y → y = prd a₀ u (batAt R θ k').start)) ∧
      IsTree G (bInt G R θ a₀ x u k') x := by
  intro k' hk'
  induction k' with
  | zero =>
    refine ⟨fun h => absurd h (Nat.lt_irrefl 0), ?_⟩
    have h0lt : 0 < nBat R θ := by omega
    have hb0 := batAt_bounds hR hθ h0lt
    have hs0 : (batAt R θ 0).start = 0 := batAt_start_zero R hR θ h0lt
    have hchk0 := (hlive 0 (Nat.zero_le k)).2.2
    have hret0 : retInt G R θ a₀ x u 0 = ∅ := by simp [retInt]
    have hv0 : vtx x u 0 = x := by
      have hh := ((mem_rtPre_iff G).1 hu).1
      cases u with | nil => simp at hh | cons a rest => simp at hh; subst hh; simp [vtx]
    have hp0 : prd a₀ u 0 = a₀ := by simp [prd]
    have hbInt0 : bInt G R θ a₀ x u 0 = fwdSet G a₀ x (batAt R θ 0).dep := by
      simp [bInt, hret0, hs0, hv0, hp0]
    rw [hbInt0]; rw [hs0, hv0, hp0] at hchk0
    exact (isTree_fwdSet G hadj0 (by omega) hb0.2.2.2 hchk0.2.1).1
  | succ m ih =>
    obtain ⟨hIHm, hBm⟩ := ih (by omega)
    have hmlt : m < nBat R θ := by omega
    have hm1lt : m + 1 < nBat R θ := by omega
    have hbm := batAt_bounds hR hθ hmlt
    have hbm1 := batAt_bounds hR hθ hm1lt
    set tm := (batAt R θ m).start with htm
    set lm := (batAt R θ m).len with hlm
    set Tm := (batAt R θ m).dep with hTm
    set pm := prd a₀ u tm with hpm
    set vm := vtx x u tm with hvm
    set p_end := prd a₀ u (tm + lm) with hpend_def
    set v_end := vtx x u (tm + lm) with hvend_def
    set Fm := fwdSet G pm vm Tm with hFm
    set Dm := fwdSet G p_end v_end (Tm - lm) with hDm
    set Retm := retInt G R θ a₀ x u m with hRetm
    have hsucc_start : tm + lm = (batAt R θ (m + 1)).start := batAt_start_succ R hR θ hm1lt
    have htm_le : tm + lm ≤ (batAt R θ k).start := by
      rw [hsucc_start]; exact batAt_start_le R hR θ (by omega) hk
    have hchkm := (hlive m (by omega)).2.2
    have hchkm1 := (hlive (m + 1) hk').2.2
    have hulen : u.length = (batAt R θ k).start + 1 := ((mem_rtPre_iff G).1 hu).2.2.2.1
    have hpm_inc : pm ∈ insert a₀ Retm := by
      cases m with
      | zero => simp [hpm, htm, batAt_start_zero R hR θ (by omega), prd]
      | succ m' =>
        have hpos_tm : 0 < tm := by
          have h01 := batAt_start_succ R hR θ (by omega : 0 + 1 < nBat R θ)
          have hle := batAt_start_le R hR θ (by omega : 0 + 1 ≤ m' + 1) hmlt
          have hlen0 := (batAt_bounds hR hθ (by omega : 0 < nBat R θ)).1
          omega
        have hpm_vtx : pm = vtx x u (tm - 1) := by
          rw [hpm, prd_eq_getElem hpos_tm (by omega), vtx_eq_getElem (by omega)]
        exact mem_insert_of_mem (hpm_vtx ▸ (hIHm (Nat.succ_pos m')).2.1 (tm - 1) (by omega))
    set α := pm :: (u.drop tm).take (lm + 1) with hα_def
    have hα : α ∈ SCLarge.fwdPaths G pm vm lm := spine_mem_fwdPaths G hadj0 hu htm_le
    have hpend_eq : p_end = α[lm]'(by have := ((mem_fwdPaths_iff G).1 hα).2.2.2.1; omega) := by
      rw [hpend_def, prd_eq_getElem (by omega) (by omega)]
      trans α[(lm - 1) + 1]'(by have := ((mem_fwdPaths_iff G).1 hα).2.2.2.1; omega)
      · simp only [hα_def, List.getElem_cons_succ, List.getElem_take, List.getElem_drop]
        congr 1; omega
      · congr 1; omega
    have hvend_eq : v_end = α[lm + 1]'(by have := ((mem_fwdPaths_iff G).1 hα).2.2.2.1; omega) := by
      rw [hvend_def, vtx_eq_getElem (by omega)]
      simp only [hα_def, List.getElem_cons_succ, List.getElem_take, List.getElem_drop]
    have hDm_sub_Fm : Dm ⊆ Fm := by
      intro y hy
      simp only [hDm, fwdSet, mem_biUnion, mem_range, mem_image] at hy
      obtain ⟨j, hj, r, hr, hrlast⟩ := hy
      obtain ⟨hmem, hlast⟩ := fwdPaths_subtree_embed G hchkm hpm_inc hα hbm.1
        hpend_eq hvend_eq j (by omega) r hr
      simp only [hFm, fwdSet, mem_biUnion, mem_range, mem_image]
      exact ⟨lm + j, by omega, α ++ r.drop 2, hmem, by rw [hlast, hrlast]⟩
    have hDm_disj_Retm : Disjoint Dm Retm := by
      rw [Finset.disjoint_left]
      intro y hyD hyR
      simp only [hDm, fwdSet, mem_biUnion, mem_range, mem_image] at hyD
      obtain ⟨j, hj, r, hr, hrlast⟩ := hyD
      obtain ⟨hmem, hlast⟩ := fwdPaths_subtree_embed G hchkm hpm_inc hα hbm.1
        hpend_eq hvend_eq j (by omega) r hr
      have hnot := (hchkm.2.2 (lm + j) (by omega) (by omega) _ hmem).2.1
      rw [hlast, hrlast] at hnot; exact hnot (mem_insert_of_mem hyR)
    have hRetm1_eq : retInt G R θ a₀ x u (m + 1) = bInt G R θ a₀ x u m \ Dm := by
      have hstep : retInt G R θ a₀ x u (m + 1) = Retm ∪ (Fm \ Dm) := by
        unfold retInt; rw [Finset.range_add_one, Finset.biUnion_insert, Finset.union_comm]; rfl
      rw [hstep, bInt]
      ext y; simp only [mem_union, mem_sdiff]
      exact ⟨fun h => h.elim (fun hyR => ⟨Or.inl hyR, fun hD => Finset.disjoint_left.1 hDm_disj_Retm hD hyR⟩)
        (fun ⟨hyF, hyD⟩ => ⟨Or.inr hyF, hyD⟩),
        fun ⟨h1, hyD⟩ => h1.elim Or.inl (fun hyF => Or.inr ⟨hyF, hyD⟩)⟩
    have hadj_m : G.Adj pm vm := prd_adj_vtx_of_rtPre G hadj0 hu (by omega)
    have hFm_tree := isTree_fwdSet G hadj_m (by omega) hbm.2.2.2 hchkm.2.1
    have hpath_bInt_m : ∀ γ ∈ ipath G (bInt G R θ a₀ x u m) x,
        (γ ∈ ipath G Retm x) ∨
        (∃ γ₂, γ₂ <:+ γ ∧ γ₂ ∈ ipath G Fm vm ∧ (∀ w ∈ γ, w ∈ Dm → w ∈ γ₂)) := by
      intro γ hγ
      cases m with
      | zero =>
        right
        have hs0 : tm = 0 := batAt_start_zero R hR θ (by omega)
        have hv0 : vm = x := by
          have hh := ((mem_rtPre_iff G).1 hu).1
          cases u with | nil => simp at hh | cons a rest => simp at hh; subst hh; simp [hvm, hs0, vtx]
        have hret0 : Retm = ∅ := by simp [hRetm, retInt]
        have hb0 : bInt G R θ a₀ x u 0 = Fm := by unfold bInt; rw [← hRetm, hret0, empty_union]
        rw [hb0, ← hv0] at hγ
        exact ⟨γ, List.suffix_refl γ, hγ, fun w hw _ => hw⟩
      | succ m' =>
        have hIHm' := hIHm (Nat.succ_pos m')
        have hdisj : Disjoint Retm Fm := by
          rw [Finset.disjoint_left]
          intro y hyR hyF
          simp only [hFm, fwdSet, mem_biUnion, mem_range, mem_image] at hyF
          obtain ⟨j, hj, q, hq, hqlast⟩ := hyF
          cases j with
          | zero =>
            obtain ⟨hh, _, _, hlen, h1⟩ := (mem_fwdPaths_iff G).1 hq
            have hy_eq : y = vm := by
              rcases q with _ | ⟨a, _ | ⟨b, rest⟩⟩
              · simp at hlen
              · simp at hlen
              · simp at hh h1 hlen; subst hh; subst h1; simpa [hlen] using hqlast.symm
            exact hIHm'.2.2.1 (hy_eq ▸ hyR)
          | succ j' =>
            have hnot := (hchkm.2.2 (j' + 1) (by omega) (by omega) q hq).2.1
            rw [hqlast] at hnot; exact hnot (mem_insert_of_mem hyR)
        have hbridge : ∀ y₁ ∈ Retm, ∀ y₂ ∈ Fm, G.Adj y₁ y₂ → y₁ = pm ∧ y₂ = vm := by
          intro y₁ hy₁ y₂ hy₂ hadj12
          simp only [hFm, fwdSet, mem_biUnion, mem_range, mem_image] at hy₂
          obtain ⟨j, hj, q, hq, hqlast⟩ := hy₂
          cases j with
          | zero =>
            obtain ⟨hh, _, _, hlen, h1⟩ := (mem_fwdPaths_iff G).1 hq
            have hy2eq : y₂ = vm := by
              rcases q with _ | ⟨a, _ | ⟨b, rest⟩⟩
              · simp at hlen
              · simp at hlen
              · simp at hh h1 hlen; subst hh; subst h1; simpa [hlen] using hqlast.symm
            exact ⟨hIHm'.2.2.2 y₁ hy₁ (hy2eq ▸ hadj12.symm), hy2eq⟩
          | succ j' =>
            exfalso
            have hno := (hchkm.2.2 (j' + 1) (by omega) (by omega) q hq).2.2 y₁ (mem_insert_of_mem hy₁)
            exact hno (hqlast.symm ▸ hadj12.symm)
        have hpm_ret : pm ∈ Retm := by
          have hpos_tm : 0 < tm := by
            have h01 := batAt_start_succ R hR θ (by omega : 0 + 1 < nBat R θ)
            have hle := batAt_start_le R hR θ (by omega : 0 + 1 ≤ m' + 1) hmlt
            have hlen0 := (batAt_bounds hR hθ (by omega : 0 < nBat R θ)).1
            omega
          have hpm_vtx : pm = vtx x u (tm - 1) := by
            rw [hpm, prd_eq_getElem hpos_tm (by omega), vtx_eq_getElem (by omega)]
          exact hpm_vtx ▸ hIHm'.2.1 (tm - 1) (by omega)
        rcases (isTree_glue G hIHm'.1 hFm_tree.1 hdisj hpm_ret hadj_m hbridge).2 γ hγ with
            h1 | ⟨γ₁, γ₂, hγeq, h1, _, h2⟩
        · exact Or.inl h1
        · right
          refine ⟨γ₂, ⟨γ₁, hγeq.symm⟩, h2, fun w hw hwD => ?_⟩
          rw [hγeq] at hw
          rcases List.mem_append.1 hw with hw1 | hw2
          · exact absurd (((mem_ipath_iff G).1 h1).2.2.2 w hw1)
              (Finset.disjoint_left.1 hDm_disj_Retm hwD)
          · exact hw2
    have hx_not_Dm : x ∉ Dm := by
      cases m with
      | zero =>
        have hs0 : tm = 0 := batAt_start_zero R hR θ (by omega)
        have hv0 : vm = x := by
          have hh := ((mem_rtPre_iff G).1 hu).1
          cases u with | nil => simp at hh | cons a rest => simp at hh; subst hh; simp [hvm, hs0, vtx]
        have h0 : [pm, vm] ∈ SCLarge.fwdPaths G pm vm 0 := fwdPaths_zero G hadj_m
        have heq := mem_dropSub_iff G hchkm hpm_inc hbm.1 (by omega) hbm.2.2.2 hα
          hpend_eq hvend_eq (by omega : 0 < Tm) h0
        have hx_last : ([pm, vm] : List V).getLastD pm = x := by simp [hv0]
        rw [hx_last] at heq; rw [heq]
        rintro ⟨t, ht⟩
        have := congrArg List.length ht
        have hαlen := ((mem_fwdPaths_iff G).1 hα).2.2.2.1
        simp [hαlen] at this; omega
      | succ m' =>
        exact fun hxD => Finset.disjoint_left.1 hDm_disj_Retm hxD (hIHm (Nat.succ_pos m')).1.1
    have hRetm1_tree : IsTree G (retInt G R θ a₀ x u (m + 1)) x := by
      rw [hRetm1_eq]
      refine isTree_prune G hBm Finset.sdiff_subset (mem_sdiff.2 ⟨hBm.1, hx_not_Dm⟩) ?_
      intro γ hγ hlast_mem w hw
      refine mem_sdiff.2 ⟨((mem_ipath_iff G).1 hγ).2.2.2 w hw, fun hwD => ?_⟩
      have hlast_notD : γ.getLastD x ∉ Dm := (mem_sdiff.1 hlast_mem).2
      rcases hpath_bInt_m γ hγ with h1 | ⟨γ₂, ⟨γ₁, hγeq⟩, hγ2, hw_in⟩
      · exact Finset.disjoint_left.1 hDm_disj_Retm hwD (((mem_ipath_iff G).1 h1).2.2.2 w hw)
      · have hw2 : w ∈ γ₂ := hw_in w hw hwD
        obtain ⟨j₂, hj2T, hq2⟩ := hFm_tree.2 γ₂ hγ2
        have hγ2_ne : γ₂ ≠ [] := Walks.ne_nil_of_head ((mem_ipath_iff G).1 hγ2).1
        have hlast_eq : (pm :: γ₂).getLastD pm = γ.getLastD x := by
          have hne_γ : γ ≠ [] := Walks.ne_nil_of_head ((mem_ipath_iff G).1 hγ).1
          rw [Walks.getLastD_eq_iff (List.cons_ne_nil _ _), List.getLast?_cons_of_ne_nil hγ2_ne,
            ← List.getLast?_append_of_ne_nil γ₁ hγ2_ne, hγeq, ← Walks.getLastD_eq_iff hne_γ]
        rw [List.mem_iff_getElem] at hw2
        obtain ⟨idx, hidx, rfl⟩ := hw2
        have hq2len : (pm :: γ₂).length = j₂ + 2 := ((mem_fwdPaths_iff G).1 hq2).2.2.2.1
        have hpre_q : (pm :: γ₂).take (idx + 2) ∈ SCLarge.fwdPaths G pm vm idx :=
          fwdPaths_take G hq2 (by simp at hq2len; omega)
        have hpre_last : ((pm :: γ₂).take (idx + 2)).getLastD pm = γ₂[idx]'hidx := by
          rw [getLastD_eq_getElem (by simp)]
          have hlt : ((pm :: γ₂).take (idx + 2)).length = idx + 2 := by
            rw [List.length_take]; simp; omega
          trans ((pm :: γ₂).take (idx + 2))[idx + 1]'(by omega)
          · congr 1; omega
          · rw [List.getElem_take]; rfl
        have hα_pre_w : α <+: (pm :: γ₂).take (idx + 2) :=
          (mem_dropSub_iff G hchkm hpm_inc hbm.1 (by omega) hbm.2.2.2 hα
            hpend_eq hvend_eq (by simp at hq2len; omega) hpre_q).1 (hpre_last.symm ▸ hwD)
        have hend_D : (pm :: γ₂).getLastD pm ∈ Dm :=
          (mem_dropSub_iff G hchkm hpm_inc hbm.1 (by omega) hbm.2.2.2 hα
            hpend_eq hvend_eq hj2T hq2).2 (hα_pre_w.trans (List.take_prefix _ _))
        exact hlast_notD (hlast_eq ▸ hend_D)
    have hRetm1_vtx : ∀ s < (batAt R θ (m + 1)).start, vtx x u s ∈ retInt G R θ a₀ x u (m + 1) := by
      intro s hs; rw [← hsucc_start] at hs
      by_cases hsm : s < tm
      · have hmpos : 0 < m := by
          cases m with
          | zero => rw [htm, batAt_start_zero R hR θ (by omega)] at hsm; omega
          | succ m' => exact Nat.succ_pos m'
        have hmem := (hIHm hmpos).2.1 s hsm
        rw [hRetm1_eq]
        exact mem_sdiff.2 ⟨mem_union_left _ hmem,
          fun hD => Finset.disjoint_left.1 hDm_disj_Retm hD hmem⟩
      · have hq_s : α.take (s - tm + 2) ∈ SCLarge.fwdPaths G pm vm (s - tm) :=
          fwdPaths_take G hα (by omega)
        have hq_last : (α.take (s - tm + 2)).getLastD pm = vtx x u s := by
          have hαlen := ((mem_fwdPaths_iff G).1 hα).2.2.2.1
          have hnet : α.take (s - tm + 2) ≠ [] := by
            intro he; have := congrArg List.length he
            rw [List.length_take, hαlen, List.length_nil] at this; omega
          rw [getLastD_eq_getElem hnet]
          have hlt : (α.take (s - tm + 2)).length = s - tm + 2 := by rw [List.length_take, hαlen]; omega
          trans (α.take (s - tm + 2))[s - tm + 1]'(by omega)
          · congr 1; omega
          · rw [List.getElem_take]
            simp only [hα_def, List.getElem_cons_succ, List.getElem_take, List.getElem_drop,
              vtx_eq_getElem (by omega : s < u.length)]
            congr 1; omega
        have hmemF : vtx x u s ∈ Fm := by
          simp only [hFm, fwdSet, mem_biUnion, mem_range, mem_image]
          exact ⟨s - tm, by omega, α.take (s - tm + 2), hq_s, hq_last⟩
        have hnotD : vtx x u s ∉ Dm := by
          rw [← hq_last, mem_dropSub_iff G hchkm hpm_inc hbm.1 (by omega) hbm.2.2.2 hα
            hpend_eq hvend_eq (by omega) hq_s]
          rintro ⟨t, ht⟩
          have h1 := congrArg List.length ht
          have h2 := ((mem_fwdPaths_iff G).1 hα).2.2.2.1
          have h3 := ((mem_fwdPaths_iff G).1 hq_s).2.2.2.1
          simp [h2, h3] at h1; omega
        rw [hRetm1_eq]; exact mem_sdiff.2 ⟨mem_union_right _ hmemF, hnotD⟩
    have hv_end_in_Dm : v_end ∈ Dm := by
      have hαlast : α.getLastD pm = v_end := by
        have hαne := Walks.ne_nil_of_head ((mem_fwdPaths_iff G).1 hα).1
        have hαlen := ((mem_fwdPaths_iff G).1 hα).2.2.2.1
        rw [getLastD_eq_getElem hαne, hvend_eq]; congr 1; omega
      rw [← hαlast]
      exact (mem_dropSub_iff G hchkm hpm_inc hbm.1 (by omega) hbm.2.2.2 hα
        hpend_eq hvend_eq (by omega) hα).2 (List.prefix_refl α)
    have hRetm1_not_vend : vtx x u (batAt R θ (m + 1)).start ∉ retInt G R θ a₀ x u (m + 1) := by
      rw [← hsucc_start, hRetm1_eq, mem_sdiff]; exact fun h => h.2 hv_end_in_Dm
    have hRetm1_adj : ∀ y ∈ retInt G R θ a₀ x u (m + 1),
        G.Adj (vtx x u (batAt R θ (m + 1)).start) y → y = prd a₀ u (batAt R θ (m + 1)).start := by
      intro y hy hadj_y; rw [← hsucc_start] at hadj_y ⊢
      rw [hRetm1_eq, mem_sdiff, bInt, mem_union] at hy
      have hαlast : α.getLastD pm = v_end := by
        have hαne := Walks.ne_nil_of_head ((mem_fwdPaths_iff G).1 hα).1
        have hαlen := ((mem_fwdPaths_iff G).1 hα).2.2.2.1
        rw [getLastD_eq_getElem hαne, hvend_eq]; congr 1; omega
      rcases hy.1 with hyR | hyF
      · exfalso
        exact (hchkm.2.2 lm hbm.1 (by omega) α hα).2.2 y (mem_insert_of_mem hyR) (hαlast.symm ▸ hadj_y)
      · simp only [fwdSet, mem_biUnion, mem_range, mem_image] at hyF
        obtain ⟨jy, hjyT, qy, hqy, hqylast⟩ := hyF
        rcases fwdSet_adj_classify G hbm.2.2.2 hchkm.2.1 (by omega) hjyT hα hqy
          (by rw [hαlast, hqylast]; exact hadj_y) with hcase | hcase
        · exfalso
          exact hy.2 ((mem_dropSub_iff G hchkm hpm_inc hbm.1 (by omega) hbm.2.2.2 hα
            hpend_eq hvend_eq hjyT hqy).2 ⟨[qy.getLastD pm], hcase.symm⟩ |> fun h => hqylast ▸ h)
        · have hqylen := ((mem_fwdPaths_iff G).1 hqy).2.2.2.1
          have hαlen := ((mem_fwdPaths_iff G).1 hα).2.2.2.1
          have hlen_c := congrArg List.length hcase; simp [hqylen, hαlen] at hlen_c
          have hqyne := Walks.ne_nil_of_head ((mem_fwdPaths_iff G).1 hqy).1
          have hqy_eq : qy = α.take (lm + 1) := by
            have := congrArg List.dropLast hcase
            rw [List.dropLast_concat, List.dropLast_eq_take, hαlen] at this; exact this.symm
          rw [← hqylast, getLastD_eq_getElem hqyne, ← hpend_def, hpend_eq]
          trans qy[lm]'(by omega)
          · congr 1; omega
          · simp only [hqy_eq, List.getElem_take]
    have hadj_m1 : G.Adj p_end v_end := prd_adj_vtx_of_rtPre G hadj0 hu htm_le
    have hFm1_tree := isTree_fwdSet G (hsucc_start ▸ hadj_m1) (by omega) hbm1.2.2.2 hchkm1.2.1
    have hdisj1 : Disjoint (retInt G R θ a₀ x u (m + 1))
        (fwdSet G (prd a₀ u (batAt R θ (m + 1)).start) (vtx x u (batAt R θ (m + 1)).start)
          (batAt R θ (m + 1)).dep) := by
      rw [Finset.disjoint_left]
      intro y hyR hyF
      simp only [fwdSet, mem_biUnion, mem_range, mem_image] at hyF
      obtain ⟨j, hj, q, hq, hqlast⟩ := hyF
      cases j with
      | zero =>
        obtain ⟨hh, _, _, hlen, h1⟩ := (mem_fwdPaths_iff G).1 hq
        have hy_eq : y = vtx x u (batAt R θ (m + 1)).start := by
          rcases q with _ | ⟨a, _ | ⟨b, rest⟩⟩
          · simp at hlen
          · simp at hlen
          · simp at hh h1 hlen; subst hh; subst h1; simpa [hlen] using hqlast.symm
        exact hRetm1_not_vend (hy_eq ▸ hyR)
      | succ j' =>
        have hnot := (hchkm1.2.2 (j' + 1) (by omega) (by omega) q hq).2.1
        rw [hqlast] at hnot; exact hnot (mem_insert_of_mem hyR)
    have hpend_ret : prd a₀ u (batAt R θ (m + 1)).start ∈ retInt G R θ a₀ x u (m + 1) := by
      have hpos : 0 < (batAt R θ (m + 1)).start := by rw [← hsucc_start]; omega
      have heq : prd a₀ u (batAt R θ (m + 1)).start = vtx x u ((batAt R θ (m + 1)).start - 1) := by
        rw [prd_eq_getElem hpos (by omega), vtx_eq_getElem (by omega)]
      exact heq ▸ hRetm1_vtx _ (by omega)
    have hbridge1 : ∀ y₁ ∈ retInt G R θ a₀ x u (m + 1),
        ∀ y₂ ∈ fwdSet G (prd a₀ u (batAt R θ (m + 1)).start) (vtx x u (batAt R θ (m + 1)).start)
          (batAt R θ (m + 1)).dep,
        G.Adj y₁ y₂ → y₁ = prd a₀ u (batAt R θ (m + 1)).start ∧
          y₂ = vtx x u (batAt R θ (m + 1)).start := by
      intro y₁ hy₁ y₂ hy₂ hadj12
      simp only [fwdSet, mem_biUnion, mem_range, mem_image] at hy₂
      obtain ⟨j, hj, q, hq, hqlast⟩ := hy₂
      cases j with
      | zero =>
        obtain ⟨hh, _, _, hlen, h1⟩ := (mem_fwdPaths_iff G).1 hq
        have hy2eq : y₂ = vtx x u (batAt R θ (m + 1)).start := by
          rcases q with _ | ⟨a, _ | ⟨b, rest⟩⟩
          · simp at hlen
          · simp at hlen
          · simp at hh h1 hlen; subst hh; subst h1; simpa [hlen] using hqlast.symm
        exact ⟨hRetm1_adj y₁ hy₁ (hy2eq ▸ hadj12.symm), hy2eq⟩
      | succ j' =>
        exfalso
        exact (hchkm1.2.2 (j' + 1) (by omega) (by omega) q hq).2.2 y₁ (mem_insert_of_mem hy₁)
          (hqlast.symm ▸ hadj12.symm)
    refine ⟨fun _ => ⟨hRetm1_tree, hRetm1_vtx, hRetm1_not_vend, hRetm1_adj⟩, ?_⟩
    exact (isTree_glue G hRetm1_tree hFm1_tree.1 hdisj1 hpend_ret (hsucc_start ▸ hadj_m1) hbridge1).1

/-- Descendant `(J11)` forward subtree uniqueness and exact depth identity `q.length - 1 = γ_in.length - 1 - i`. -/
private lemma fwdSub_uniq_and_len (d : ℕ) {c0 : ℝ} {K R : ℕ} (hR : 1 ≤ R)
    {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R)
    {O : Finset V} {W : V → ℝ} {a₀ x : V} (hadj0 : G.Adj a₀ x)
    {k : ℕ} (hk : k < nBat R θ) {u : List V} (hu : u ∈ rtPre G a₀ x (batAt R θ k).start)
    (hlive : liveAt G d c0 W O R θ a₀ x u k)
    {γ_in : List V} (hγin : γ_in ∈ ipath G (bInt G R θ a₀ x u k) (vtx x u (batAt R θ k).start))
    {i : ℕ} (hi : i ∈ Icc 1 (batAt R θ k).len)
    {w : List V} (hw : w ∈ extSet G a₀ x u i) :
    let st := (batAt R θ k).start
    let r_b := vtx x u st
    let I_w := fwdSet G (vtx x w (st + i - 1)) (vtx x w (st + i)) ((batAt R θ k).dep - i)
    let r_w := vtx x w (st + i)
    (∀ q₁ ∈ ipath G I_w r_w, ∀ q₂ ∈ ipath G I_w r_w, q₁.getLastD r_w = q₂.getLastD r_w → q₁ = q₂) ∧
    (∀ q ∈ ipath G I_w r_w, q.getLastD r_w = γ_in.getLastD r_b → q.length - 1 = γ_in.length - 1 - i) := by
  intro st r_b I_w r_w
  set p_w := vtx x w (st + i - 1) with hpw_def
  set p_b := prd a₀ u st with hpb_def
  have hbk := batAt_bounds hR hθ hk
  have hi1 : 1 ≤ i := (mem_Icc.1 hi).1
  have hilen : i ≤ (batAt R θ k).len := (mem_Icc.1 hi).2
  have hulen : u.length = st + 1 := ((mem_rtPre_iff G).1 hu).2.2.2.1
  have hw_mem : w ∈ rtPre G a₀ x (st + i) := by
    have h1 := (mem_filter.1 hw).1; rwa [hulen, Nat.add_sub_cancel] at h1
  have huw : u <+: w := (mem_filter.1 hw).2
  have hwlen : w.length = st + i + 1 := ((mem_rtPre_iff G).1 hw_mem).2.2.2.1
  have hrb_eq : vtx x w st = r_b := by
    obtain ⟨t, rfl⟩ := huw
    change (u ++ t).getD st x = u.getD st x
    rw [List.getD_eq_getElem _ _ (by simp; omega : st < (u ++ t).length),
      List.getD_eq_getElem _ _ (by omega : st < u.length),
      List.getElem_append_left (by omega : st < u.length)]
  have hpb_eq : prd a₀ w st = p_b := by
    rw [hpb_def]; unfold prd; split_ifs with hs0
    · rfl
    · obtain ⟨t, rfl⟩ := huw
      rw [List.getD_eq_getElem _ _ (by simp; omega : st - 1 < (u ++ t).length),
        List.getD_eq_getElem _ _ (by omega : st - 1 < u.length),
        List.getElem_append_left (by omega : st - 1 < u.length)]
  have hpw_prd : p_w = prd a₀ w (st + i) := by
    rw [hpw_def, vtx_eq_getElem (by omega), prd_eq_getElem (by omega) (by omega)]
  have hadj_w : G.Adj p_w r_w := hpw_prd ▸ prd_adj_vtx_of_rtPre G hadj0 hw_mem le_rfl
  obtain ⟨hIHk, hBk⟩ := retInt_bInt_tree_ind G d hR hθ hadj0 hk hu hlive k le_rfl
  have hpb_inc : p_b ∈ insert a₀ (retInt G R θ a₀ x u k) := by
    cases k with
    | zero => simp [p_b, st, batAt_start_zero R hR θ (by omega), prd]
    | succ k' =>
      have hpos_st : 0 < st := by
        have h01 := batAt_start_succ R hR θ (by omega : 0 + 1 < nBat R θ)
        have hle := batAt_start_le R hR θ (by omega : 0 + 1 ≤ k' + 1) hk
        have hlen0 := (batAt_bounds hR hθ (by omega : 0 < nBat R θ)).1
        change 0 < (batAt R θ (k' + 1)).start
        omega
      have heq : p_b = vtx x u (st - 1) := by
        rw [hpb_def, prd_eq_getElem hpos_st (by omega), vtx_eq_getElem (by omega)]
      exact mem_insert_of_mem (heq ▸ (hIHk (Nat.succ_pos k')).2.1 (st - 1) (by omega))
  have hchk := (hlive k le_rfl).2.2
  set α := p_b :: (w.drop st).take (i + 1) with hα_def
  have hα : α ∈ SCLarge.fwdPaths G p_b r_b i := by
    simpa [hpb_eq, hrb_eq, hα_def] using spine_mem_fwdPaths G hadj0 hw_mem (t₀ := st) (len := i) le_rfl
  have hαlen : α.length = i + 2 := ((mem_fwdPaths_iff G).1 hα).2.2.2.1
  have hpw_α : p_w = α[i]'(by omega) := by
    rw [hpw_def, vtx_eq_getElem (by omega)]
    trans α[(i - 1) + 1]'(by omega)
    · simp only [hα_def, List.getElem_cons_succ, List.getElem_take, List.getElem_drop]
      congr 1; omega
    · congr 1; omega
  have hrw_α : r_w = α[i + 1]'(by omega) := by
    rw [show r_w = vtx x w (st + i) from rfl, vtx_eq_getElem (by omega)]
    simp only [hα_def, List.getElem_cons_succ, List.getElem_take, List.getElem_drop]
  have hinj_w : ∀ j₁ ≤ (batAt R θ k).dep - i, ∀ j₂ ≤ (batAt R θ k).dep - i,
      ∀ q₁ ∈ SCLarge.fwdPaths G p_w r_w j₁, ∀ q₂ ∈ SCLarge.fwdPaths G p_w r_w j₂,
      q₁.getLastD p_w = q₂.getLastD p_w → q₁ = q₂ := by
    intro j₁ hj₁ j₂ hj₂ q₁ hq₁ q₂ hq₂ hlast
    obtain ⟨he₁, hl₁⟩ := fwdPaths_subtree_embed G hchk hpb_inc hα hi1 hpw_α hrw_α j₁ (by omega) q₁ hq₁
    obtain ⟨he₂, hl₂⟩ := fwdPaths_subtree_embed G hchk hpb_inc hα hi1 hpw_α hrw_α j₂ (by omega) q₂ hq₂
    have heq := hchk.2.1 (i + j₁) (by omega) (i + j₂) (by omega) _ he₁ _ he₂ (by rw [hl₁, hl₂, hlast])
    have hdrop : q₁.drop 2 = q₂.drop 2 := List.append_cancel_left heq
    have htake : ∀ {j} {q : List V}, q ∈ SCLarge.fwdPaths G p_w r_w j → q.take 2 = [p_w, r_w] := by
      intro j q hq
      obtain ⟨hh, _, _, hlen, h1⟩ := (mem_fwdPaths_iff G).1 hq
      rcases q with _ | ⟨a, _ | ⟨b, rest⟩⟩
      · simp at hlen
      · simp at hlen
      · simp at hh h1; subst hh; subst h1; rfl
    rw [← List.take_append_drop 2 q₁, ← List.take_append_drop 2 q₂, htake hq₁, htake hq₂, hdrop]
  have hTw := isTree_fwdSet G hadj_w (by omega) le_rfl hinj_w
  refine ⟨hTw.1.2.2, fun q hq hqlast => ?_⟩
  obtain ⟨j, hj, hqp⟩ := hTw.2 q hq
  obtain ⟨he, hl⟩ := fwdPaths_subtree_embed G hchk hpb_inc hα hi1 hpw_α hrw_α j (by omega) _ hqp
  obtain ⟨htail, htaillen, htaillast⟩ := fwdPaths_tail_mem_ipath G (D := (batAt R θ k).dep)
    (by omega : i + j < (batAt R θ k).dep) he
  have htail_bInt : (α ++ (p_w :: q).drop 2).tail ∈ ipath G (bInt G R θ a₀ x u k) r_b := by
    have h1 := (mem_ipath_iff G).1 htail
    exact (mem_ipath_iff G).2 ⟨h1.1, h1.2.1, h1.2.2.1, fun y hy => mem_union_right _ (h1.2.2.2 y hy)⟩
  have hqne : q ≠ [] := Walks.ne_nil_of_head ((mem_ipath_iff G).1 hq).1
  have hpq_last : (p_w :: q).getLastD p_w = q.getLastD r_w := by
    rw [Walks.getLastD_eq_iff (List.cons_ne_nil _ _), List.getLast?_cons_of_ne_nil hqne,
      ← Walks.getLastD_eq_iff hqne]
  have htail_eq : (α ++ (p_w :: q).drop 2).tail = γ_in :=
    isTree_reroot_uniq G hBk _ htail_bInt γ_in hγin (by rw [htaillast, hl, hpq_last, hqlast])
  have hqlen : q.length = j + 1 := by
    have := ((mem_fwdPaths_iff G).1 hqp).2.2.2.1; simp at this; omega
  have hγlen : γ_in.length = i + j + 1 := by rw [← htail_eq]; exact htaillen
  omega

end BatchGeom

end CoefD4Aux

/-! ## Section 5: Main theorem `N.coef_d4_proof` -/

open CoefD4Aux

/-- **[COEF-D4]** (`N.coef_d4`, `overlap.md` §3.2). -/
theorem N.coef_d4_proof {d : ℕ} (hd : 2 ≤ d) (hProv : CoefProvStmt d) (hD5 : CoefD5Stmt d) :
    D4ProvStmt d := by
  have hd1 : (1 : ℝ) < d := by exact_mod_cast (show 1 < d by omega)
  have hd0 : (0 : ℝ) < d := by linarith
  have hlogd : 0 < Real.log (d : ℝ) := Real.log_pos hd1
  have hδ : 0 < deltaBeta d := deltaBeta_pos hd
  have hβmul : (lamc d / (1 + lamc d)) * (d : ℝ) ^ (deltaBeta d / 4) < 1 :=
    beta_mul_rpow_lt_one hd
  intro lamLo hlo
  obtain ⟨C_θ, hCθ, HD5_Cb⟩ := hD5 lamLo hlo
  obtain ⟨ρ, hρ, HProv_b⟩ := hProv lamLo hlo
  refine ⟨ρ, hρ, fun b hb2 hbρ => ?_⟩
  obtain ⟨h₀, C_h2, K_h2, K_wk, hCh2, hKh2, hKwk, HProv_ε⟩ := HProv_b b hb2 hbρ
  obtain ⟨L₀, HProv_L⟩ := HProv_ε (deltaBeta d / 4) (by positivity) hβmul
  -- Choose the single block height `L ≥ max 1 L₀` absorbing `K_wk * C_θ / (log d * √L) ≤ δ_β / 4`
  set A_L : ℝ := 4 * K_wk * C_θ / (deltaBeta d * Real.log (d : ℝ)) with hAL_def
  set L : ℕ := max (max 1 L₀) (⌈A_L ^ 2⌉₊ + 1) with hL_def
  have hL1 : 1 ≤ L := le_trans (le_max_left 1 L₀) (le_max_left _ _)
  have hLL0 : L₀ ≤ L := le_trans (le_max_right 1 L₀) (le_max_left _ _)
  have hL_rate : K_wk * C_θ / (Real.log (d : ℝ) * Real.sqrt L) ≤ deltaBeta d / 4 := by
    have hL_ge : A_L ^ 2 < (L : ℝ) := by
      have h1 : (⌈A_L ^ 2⌉₊ + 1 : ℕ) ≤ L := le_max_right _ _
      have h2 : A_L ^ 2 ≤ (⌈A_L ^ 2⌉₊ : ℝ) := Nat.le_ceil _
      have h3 : ((⌈A_L ^ 2⌉₊ : ℝ) + 1) ≤ (L : ℝ) := by exact_mod_cast h1
      linarith
    have hAL0 : 0 ≤ A_L := by unfold A_L; positivity
    have hsqrtL : A_L ≤ Real.sqrt L := by
      rw [← Real.sqrt_sq hAL0]
      exact Real.sqrt_le_sqrt hL_ge.le
    have hsqrtL_pos : 0 < Real.sqrt L := Real.sqrt_pos.2 (by exact_mod_cast (show 0 < L by omega))
    rw [div_le_iff₀ (mul_pos hlogd hsqrtL_pos)]
    have h1 : A_L * (deltaBeta d * Real.log (d : ℝ)) = 4 * K_wk * C_θ := by
      rw [hAL_def]; field_simp [hδ.ne', hlogd.ne']
    have h2 : A_L * (deltaBeta d * Real.log (d : ℝ)) ≤
        Real.sqrt L * (deltaBeta d * Real.log (d : ℝ)) :=
      mul_le_mul_of_nonneg_right hsqrtL (mul_nonneg hδ.le hlogd.le)
    linarith
  obtain ⟨CH, C_wk, hCH, hCwk, P, hHBV, hW⟩ := HProv_L L hLL0
  refine ⟨CH, hCH, P, hHBV, ?_⟩
  -- Prove `D4TreeFor d lamLo P`
  intro Cb hCb
  obtain ⟨c0s, hc0s, HD5_c0⟩ := HD5_Cb Cb hCb
  refine ⟨c0s, hc0s, fun c0 hc0 hc0s' K => ?_⟩
  obtain ⟨R0s, HD5_R0⟩ := HD5_c0 c0 hc0 hc0s' K h₀ C_h2 K_h2 hCh2 hKh2
  set A_R : ℝ := 8 * K_wk * C_θ / (deltaBeta d * Real.log (d : ℝ)) with hAR_def
  refine ⟨max R0s (max 1 (⌈A_R ^ 2⌉₊ + 1)), fun R0 hR0 => ?_⟩
  have hR0_d5 : R0s ≤ R0 := (le_max_left _ _).trans hR0
  obtain ⟨Cs, c3, C3, Cbias, Kt, hCs, hc3, hCbias, hKt, HD5_ζε⟩ := HD5_R0 R0 hR0_d5
  refine ⟨Cs, c3, C3, Cbias, Kt, hCs, hc3, hCbias, hKt, fun ζ ε hζ hε => ?_⟩
  set ζ' : ℝ := min ζ (deltaBeta d / 8) with hζ'_def
  set ε' : ℝ := min ε (deltaBeta d / 8) with hε'_def
  have hζ'0 : 0 < ζ' := lt_min hζ (by positivity)
  have hζ'le : ζ' ≤ ζ := min_le_left _ _
  have hζ'cap : ζ' ≤ deltaBeta d / 8 := min_le_right _ _
  have hε'0 : 0 < ε' := lt_min hε (by positivity)
  have hε'le : ε' ≤ ε := min_le_left _ _
  have hε'cap : ε' ≤ deltaBeta d / 8 := min_le_right _ _
  obtain ⟨C_d5, Cp, hCd5, HD5_inst⟩ := HD5_ζε ζ' ε' hζ'0 hε'0
  set q : ℝ := (d : ℝ) ^ (-(deltaBeta d / 4)) with hq_def
  have hq0 : 0 ≤ q := Real.rpow_nonneg hd0.le _
  have hq1 : q < 1 := by
    rw [hq_def, ← Real.rpow_zero (d : ℝ)]
    exact Real.rpow_lt_rpow_of_exponent_lt hd1 (by linarith)
  set M_rw : ℝ := C_d5 * (1 + C_wk * Real.exp (K_wk * C_θ) * ((d : ℝ) + 1) * (1 - q)⁻¹ ^ 2) with hMrw_def
  have hMrw0 : 0 ≤ M_rw := by
    have h1q : 0 < 1 - q := by linarith
    positivity
  set C_out : ℝ := max C_d5 (((d : ℝ) + 1) * M_rw) with hCout_def
  have hCout0 : 0 ≤ C_out := le_max_of_le_left hCd5
  have hCout_d5 : C_d5 ≤ C_out := le_max_left _ _
  have hCout_rw : ((d : ℝ) + 1) * M_rw ≤ C_out := le_max_right _ _
  refine ⟨C_out, Cp, hCout0, ?_⟩
  intro V _ _ G _ hdeg sl lam O W a₀ x hRow hR0R θ hθ
  let R : ℕ := SCBatches.Rsc G d c0 W x
  have hR1 : 1 ≤ R := le_trans (le_trans (le_max_left 1 _) (le_max_right R0s _)) (hR0.trans hR0R)
  have hR_rate : K_wk * C_θ / (Real.log (d : ℝ) * Real.sqrt R) ≤ deltaBeta d / 8 := by
    have hR_ge : A_R ^ 2 < (R : ℝ) := by
      have h1 : (⌈A_R ^ 2⌉₊ + 1 : ℕ) ≤ R :=
        le_trans (le_trans (le_max_right 1 _) (le_max_right R0s _)) (hR0.trans hR0R)
      have h2 : A_R ^ 2 ≤ (⌈A_R ^ 2⌉₊ : ℝ) := Nat.le_ceil _
      have h3 : ((⌈A_R ^ 2⌉₊ : ℝ) + 1) ≤ (R : ℝ) := by exact_mod_cast h1
      linarith
    have hAR0 : 0 ≤ A_R := by unfold A_R; positivity
    have hsqrtR : A_R ≤ Real.sqrt R := by
      rw [← Real.sqrt_sq hAR0]
      exact Real.sqrt_le_sqrt hR_ge.le
    have hsqrtR_pos : 0 < Real.sqrt R := Real.sqrt_pos.2 (by exact_mod_cast (show 0 < R by omega))
    rw [div_le_iff₀ (mul_pos hlogd hsqrtR_pos)]
    have h1 : A_R * (deltaBeta d * Real.log (d : ℝ)) = 8 * K_wk * C_θ := by
      rw [hAR_def]; field_simp [hδ.ne', hlogd.ne']
    have h2 : A_R * (deltaBeta d * Real.log (d : ℝ)) ≤
        Real.sqrt R * (deltaBeta d * Real.log (d : ℝ)) :=
      mul_le_mul_of_nonneg_right hsqrtR (mul_nonneg hδ.le hlogd.le)
    linarith
  obtain ⟨HD5_1, HD5_2⟩ := HD5_inst V G hdeg sl lam O W a₀ x hRow hR0R θ hθ
  constructor
  · -- (1) Live batch trees and descendant `(J11)` subtrees
    intro k hk u hu hlive γ_in hγin
    obtain ⟨tl, htl_ok, htl_cnt, hD5_1a, hD5_1b⟩ := HD5_1 k hk u hu hlive γ_in hγin
    refine ⟨tl, htl_ok, fun s => (htl_cnt s).trans
      (mul_le_mul_of_nonneg_right hCout_d5 (by positivity)), ?_, ?_⟩
    · -- (1a) Full batch tree `bInt`
      intro a0 wv
      dsimp only
      intro _ ha0w σ hσ
      let I := SCBatches.bInt G R θ a₀ x u k
      let r := SCBatches.vtx x u (SCBatches.batAt R θ k).start
      let m := γ_in.length - 1
      let j := jointCancel u γ_in
      have hBk := (retInt_bInt_tree_ind G d hR1 hθ hRow.dart hk hu hlive k le_rfl).2
      have huniq := isTree_reroot_uniq G hBk (r := r)
      have hD5_nil := hD5_1a σ hσ [] (by simp)
      have hocc_nil : ((SCBatches.occW G d sl lam I r σ).filter (fun γ => ([] : SCBatches.Wd d) <+: γ)).image
          (fun γ => γ.drop ([] : SCBatches.Wd d).length) = SCBatches.occW G d sl lam I r σ := by
        simp [List.nil_prefix]
      have hlen_z : ∀ z ∈ SCBatches.freeS G d sl lam I r σ,
          SCBatches.wlab G d sl r z = γ_in.getLastD r → z.length = m := by
        intro z hz hzl
        obtain ⟨γ, hγ, _, rfl⟩ := (mem_freeS_iff G d sl lam I r σ z).1 hz
        rw [wlab_pword G d sl ((mem_ipath_iff G).1 hγ).1 ((mem_ipath_iff G).1 hγ).2.2.1] at hzl
        have hγeq : γ = γ_in := huniq γ hγ γ_in hγin hzl
        rw [hγeq, pword_length G d sl (Walks.ne_nil_of_head ((mem_ipath_iff G).1 hγin).1)]
      have hbf0 := bfac_nonneg ε' (SCProb.hcMu G lam) tl σ
      have hbf_mono := bfac_mono (show 1 ≤ d by omega) hε'le (SCProb.hcMu G lam) tl σ
      constructor
      · -- Rough bound
        have hB := abs_hbField_le_of_uniq G d hd hdeg hCh2 hKh2 hCwk hW sl hRow.lam_ok huniq
          ha0w hσ (ζ := γ_in.getLastD r) (Bnd := M_rw * (d : ℝ) ^ (-(1 - ζ') * (m : ℝ)))
          (mul_nonneg hMrw0 (Real.rpow_nonneg hd0.le _)) fun z hz hzl => by
          have hz' : z ∈ SCHeat.shiftS (SCBatches.freeS G d sl lam I r σ) [] := by
            rwa [SCHeat.shiftS_nil]
          obtain ⟨hH2, hTh⟩ := hD5_nil z hz' (by simpa only [List.nil_append] using hzl)
          rw [SCHeat.shiftS_nil, SCHeat.shiftL_nil, hocc_nil] at hH2 hTh
          have hboth := rootWeakBound_le_both (j := j) hd hCh2 hKwk hCwk hCθ hCd5 hbf0
            hζ'0 hζ'cap hε'0 hε'cap hL_rate hR_rate hz
            (fun l a ha hl => by
              have hcard := freeS_level_prefix_card_le G d (by omega) hdeg sl lam I r σ
                (p := z.take a) (l := l) (by rw [List.length_take]; omega)
              rwa [List.length_take, min_eq_left ha] at hcard)
            hH2 (fun l hl a ha hzp => hTh L hL1 l hl a ha hzp)
          have h1 := hboth.1
          rw [hlen_z z hz hzl] at h1
          exact h1
        calc |SCBatches.hbField G d sl P lam I r a0 wv σ (γ_in.getLastD r)|
            ≤ ((d : ℝ) + 1) * (M_rw * (d : ℝ) ^ (-(1 - ζ') * (m : ℝ))) := hB
          _ = (((d : ℝ) + 1) * M_rw) * (d : ℝ) ^ (-(1 - ζ') * (m : ℝ)) := by ring
          _ ≤ C_out * (d : ℝ) ^ (-(1 - ζ) * (m : ℝ)) :=
              mul_le_mul hCout_rw
                (Real.rpow_le_rpow_of_exponent_le hd1.le
                  (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg m)))
                (Real.rpow_nonneg hd0.le _) hCout0
      · -- Tested bound
        have hB := abs_hbField_le_of_uniq G d hd hdeg hCh2 hKh2 hCwk hW sl hRow.lam_ok huniq
          ha0w hσ (ζ := γ_in.getLastD r) (Bnd := M_rw * (d : ℝ) ^ (-(m : ℝ) + ε' * (j : ℝ)) *
            bfac ε' (SCProb.hcMu G lam) tl σ)
          (mul_nonneg (mul_nonneg hMrw0 (Real.rpow_nonneg hd0.le _)) hbf0) fun z hz hzl => by
          have hz' : z ∈ SCHeat.shiftS (SCBatches.freeS G d sl lam I r σ) [] := by
            rwa [SCHeat.shiftS_nil]
          obtain ⟨hH2, hTh⟩ := hD5_nil z hz' (by simpa only [List.nil_append] using hzl)
          rw [SCHeat.shiftS_nil, SCHeat.shiftL_nil, hocc_nil] at hH2 hTh
          have hboth := rootWeakBound_le_both (j := j) hd hCh2 hKwk hCwk hCθ hCd5 hbf0
            hζ'0 hζ'cap hε'0 hε'cap hL_rate hR_rate hz
            (fun l a ha hl => by
              have hcard := freeS_level_prefix_card_le G d (by omega) hdeg sl lam I r σ
                (p := z.take a) (l := l) (by rw [List.length_take]; omega)
              rwa [List.length_take, min_eq_left ha] at hcard)
            hH2 (fun l hl a ha hzp => hTh L hL1 l hl a ha hzp)
          have h2 := hboth.2
          rw [hlen_z z hz hzl] at h2
          exact h2
        calc |SCBatches.hbField G d sl P lam I r a0 wv σ (γ_in.getLastD r)|
            ≤ ((d : ℝ) + 1) * (M_rw * (d : ℝ) ^ (-(m : ℝ) + ε' * (j : ℝ)) *
                bfac ε' (SCProb.hcMu G lam) tl σ) := hB
          _ = (((d : ℝ) + 1) * M_rw) * (d : ℝ) ^ (-(m : ℝ) + ε' * (j : ℝ)) *
                bfac ε' (SCProb.hcMu G lam) tl σ := by ring
          _ ≤ C_out * (d : ℝ) ^ (-(m : ℝ) + ε * (j : ℝ)) *
                bfac ε (SCProb.hcMu G lam) tl σ :=
              mul_le_mul
                (mul_le_mul hCout_rw
                  (Real.rpow_le_rpow_of_exponent_le hd1.le (by
                    have : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j; nlinarith))
                  (Real.rpow_nonneg hd0.le _) hCout0)
                hbf_mono hbf0 (mul_nonneg hCout0 (Real.rpow_nonneg hd0.le _))
    · -- (1b) Descendant `(J11)` forward subtrees
      intro i hi w hw
      dsimp only
      intro hmemIw σ hσ
      let st := (SCBatches.batAt R θ k).start
      let r_b := SCBatches.vtx x u st
      let I_w := SCBatches.fwdSet G (SCBatches.vtx x w (st + i - 1)) (SCBatches.vtx x w (st + i))
        ((SCBatches.batAt R θ k).dep - i)
      let r_w := SCBatches.vtx x w (st + i)
      let m_w := γ_in.length - 1 - i
      obtain ⟨huniq_w, hlen_w⟩ := fwdSub_uniq_and_len G d hR1 hθ hRow.dart hk hu hlive hγin hi hw
      have hlen_z : ∀ z ∈ SCBatches.freeS G d sl lam I_w r_w σ,
          SCBatches.wlab G d sl r_w z = γ_in.getLastD r_b → z.length = m_w := by
        intro z hz hzl
        obtain ⟨q, hq, _, rfl⟩ := (mem_freeS_iff G d sl lam I_w r_w σ z).1 hz
        rw [wlab_pword G d sl ((mem_ipath_iff G).1 hq).1 ((mem_ipath_iff G).1 hq).2.2.1] at hzl
        rw [pword_length G d sl (Walks.ne_nil_of_head ((mem_ipath_iff G).1 hq).1)]
        exact hlen_w q hq hzl
      have h10 : |(1 : ℝ)| + ∑ _y : V, |(0 : ℝ)| ≤ 1 := by simp
      have hbf0 := bfac_nonneg ε' (SCProb.hcMu G lam) tl σ
      have hbf_mono := bfac_mono (show 1 ≤ d by omega) hε'le (SCProb.hcMu G lam) tl σ
      constructor
      · -- Rough bound
        have hB := abs_hbField_le_of_uniq G d hd hdeg hCh2 hKh2 hCwk hW sl hRow.lam_ok huniq_w
          h10 hσ (Bnd := M_rw * (d : ℝ) ^ (-(1 - ζ') * (m_w : ℝ)))
          (mul_nonneg hMrw0 (Real.rpow_nonneg hd0.le _)) fun z hz hzl => by
          obtain ⟨hH2, hTh⟩ := hD5_1b i hi w hw hmemIw σ hσ z hz hzl
          have hboth := rootWeakBound_le_both (j := 0) hd hCh2 hKwk hCwk hCθ hCd5 hbf0
            hζ'0 hζ'cap hε'0 hε'cap hL_rate hR_rate hz
            (fun l a ha hl => by
              have hcard := freeS_level_prefix_card_le G d (by omega) hdeg sl lam I_w r_w σ
                (p := z.take a) (l := l) (by rw [List.length_take]; omega)
              rwa [List.length_take, min_eq_left ha] at hcard)
            (fun l hl a ha s hs => by
              have hh := hH2 l hl a ha s hs
              rw [Nat.zero_add]; exact hh)
            (fun l hl a ha hzp => hTh L hL1 l hl a ha hzp)
          have h1 := hboth.1
          rw [hlen_z z hz hzl] at h1
          exact h1
        calc |SCBatches.hbField G d sl P lam I_w r_w 1 (fun _ => 0) σ (γ_in.getLastD r_b)|
            ≤ ((d : ℝ) + 1) * (M_rw * (d : ℝ) ^ (-(1 - ζ') * (m_w : ℝ))) := hB
          _ = (((d : ℝ) + 1) * M_rw) * (d : ℝ) ^ (-(1 - ζ') * (m_w : ℝ)) := by ring
          _ ≤ C_out * (d : ℝ) ^ (-(1 - ζ) * (m_w : ℝ)) :=
              mul_le_mul hCout_rw
                (Real.rpow_le_rpow_of_exponent_le hd1.le
                  (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg m_w)))
                (Real.rpow_nonneg hd0.le _) hCout0
      · -- Tested bound
        have hB := abs_hbField_le_of_uniq G d hd hdeg hCh2 hKh2 hCwk hW sl hRow.lam_ok huniq_w
          h10 hσ (Bnd := M_rw * (d : ℝ) ^ (-(m_w : ℝ)) * bfac ε' (SCProb.hcMu G lam) tl σ)
          (mul_nonneg (mul_nonneg hMrw0 (Real.rpow_nonneg hd0.le _)) hbf0) fun z hz hzl => by
          obtain ⟨hH2, hTh⟩ := hD5_1b i hi w hw hmemIw σ hσ z hz hzl
          have hboth := rootWeakBound_le_both (j := 0) hd hCh2 hKwk hCwk hCθ hCd5 hbf0
            hζ'0 hζ'cap hε'0 hε'cap hL_rate hR_rate hz
            (fun l a ha hl => by
              have hcard := freeS_level_prefix_card_le G d (by omega) hdeg sl lam I_w r_w σ
                (p := z.take a) (l := l) (by rw [List.length_take]; omega)
              rwa [List.length_take, min_eq_left ha] at hcard)
            (fun l hl a ha s hs => by
              have hh := hH2 l hl a ha s hs
              rw [Nat.zero_add]; exact hh)
            (fun l hl a ha hzp => hTh L hL1 l hl a ha hzp)
          have h2 := hboth.2
          rw [hlen_z z hz hzl, Nat.cast_zero, mul_zero, add_zero] at h2
          exact h2
        calc |SCBatches.hbField G d sl P lam I_w r_w 1 (fun _ => 0) σ (γ_in.getLastD r_b)|
            ≤ ((d : ℝ) + 1) * (M_rw * (d : ℝ) ^ (-(m_w : ℝ)) *
                bfac ε' (SCProb.hcMu G lam) tl σ) := hB
          _ = (((d : ℝ) + 1) * M_rw) * (d : ℝ) ^ (-(m_w : ℝ)) *
                bfac ε' (SCProb.hcMu G lam) tl σ := by ring
          _ ≤ C_out * (d : ℝ) ^ (-(m_w : ℝ)) * bfac ε (SCProb.hcMu G lam) tl σ :=
              mul_le_mul (mul_le_mul_of_nonneg_right hCout_rw (Real.rpow_nonneg hd0.le _))
                hbf_mono hbf0 (mul_nonneg hCout0 (Real.rpow_nonneg hd0.le _))
  · -- (2) Live final forward ball
    intro u hu hok hfin γ_in hγin
    obtain ⟨tl, htl_ok, htl_cnt, hD5_2⟩ := HD5_2 u hu hok hfin γ_in hγin
    refine ⟨tl, htl_ok, fun s => (htl_cnt s).trans
      (mul_le_mul_of_nonneg_right hCout_d5 (by positivity)), ?_⟩
    intro σ hσ
    dsimp only
    let I := SCBatches.finInt G R θ a₀ x u
    let r := SCBatches.vtx x u (SCBatches.totLen θ)
    let m := γ_in.length - 1
    have hadj_fin : G.Adj (SCBatches.prd a₀ u (SCBatches.totLen θ)) r :=
      prd_adj_vtx_of_rtPre G hRow.dart hu le_rfl
    have huniq := (isTree_fwdSet G hadj_fin hR1 (by omega : R ≤ 3 * R) hfin.2.2.2.1).1.2.2
    have hlen_z : ∀ z ∈ SCBatches.freeS G d sl lam I r σ,
        SCBatches.wlab G d sl r z = γ_in.getLastD r → z.length = m := by
      intro z hz hzl
      obtain ⟨γ, hγ, _, rfl⟩ := (mem_freeS_iff G d sl lam I r σ z).1 hz
      rw [wlab_pword G d sl ((mem_ipath_iff G).1 hγ).1 ((mem_ipath_iff G).1 hγ).2.2.1] at hzl
      have hγeq : γ = γ_in := huniq γ hγ γ_in hγin hzl
      rw [hγeq, pword_length G d sl (Walks.ne_nil_of_head ((mem_ipath_iff G).1 hγin).1)]
    have h10 : |(1 : ℝ)| + ∑ _y : V, |(0 : ℝ)| ≤ 1 := by simp
    have hbf0 := bfac_nonneg ε' (SCProb.hcMu G lam) tl σ
    have hbf_mono := bfac_mono (show 1 ≤ d by omega) hε'le (SCProb.hcMu G lam) tl σ
    constructor
    · -- Rough bound
      have hB := abs_hbField_le_of_uniq G d hd hdeg hCh2 hKh2 hCwk hW sl hRow.lam_ok huniq
        h10 hσ (Bnd := M_rw * (d : ℝ) ^ (-(1 - ζ') * (m : ℝ)))
        (mul_nonneg hMrw0 (Real.rpow_nonneg hd0.le _)) fun z hz hzl => by
        obtain ⟨hH2, hTh⟩ := hD5_2 σ hσ z hz hzl
        have hboth := rootWeakBound_le_both (j := 0) hd hCh2 hKwk hCwk hCθ hCd5 hbf0
          hζ'0 hζ'cap hε'0 hε'cap hL_rate hR_rate hz
          (fun l a ha hl => by
            have hcard := freeS_level_prefix_card_le G d (by omega) hdeg sl lam I r σ
              (p := z.take a) (l := l) (by rw [List.length_take]; omega)
            rwa [List.length_take, min_eq_left ha] at hcard)
          (fun l hl a ha s hs => by
            have hh := hH2 l hl a ha s hs
            rw [Nat.zero_add]; exact hh)
          (fun l hl a ha hzp => hTh L hL1 l hl a ha hzp)
        have h1 := hboth.1
        rw [hlen_z z hz hzl] at h1
        exact h1
      calc |SCBatches.hbField G d sl P lam I r 1 (fun _ => 0) σ (γ_in.getLastD r)|
          ≤ ((d : ℝ) + 1) * (M_rw * (d : ℝ) ^ (-(1 - ζ') * (m : ℝ))) := hB
        _ = (((d : ℝ) + 1) * M_rw) * (d : ℝ) ^ (-(1 - ζ') * (m : ℝ)) := by ring
        _ ≤ C_out * (d : ℝ) ^ (-(1 - ζ) * (m : ℝ)) :=
            mul_le_mul hCout_rw
              (Real.rpow_le_rpow_of_exponent_le hd1.le
                (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg m)))
              (Real.rpow_nonneg hd0.le _) hCout0
    · -- Tested bound
      have hB := abs_hbField_le_of_uniq G d hd hdeg hCh2 hKh2 hCwk hW sl hRow.lam_ok huniq
        h10 hσ (Bnd := M_rw * (d : ℝ) ^ (-(m : ℝ)) * bfac ε' (SCProb.hcMu G lam) tl σ)
        (mul_nonneg (mul_nonneg hMrw0 (Real.rpow_nonneg hd0.le _)) hbf0) fun z hz hzl => by
        obtain ⟨hH2, hTh⟩ := hD5_2 σ hσ z hz hzl
        have hboth := rootWeakBound_le_both (j := 0) hd hCh2 hKwk hCwk hCθ hCd5 hbf0
          hζ'0 hζ'cap hε'0 hε'cap hL_rate hR_rate hz
          (fun l a ha hl => by
            have hcard := freeS_level_prefix_card_le G d (by omega) hdeg sl lam I r σ
              (p := z.take a) (l := l) (by rw [List.length_take]; omega)
            rwa [List.length_take, min_eq_left ha] at hcard)
          (fun l hl a ha s hs => by
            have hh := hH2 l hl a ha s hs
            rw [Nat.zero_add]; exact hh)
          (fun l hl a ha hzp => hTh L hL1 l hl a ha hzp)
        have h2 := hboth.2
        rw [hlen_z z hz hzl, Nat.cast_zero, mul_zero, add_zero] at h2
        exact h2
      calc |SCBatches.hbField G d sl P lam I r 1 (fun _ => 0) σ (γ_in.getLastD r)|
          ≤ ((d : ℝ) + 1) * (M_rw * (d : ℝ) ^ (-(m : ℝ)) *
              bfac ε' (SCProb.hcMu G lam) tl σ) := hB
        _ = (((d : ℝ) + 1) * M_rw) * (d : ℝ) ^ (-(m : ℝ)) *
              bfac ε' (SCProb.hcMu G lam) tl σ := by ring
        _ ≤ C_out * (d : ℝ) ^ (-(m : ℝ)) * bfac ε (SCProb.hcMu G lam) tl σ :=
            mul_le_mul (mul_le_mul_of_nonneg_right hCout_rw (Real.rpow_nonneg hd0.le _))
              hbf_mono hbf0 (mul_nonneg hCout0 (Real.rpow_nonneg hd0.le _))

end CritFPTAS.SCOverlap
