import CritFPTAS.SCProjDefs

/-!
# SC-PROJECTION node proof: the real block-transfer bound

The proof uses the critical sandwich from `SCAngSSM` and the explicit `(K2)` recursion from
`SCProjDefs`; source `proof/projection.md:29–54`.
-/

noncomputable section
namespace CritFPTAS.SC.Proj.N
open Finset CritFPTAS.Probe2Layout CritFPTAS.Probe2Layout.PTree CritFPTAS.SCAn.Poisson CritFPTAS.SC.Proj
open Filter Topology
variable {n : ℕ}

private def pc (d : ℕ) : ℝ := 1 / (d : ℝ)
private def qc (d : ℕ) : ℝ := 1 - pc d

/-- The lower sandwich endpoint, with the unit interval at depth zero. -/
private def slo (d h : ℕ) : ℝ :=
  if h = 0 then 0 else min ((SCAng.fwd d)^[h] 0) ((SCAng.fwd d)^[h - 1] 0)

/-- The upper sandwich endpoint, with the unit interval at depth zero. -/
private def shi (d h : ℕ) : ℝ :=
  if h = 0 then 1 else max ((SCAng.fwd d)^[h] 0) ((SCAng.fwd d)^[h - 1] 0)

private def psiE (d : ℕ) (l u : ℝ) : ℝ :=
  (max 1 ((1 - l) / qc d)) ^ (d - 1) / (qc d + pc d * (min 1 ((1 - u) / qc d)) ^ d)

private def psi (d h : ℕ) : ℝ := psiE d (slo d h) (shi d h)

private def rE (d : ℕ) (l u : ℝ) : ℝ :=
  ((u * (1 - l) / (1 - u)) / pc d) * (max 1 (qc d / (1 - u))) ^ (d - 1) /
    min ((1 - u) / qc d) (l * (qc d / (1 - l)) ^ d / pc d)

private def shellR (d b : ℕ) : ℝ := rE d (slo d b) (shi d b)

private lemma pc_pos {d : ℕ} (hd : 2 ≤ d) : 0 < pc d := by
  unfold pc
  have : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  positivity

private lemma qc_pos {d : ℕ} (hd : 2 ≤ d) : 0 < qc d := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  unfold qc pc
  rw [sub_pos, div_lt_one (by linarith)]
  linarith

private lemma pc_add_qc (d : ℕ) : pc d + qc d = 1 := by simp [qc]

private lemma pc_mul_d {d : ℕ} (hd : 2 ≤ d) : pc d * (d : ℝ) = 1 := by
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  simp [pc, hd0]

private lemma psiK_real (q : Fin (n + 1) → ℝ) :
    psiK (n := n) (𝕜 := ℝ) q = SCAng.fwdV (lamc (n + 1)) q := by
  simp [psiK, SCAng.fwdV, RCLike.ofReal_real_eq_id]

private lemma iter_lt_one {d : ℕ} (hd : 2 ≤ d) {k : ℕ} (hk : 1 ≤ k) :
    (SCAng.fwd d)^[k] 0 < 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  rw [Function.iterate_succ_apply']
  have hm := SCAng.iter_mem hd m
  have hp : 0 ≤ lamc d * (1 - (SCAng.fwd d)^[m] 0) ^ d := by
    have hl := lamc_pos hd
    have hp : 0 ≤ 1 - (SCAng.fwd d)^[m] 0 := by linarith [hm.1]
    exact mul_nonneg hl.le (pow_nonneg hp d)
  unfold SCAng.fwd
  exact (div_lt_one (add_pos_of_pos_of_nonneg zero_lt_one hp)).mpr
    (lt_add_of_pos_left _ zero_lt_one)

private lemma iter_pos {d : ℕ} (hd : 2 ≤ d) {k : ℕ} (hk : 1 ≤ k) :
    0 < (SCAng.fwd d)^[k] 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  rw [Function.iterate_succ_apply']
  have hm : (SCAng.fwd d)^[m] 0 < 1 := by
    cases m with
    | zero => simp
    | succ m => exact iter_lt_one hd (by omega)
  have hp : 0 < lamc d * (1 - (SCAng.fwd d)^[m] 0) ^ d := by
    have := lamc_pos hd
    have : 0 < 1 - (SCAng.fwd d)^[m] 0 := sub_pos.2 hm
    positivity
  unfold SCAng.fwd
  exact div_pos hp (add_pos zero_lt_one hp)

private lemma slo_nonneg {d : ℕ} (hd : 2 ≤ d) (h : ℕ) : 0 ≤ slo d h := by
  by_cases h0 : h = 0
  · simp [slo, h0]
  · simp only [slo, if_neg h0]
    exact le_min (SCAng.iter_mem hd h).1 (SCAng.iter_mem hd (h - 1)).1

private lemma shi_le_one {d : ℕ} (hd : 2 ≤ d) (h : ℕ) : shi d h ≤ 1 := by
  by_cases h0 : h = 0
  · simp [shi, h0]
  · simp only [shi, if_neg h0]
    exact max_le (SCAng.iter_mem hd h).2 (SCAng.iter_mem hd (h - 1)).2

private lemma slo_le_shi (d h : ℕ) : slo d h ≤ shi d h := by
  by_cases h0 : h = 0
  · simp [slo, shi, h0]
  · simp [slo, shi, h0]

private lemma shi_lt_one {d : ℕ} (hd : 2 ≤ d) {h : ℕ} (hh : 1 ≤ h) : shi d h < 1 := by
  have h0 : h ≠ 0 := by omega
  simp only [shi, if_neg h0]
  apply max_lt (iter_lt_one hd hh)
  by_cases h1 : h - 1 = 0
  · simp [h1]
  · exact iter_lt_one hd (by omega)

private lemma slo_pos {d : ℕ} (hd : 2 ≤ d) {h : ℕ} (hh : 2 ≤ h) : 0 < slo d h := by
  have h0 : h ≠ 0 := by omega
  simp only [slo, if_neg h0]
  exact lt_min (iter_pos hd (by omega)) (iter_pos hd (by omega))

private lemma sand_mem_bounds {d h : ℕ} (hh : 1 ≤ h) {x : ℝ} (hx : x ∈ SCAng.sandI d h) :
    slo d h ≤ x ∧ x ≤ shi d h := by
  have h0 : h ≠ 0 := by omega
  simpa [slo, shi, h0, SCAng.sandI, Set.uIcc] using hx

private lemma slo_mem_sand {d h : ℕ} (hh : 1 ≤ h) : slo d h ∈ SCAng.sandI d h := by
  have h0 : h ≠ 0 := by omega
  simp only [slo, if_neg h0, SCAng.sandI]
  exact ⟨le_refl _, min_le_max⟩

private lemma shi_mem_sand {d h : ℕ} (hh : 1 ≤ h) : shi d h ∈ SCAng.sandI d h := by
  have h0 : h ≠ 0 := by omega
  simp only [shi, if_neg h0, SCAng.sandI]
  exact ⟨min_le_max, le_refl _⟩

private lemma sand_add_subset {d b : ℕ} (hd : 2 ≤ d) (hb : 1 ≤ b) (h : ℕ) :
    SCAng.sandI d (h + b) ⊆ SCAng.sandI d b := by
  induction h with
  | zero => simpa using (Set.Subset.rfl : SCAng.sandI d b ⊆ SCAng.sandI d b)
  | succ h ih =>
      intro x hx
      apply ih
      apply SCAng.sand_nested hd (show 1 ≤ h + b by omega)
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hx

private lemma fullV_mem_sand_add (hd : 2 ≤ n + 1) :
    ∀ (h b : ℕ), 1 ≤ b → ∀ (t : Pos n → ℝ),
      (∀ s, s.length = h → t s ∈ SCAng.sandI (n + 1) b) →
      fullV (𝕜 := ℝ) h t ∈ SCAng.sandI (n + 1) (h + b) := by
  intro h
  induction h with
  | zero =>
      intro b hb t ht
      simpa [fullV] using ht ([] : Pos n) rfl
  | succ h ih =>
      intro b hb t ht
      have hc : ∀ i : Fin (n + 1), fullV (𝕜 := ℝ) h (fun δ => t (i :: δ)) ∈
          SCAng.sandI (n + 1) (h + b) := by
        intro i
        apply ih b hb
        intro s hs
        exact ht (i :: s) (by simp [hs])
      have hm := SCAng.fwdV_mem_uIcc hd (SCAng.iter_mem hd (h + b))
        (SCAng.iter_mem hd (h + b - 1)) hc
      rw [SCAng.iter_succ' (h + b), SCAng.iter_succ' (h + b - 1),
        Nat.sub_add_cancel (by omega : 1 ≤ h + b)] at hm
      rw [show h + 1 + b = (h + b) + 1 by omega, SCAng.sandI_succ]
      simpa only [fullV, psiK_real] using hm

private lemma fullV_mem_sand_unit (hd : 2 ≤ n + 1) :
    ∀ (h : ℕ), 1 ≤ h → ∀ (t : Pos n → ℝ),
      (∀ s, s.length = h → 0 ≤ t s ∧ t s ≤ 1) →
      fullV (𝕜 := ℝ) h t ∈ SCAng.sandI (n + 1) h := by
  intro h
  induction h with
  | zero => omega
  | succ h ih =>
      intro _ t ht
      by_cases h0 : h = 0
      · subst h
        have hc : ∀ i : Fin (n + 1), fullV (𝕜 := ℝ) 0 (fun δ => t (i :: δ)) ∈
            Set.uIcc (0 : ℝ) 1 := by
          intro i
          rw [Set.uIcc_of_le zero_le_one]
          simpa [fullV] using ht [i] rfl
        have hm := SCAng.fwdV_mem_uIcc hd ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ hc
        rw [SCAng.fwd_one hd] at hm
        simpa only [fullV, psiK_real, SCAng.sandI_one, Nat.zero_add] using hm
      · have hc : ∀ i : Fin (n + 1), fullV (𝕜 := ℝ) h (fun δ => t (i :: δ)) ∈
            SCAng.sandI (n + 1) h := by
          intro i
          apply ih (by omega)
          intro s hs
          exact ht (i :: s) (by simp [hs])
        have hm := SCAng.fwdV_mem_uIcc hd (SCAng.iter_mem hd h) (SCAng.iter_mem hd (h - 1)) hc
        rw [SCAng.iter_succ' h, SCAng.iter_succ' (h - 1), Nat.sub_add_cancel (by omega : 1 ≤ h)] at hm
        simpa only [fullV, psiK_real, SCAng.sandI_succ] using hm

private lemma fullV_pinned_bounds (hd : 2 ≤ n + 1) (h : ℕ) (τ : Pos n → Bool)
    (k : Fin (n + 1)) :
    slo (n + 1) h ≤ fullV (𝕜 := ℝ) h (fun δ => bK (τ (k :: δ))) ∧
      fullV (𝕜 := ℝ) h (fun δ => bK (τ (k :: δ))) ≤ shi (n + 1) h := by
  by_cases h0 : h = 0
  · subst h
    simp only [fullV, slo, shi, if_pos rfl]
    cases τ [k] <;> simp [bK]
  · apply sand_mem_bounds (by omega : 1 ≤ h)
    apply fullV_mem_sand_unit hd h (by omega)
    intro s hs
    cases τ (k :: s) <;> simp [bK]

private lemma fullV_root_mem (hd : 2 ≤ n + 1) {h b : ℕ} (hb : 1 ≤ b) (t : Pos n → ℝ)
    (ht : ∀ s, s.length = h + 1 → t s ∈ SCAng.sandI (n + 1) b) :
    fullV (𝕜 := ℝ) (h + 1) t ∈ SCAng.sandI (n + 1) b :=
  sand_add_subset hd hb (h + 1) (fullV_mem_sand_add hd (h + 1) b hb t ht)

private lemma fullV_child_mem (hd : 2 ≤ n + 1) {h b : ℕ} (hb : 1 ≤ b) (t : Pos n → ℝ)
    (ht : ∀ s, s.length = h + 1 → t s ∈ SCAng.sandI (n + 1) b) (j : Fin (n + 1)) :
    fullV (𝕜 := ℝ) h (fun δ => t (j :: δ)) ∈ SCAng.sandI (n + 1) b := by
  apply sand_add_subset hd hb h
  apply fullV_mem_sand_add hd h b hb
  intro s hs
  exact ht (j :: s) (by simp [hs])

private lemma hK_nonneg (hd : 2 ≤ n + 1) {h b : ℕ} (hb : 1 ≤ b) (t : Pos n → ℝ)
    (ht : ∀ s, s.length = h + 1 → t s ∈ SCAng.sandI (n + 1) b) (τ : Pos n → Bool)
    (k : Fin (n + 1)) : 0 ≤ hK (𝕜 := ℝ) h t τ k := by
  have hp := fullV_pinned_bounds hd h τ k
  have ht' := sand_mem_bounds hb (fullV_child_mem hd hb t ht k)
  have hden : 0 < 1 - fullV (𝕜 := ℝ) h (fun δ => t (k :: δ)) :=
    sub_pos.2 (lt_of_le_of_lt ht'.2 (shi_lt_one hd hb))
  unfold hK
  apply div_nonneg _ hden.le
  linarith [shi_le_one hd h]

private lemma hK_upper (hd : 2 ≤ n + 1) {h b : ℕ} (hb : 1 ≤ b) (t : Pos n → ℝ)
    (ht : ∀ s, s.length = h + 1 → t s ∈ SCAng.sandI (n + 1) b) (τ : Pos n → Bool)
    (k : Fin (n + 1)) :
    hK (𝕜 := ℝ) h t τ k ≤
      (max 1 ((1 - slo (n + 1) h) / qc (n + 1))) *
        (max 1 (qc (n + 1) / (1 - shi (n + 1) b))) := by
  have hp := fullV_pinned_bounds hd h τ k
  have ht' := sand_mem_bounds hb (fullV_child_mem hd hb t ht k)
  have hshi : 0 < 1 - shi (n + 1) b := sub_pos.2 (shi_lt_one hd hb)
  have hden : 0 < 1 - fullV (𝕜 := ℝ) h (fun δ => t (k :: δ)) :=
    sub_pos.2 (lt_of_le_of_lt ht'.2 (shi_lt_one hd hb))
  have hnum : 1 - fullV (𝕜 := ℝ) h (fun δ => bK (τ (k :: δ))) ≤ 1 - slo (n + 1) h := by
    linarith [hp.1]
  have hraw : hK (𝕜 := ℝ) h t τ k ≤
      ((1 - slo (n + 1) h) / qc (n + 1)) * (qc (n + 1) / (1 - shi (n + 1) b)) := by
    unfold hK
    calc
      (1 - fullV (𝕜 := ℝ) h (fun δ => bK (τ (k :: δ)))) /
          (1 - fullV (𝕜 := ℝ) h (fun δ => t (k :: δ))) ≤
          (1 - slo (n + 1) h) / (1 - shi (n + 1) b) := by
        rw [div_le_div_iff₀ hden hshi]
        exact mul_le_mul hnum (by linarith [ht'.2]) hshi.le
          (sub_nonneg.2 (le_trans (slo_le_shi _ _) (shi_le_one hd h)))
      _ = ((1 - slo (n + 1) h) / qc (n + 1)) * (qc (n + 1) / (1 - shi (n + 1) b)) := by
        field_simp [ne_of_gt (qc_pos hd), ne_of_gt hshi]
  apply hraw.trans
  exact mul_le_mul (le_max_right _ _) (le_max_right _ _)
    (div_nonneg (qc_pos hd).le hshi.le) (le_trans zero_le_one (le_max_left _ _))

private lemma hK_lower (hd : 2 ≤ n + 1) {h b : ℕ} (hb : 1 ≤ b) (t : Pos n → ℝ)
    (ht : ∀ s, s.length = h + 1 → t s ∈ SCAng.sandI (n + 1) b) (τ : Pos n → Bool)
    (k : Fin (n + 1)) :
    (min 1 ((1 - shi (n + 1) h) / qc (n + 1))) *
        (qc (n + 1) / (1 - slo (n + 1) b)) ≤ hK (𝕜 := ℝ) h t τ k := by
  have hp := fullV_pinned_bounds hd h τ k
  have ht' := sand_mem_bounds hb (fullV_child_mem hd hb t ht k)
  have hslo : 0 < 1 - slo (n + 1) b :=
    sub_pos.2 (lt_of_le_of_lt (slo_le_shi _ _) (shi_lt_one hd hb))
  have hden : 0 < 1 - fullV (𝕜 := ℝ) h (fun δ => t (k :: δ)) :=
    sub_pos.2 (lt_of_le_of_lt ht'.2 (shi_lt_one hd hb))
  have hnum : 1 - shi (n + 1) h ≤
      1 - fullV (𝕜 := ℝ) h (fun δ => bK (τ (k :: δ))) := by linarith [hp.2]
  have hraw : ((1 - shi (n + 1) h) / qc (n + 1)) * (qc (n + 1) / (1 - slo (n + 1) b)) ≤
      hK (𝕜 := ℝ) h t τ k := by
    unfold hK
    calc
      ((1 - shi (n + 1) h) / qc (n + 1)) * (qc (n + 1) / (1 - slo (n + 1) b)) =
          (1 - shi (n + 1) h) / (1 - slo (n + 1) b) := by
        field_simp [ne_of_gt (qc_pos hd), ne_of_gt hslo]
      _ ≤ (1 - fullV (𝕜 := ℝ) h (fun δ => bK (τ (k :: δ)))) /
          (1 - fullV (𝕜 := ℝ) h (fun δ => t (k :: δ))) := by
        rw [div_le_div_iff₀ hslo hden]
        exact mul_le_mul hnum (by linarith [ht'.1]) (by linarith [ht'.1, ht'.2])
          (by linarith [shi_le_one hd h])
  apply le_trans _ hraw
  exact mul_le_mul_of_nonneg_right (min_le_right _ _)
    (div_nonneg (qc_pos hd).le hslo.le)

private lemma k2F_abs_le (hd : 2 ≤ n + 1) {h b : ℕ} (hb : 2 ≤ b) (t : Pos n → ℝ)
    (ht : ∀ s, s.length = h + 1 → t s ∈ SCAng.sandI (n + 1) b) (τ : Pos n → Bool)
    (j : Fin (n + 1)) (s : Pos n) :
    |k2F (𝕜 := ℝ) h t τ j s| ≤ psi (n + 1) h * shellR (n + 1) b / ((n + 1 : ℕ) : ℝ) := by
  have hb1 : 1 ≤ b := by omega
  let a := fullV (𝕜 := ℝ) (h + 1) t
  let aj := fullV (𝕜 := ℝ) h (fun δ => t (j :: δ))
  let H : Fin (n + 1) → ℝ := fun k => hK (𝕜 := ℝ) h t τ k
  let H' : Fin (n + 1) → ℝ := fun k => hK (𝕜 := ℝ) h t (Function.update τ s true) k
  let pu := max 1 ((1 - slo (n + 1) h) / qc (n + 1))
  let su := max 1 (qc (n + 1) / (1 - shi (n + 1) b))
  let pl := min 1 ((1 - shi (n + 1) h) / qc (n + 1))
  let sl := qc (n + 1) / (1 - slo (n + 1) b)
  let dc := min ((1 - shi (n + 1) b) / qc (n + 1))
    (slo (n + 1) b * sl ^ (n + 1) / pc (n + 1))
  let N0 := qc (n + 1) + pc (n + 1) * pl ^ (n + 1)
  let AN := shi (n + 1) b * (1 - slo (n + 1) b) / (1 - shi (n + 1) b)
  have ha := sand_mem_bounds hb1 (fullV_root_mem hd hb1 t ht)
  have haj := sand_mem_bounds hb1 (fullV_child_mem hd hb1 t ht j)
  have ha0 : 0 ≤ a := le_trans (slo_nonneg hd b) ha.1
  have ha1 : a ≤ 1 := le_trans ha.2 (shi_le_one hd b)
  have haj0 : 0 ≤ aj := le_trans (slo_nonneg hd b) haj.1
  have hshi : 0 < 1 - shi (n + 1) b := sub_pos.2 (shi_lt_one hd hb1)
  have hslo : 0 < 1 - slo (n + 1) b :=
    sub_pos.2 (lt_of_le_of_lt (slo_le_shi _ _) (shi_lt_one hd hb1))
  have hdenj : 0 < 1 - aj := sub_pos.2 (lt_of_le_of_lt haj.2 (shi_lt_one hd hb1))
  have hH0 : ∀ k, 0 ≤ H k := fun k => hK_nonneg hd hb1 t ht τ k
  have hH'0 : ∀ k, 0 ≤ H' k := fun k => hK_nonneg hd hb1 t ht _ k
  have hpu : 1 ≤ pu := le_max_left _ _
  have hsu : 1 ≤ su := le_max_left _ _
  have hpl0 : 0 ≤ pl := le_min zero_le_one
    (div_nonneg (sub_nonneg.2 (shi_le_one hd h)) (qc_pos hd).le)
  have hsl0 : 0 < sl := div_pos (qc_pos hd) hslo
  have hcard : (univ.filter (· < j)).card ≤ n := by
    calc
      (univ.filter (· < j)).card ≤ (univ.erase j).card := by
        apply Finset.card_le_card
        intro k hk
        exact Finset.mem_erase.2 ⟨ne_of_lt (Finset.mem_filter.1 hk).2, Finset.mem_univ k⟩
      _ = n := by rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ,
        Fintype.card_fin]; omega
  have hprodU : ∏ k ∈ univ.filter (· < j), H k ≤ pu ^ n * su ^ n := by
    calc
      ∏ k ∈ univ.filter (· < j), H k ≤ ∏ _k ∈ univ.filter (· < j), pu * su := by
        apply Finset.prod_le_prod₀
        · intro k hk
          exact hH0 k
        · intro k hk
          exact hK_upper hd hb1 t ht τ k
      _ = (pu * su) ^ (univ.filter (· < j)).card := by rw [Finset.prod_const]
      _ ≤ (pu * su) ^ n := pow_le_pow_right₀ (by nlinarith) hcard
      _ = pu ^ n * su ^ n := by rw [mul_pow]
  have hprodL : (pl * sl) ^ (n + 1) ≤ ∏ k, H' k := by
    calc
      (pl * sl) ^ (n + 1) = ∏ _k : Fin (n + 1), pl * sl := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ ≤ ∏ k, H' k := by
        apply Finset.prod_le_prod₀
        · intro k hk
          positivity
        · intro k hk
          exact hK_lower hd hb1 t ht _ k
  have hroot : a * (1 - a) / (1 - aj) ≤ AN := by
    have hn : a * (1 - a) ≤ shi (n + 1) b * (1 - slo (n + 1) b) := by
      exact mul_le_mul ha.2 (by linarith [ha.1]) (sub_nonneg.2 ha1)
        (le_trans (slo_nonneg hd b) (slo_le_shi _ _))
    rw [div_le_div_iff₀ hdenj hshi]
    exact mul_le_mul hn (by linarith [haj.2]) hshi.le
      (mul_nonneg (le_trans (slo_nonneg hd b) (slo_le_shi _ _)) hslo.le)
  have hAN0 : 0 ≤ AN := by
    exact div_nonneg
      (mul_nonneg (le_trans (slo_nonneg hd b) (slo_le_shi _ _)) hslo.le) hshi.le
  have hdc : 0 < dc := by
    dsimp [dc]
    apply lt_min
    · exact div_pos hshi (qc_pos hd)
    · exact div_pos (mul_pos (slo_pos hd hb) (pow_pos hsl0 _)) (pc_pos hd)
  have hN0 : 0 < N0 := by
    exact add_pos_of_pos_of_nonneg (qc_pos hd)
      (mul_nonneg (pc_pos hd).le (pow_nonneg hpl0 _))
  have hdc1 : dc * qc (n + 1) ≤ 1 - a := by
    calc
      dc * qc (n + 1) ≤ ((1 - shi (n + 1) b) / qc (n + 1)) * qc (n + 1) :=
        mul_le_mul_of_nonneg_right (min_le_left _ _) (qc_pos hd).le
      _ = 1 - shi (n + 1) b := by field_simp [ne_of_gt (qc_pos hd)]
      _ ≤ 1 - a := by linarith [ha.2]
  have hdc2 : dc * (pc (n + 1) * pl ^ (n + 1)) ≤ a * ∏ k, H' k := by
    calc
      dc * (pc (n + 1) * pl ^ (n + 1)) ≤
          (slo (n + 1) b * sl ^ (n + 1) / pc (n + 1)) * (pc (n + 1) * pl ^ (n + 1)) :=
        mul_le_mul_of_nonneg_right (min_le_right _ _)
          (mul_nonneg (pc_pos hd).le (pow_nonneg hpl0 _))
      _ = slo (n + 1) b * (pl * sl) ^ (n + 1) := by
        rw [mul_pow]
        field_simp [ne_of_gt (pc_pos hd)]
        <;> ring
      _ ≤ a * (pl * sl) ^ (n + 1) :=
        mul_le_mul_of_nonneg_right ha.1 (pow_nonneg (mul_nonneg hpl0 hsl0.le) _)
      _ ≤ a * ∏ k, H' k := mul_le_mul_of_nonneg_left hprodL ha0
  have hden : dc * N0 ≤ 1 - a + a * ∏ k, H' k := by
    calc
      dc * N0 = dc * qc (n + 1) + dc * (pc (n + 1) * pl ^ (n + 1)) := by
        dsimp [N0]
        ring
      _ ≤ 1 - a + a * ∏ k, H' k := add_le_add hdc1 hdc2
  have hdenpos : 0 < 1 - a + a * ∏ k, H' k := by
    have hp : 0 ≤ ∏ k, H' k := Finset.prod_nonneg fun k _ => hH'0 k
    nlinarith
  have habs : |k2F (𝕜 := ℝ) h t τ j s| =
      (a * (1 - a) / (1 - aj) * (∏ k ∈ univ.filter (· < j), H k)) /
        (1 - a + a * ∏ k, H' k) := by
    change |-(a * (1 - a) / (1 - aj)) * (∏ k ∈ univ.filter (· < j), H k) /
      (1 - a + a * ∏ k, H' k)| = _
    rw [abs_div, abs_mul, abs_neg, abs_of_nonneg (div_nonneg (mul_nonneg ha0 (sub_nonneg.2 ha1)) hdenj.le),
      abs_of_nonneg (Finset.prod_nonneg fun k _ => hH0 k), abs_of_pos hdenpos]
  rw [habs]
  calc
    (a * (1 - a) / (1 - aj) * (∏ k ∈ univ.filter (· < j), H k)) /
        (1 - a + a * ∏ k, H' k) ≤ (AN * (pu ^ n * su ^ n)) / (dc * N0) := by
      rw [div_le_div_iff₀ hdenpos (mul_pos hdc hN0)]
      exact mul_le_mul
        (mul_le_mul hroot hprodU (Finset.prod_nonneg fun k _ => hH0 k) hAN0)
        hden (mul_pos hdc hN0).le
        (mul_nonneg hAN0 (mul_nonneg (pow_nonneg (by linarith [hpu]) _)
          (pow_nonneg (by linarith [hsu]) _)))
    _ = psi (n + 1) h * shellR (n + 1) b / ((n + 1 : ℕ) : ℝ) := by
      have hd0 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : n + 1 ≠ 0)
      dsimp [psi, psiE, shellR, rE, pu, su, pl, sl, dc, N0, AN]
      field_simp [ne_of_gt (pc_pos hd), ne_of_gt (qc_pos hd), hd0, ne_of_gt hdc, ne_of_gt hN0]
      <;> simp only [mul_assoc, pc_mul_d hd, mul_one] <;> ring

private lemma sand_mem_dist {d : ℕ} (hd : 2 ≤ d) {C : ℝ}
    (hw : ∀ h : ℕ, 1 ≤ h → |(SCAng.fwd d)^[h] 0 - (SCAng.fwd d)^[h - 1] 0| ≤ C / Real.sqrt h)
    {h : ℕ} (hh : 1 ≤ h) {x : ℝ} (hx : x ∈ SCAng.sandI d h) :
    |x - pc d| ≤ C / Real.sqrt h := by
  have hp : pc d ∈ SCAng.sandI d h := by simpa [pc] using SCAng.sand_fixed hd hh
  have hdiam : ∀ a ∈ SCAng.sandI d h, ∀ b ∈ SCAng.sandI d h,
      |a - b| ≤ |(SCAng.fwd d)^[h] 0 - (SCAng.fwd d)^[h - 1] 0| := by
    intro a ha b hb
    have he := Set.abs_sub_le_of_uIcc_subset_uIcc (Set.uIcc_subset_uIcc hb ha)
    rwa [abs_sub_comm ((SCAng.fwd d)^[h - 1] 0)] at he
  exact (hdiam x hx (pc d) hp).trans (hw h hh)

private lemma tendsto_of_mem_sand {d : ℕ} (hd : 2 ≤ d) (f : ℕ → ℝ)
    (hf : ∀ h : ℕ, 1 ≤ h → f h ∈ SCAng.sandI d h) : Tendsto f atTop (𝓝 (pc d)) := by
  obtain ⟨C, hC, hw⟩ := SCAng.sand_width hd
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt ((C / ε) ^ 2)
  refine ⟨N + 1, fun h hh => ?_⟩
  have hh1 : 1 ≤ h := by omega
  rw [Real.dist_eq]
  apply lt_of_le_of_lt (sand_mem_dist hd hw hh1 (hf h hh1))
  have hhpos : (0 : ℝ) < h := by exact_mod_cast hh1
  have hsq : 0 < Real.sqrt h := Real.sqrt_pos.2 hhpos
  rw [div_lt_iff₀ hsq]
  have h1 : (C / ε) ^ 2 < h := by
    have hle : ((N : ℕ) : ℝ) ≤ h := by exact_mod_cast (le_trans (Nat.le_succ N) hh)
    linarith
  have h2 : C / ε < Real.sqrt h := by
    rw [← Real.sqrt_sq (div_nonneg hC hε.le)]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) h1
  rw [div_lt_iff₀ hε] at h2
  linarith

private lemma tendsto_slo {d : ℕ} (hd : 2 ≤ d) : Tendsto (slo d) atTop (𝓝 (pc d)) :=
  tendsto_of_mem_sand hd (slo d) fun _ hh => slo_mem_sand hh

private lemma tendsto_shi {d : ℕ} (hd : 2 ≤ d) : Tendsto (shi d) atTop (𝓝 (pc d)) :=
  tendsto_of_mem_sand hd (shi d) fun _ hh => shi_mem_sand hh

private lemma psiE_neutral {d : ℕ} (hd : 2 ≤ d) : psiE d (pc d) (pc d) = 1 := by
  simp [psiE, show 1 - pc d = qc d from rfl, ne_of_gt (qc_pos hd)]
  rw [add_comm, pc_add_qc]

private lemma rE_neutral {d : ℕ} (hd : 2 ≤ d) : rE d (pc d) (pc d) = 1 := by
  simp [rE, show 1 - pc d = qc d from rfl, ne_of_gt (qc_pos hd), ne_of_gt (pc_pos hd)]

private lemma continuousAt_psiE {d : ℕ} (hd : 2 ≤ d) :
    ContinuousAt (fun x : ℝ × ℝ => psiE d x.1 x.2) (pc d, pc d) := by
  refine ContinuousAt.div
    (f := fun x : ℝ × ℝ => (max 1 ((1 - x.1) / qc d)) ^ (d - 1))
    (g := fun x : ℝ × ℝ => qc d + pc d * (min 1 ((1 - x.2) / qc d)) ^ d)
    ?_ ?_ ?_
  · fun_prop
  · fun_prop
  · simp [show 1 - pc d = qc d from rfl, ne_of_gt (qc_pos hd), add_comm, pc_add_qc]

private lemma continuousAt_rE {d : ℕ} (hd : 2 ≤ d) :
    ContinuousAt (fun x : ℝ × ℝ => rE d x.1 x.2) (pc d, pc d) := by
  refine ContinuousAt.div
    (f := fun x : ℝ × ℝ => ((x.2 * (1 - x.1) / (1 - x.2)) / pc d) *
      (max 1 (qc d / (1 - x.2))) ^ (d - 1))
    (g := fun x : ℝ × ℝ => min ((1 - x.2) / qc d) (x.1 * (qc d / (1 - x.1)) ^ d / pc d))
    ?_ ?_ ?_
  · fun_prop (disch := simp [show 1 - pc d = qc d from rfl,
      ne_of_gt (pc_pos hd), ne_of_gt (qc_pos hd)])
  · fun_prop (disch := simp [show 1 - pc d = qc d from rfl,
      ne_of_gt (pc_pos hd), ne_of_gt (qc_pos hd)])
  · simp [show 1 - pc d = qc d from rfl, ne_of_gt (pc_pos hd), ne_of_gt (qc_pos hd)]

private lemma tendsto_psi {d : ℕ} (hd : 2 ≤ d) : Tendsto (psi d) atTop (𝓝 1) := by
  have ht := (continuousAt_psiE hd).tendsto.comp ((tendsto_slo hd).prodMk_nhds (tendsto_shi hd))
  change Tendsto (fun h => psiE d (slo d h) (shi d h)) atTop (𝓝 1)
  simpa [Function.comp_def, psiE_neutral hd] using ht

private lemma tendsto_shellR {d : ℕ} (hd : 2 ≤ d) : Tendsto (shellR d) atTop (𝓝 1) := by
  have ht := (continuousAt_rE hd).tendsto.comp ((tendsto_slo hd).prodMk_nhds (tendsto_shi hd))
  change Tendsto (fun b => rE d (slo d b) (shi d b)) atTop (𝓝 1)
  simpa [Function.comp_def, rE_neutral hd] using ht

private lemma psi_pos {d : ℕ} (hd : 2 ≤ d) (h : ℕ) : 0 < psi d h := by
  unfold psi psiE
  apply div_pos
  · exact pow_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) _
  · have hpl0 : 0 ≤ min 1 ((1 - shi d h) / qc d) :=
      le_min zero_le_one (div_nonneg (sub_nonneg.2 (shi_le_one hd h)) (qc_pos hd).le)
    exact add_pos_of_pos_of_nonneg (qc_pos hd)
      (mul_nonneg (pc_pos hd).le (pow_nonneg hpl0 _))

private lemma shellR_pos {d b : ℕ} (hd : 2 ≤ d) (hb : 2 ≤ b) : 0 < shellR d b := by
  have hb1 : 1 ≤ b := by omega
  have hshi : 0 < 1 - shi d b := sub_pos.2 (shi_lt_one hd hb1)
  have hslo : 0 < 1 - slo d b :=
    sub_pos.2 (lt_of_le_of_lt (slo_le_shi _ _) (shi_lt_one hd hb1))
  have hsl : 0 < qc d / (1 - slo d b) := div_pos (qc_pos hd) hslo
  have hdc : 0 < min ((1 - shi d b) / qc d) (slo d b * (qc d / (1 - slo d b)) ^ d / pc d) := by
    apply lt_min
    · exact div_pos hshi (qc_pos hd)
    · exact div_pos (mul_pos (slo_pos hd hb) (pow_pos hsl _)) (pc_pos hd)
  unfold shellR rE
  apply div_pos _ hdc
  apply mul_pos
  · apply div_pos _ (pc_pos hd)
    exact div_pos
      (mul_pos (lt_of_lt_of_le (slo_pos hd hb) (slo_le_shi _ _)) hslo) hshi
  · exact pow_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) _

private lemma blkA_abs_le (hd : 2 ≤ n + 1) {b : ℕ} (hb : 2 ≤ b) :
    ∀ (L : ℕ) (t : Pos n → ℝ),
      (∀ s ∈ leaves (full L : PTree n), t s ∈ SCAng.sandI (n + 1) b) →
      ∀ (τ : Pos n → Bool) (s : Pos n),
        |blkA (𝕜 := ℝ) L t τ s| ≤
          (((n + 1 : ℕ) : ℝ)⁻¹) ^ L * (∏ h ∈ range L, psi (n + 1) h) *
            shellR (n + 1) b ^ L := by
  intro L
  induction L with
  | zero =>
      intro t ht τ s
      cases s <;> simp [blkA]
  | succ L ih =>
      intro t ht τ s
      cases s with
      | nil =>
          simp only [blkA, abs_zero]
          have hp : 0 < ∏ h ∈ range (L + 1), psi (n + 1) h :=
            Finset.prod_pos fun h _ => psi_pos hd h
          have hR := shellR_pos hd hb
          have hD : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n + 1)
          positivity
      | cons j s =>
          have ht' : ∀ u, u.length = L → t (j :: u) ∈ SCAng.sandI (n + 1) b := by
            intro u hu
            apply ht (j :: u)
            rw [mem_leaves_full]
            simp [hu]
          have hrec := ih (fun δ => t (j :: δ)) (fun u hu => by
            apply ht'
            exact (mem_leaves_full L u).1 hu) (fun δ => τ (j :: δ)) s
          have hfac := k2F_abs_le hd hb t (fun u hu => ht u ((mem_leaves_full (L + 1) u).2 hu)) τ j (j :: s)
          simp only [blkA, abs_mul, Finset.prod_range_succ, pow_succ]
          calc
            |k2F (𝕜 := ℝ) L t τ j (j :: s)| * |blkA (𝕜 := ℝ) L (fun δ => t (j :: δ)) (fun δ => τ (j :: δ)) s| ≤
                (psi (n + 1) L * shellR (n + 1) b / ((n + 1 : ℕ) : ℝ)) *
                  ((((n + 1 : ℕ) : ℝ)⁻¹) ^ L * (∏ h ∈ range L, psi (n + 1) h) *
                    shellR (n + 1) b ^ L) := by
              apply mul_le_mul hfac hrec (abs_nonneg _)
              have hp : 0 < ∏ h ∈ range L, psi (n + 1) h :=
                Finset.prod_pos fun h _ => psi_pos hd h
              have hR := shellR_pos hd hb
              have hpL := psi_pos hd L
              have hD : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n + 1)
              positivity
            _ = (((n + 1 : ℕ) : ℝ)⁻¹) ^ L * (((n + 1 : ℕ) : ℝ)⁻¹) *
                ((∏ h ∈ range L, psi (n + 1) h) * psi (n + 1) L) *
                  (shellR (n + 1) b ^ L * shellR (n + 1) b) := by
              have hd0 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : n + 1 ≠ 0)
              field_simp [hd0]
              <;> ring

private lemma one_le_qinv {d : ℕ} (hd : 2 ≤ d) : 1 ≤ (qc d)⁻¹ := by
  apply (one_le_inv₀ (qc_pos hd)).2
  have := pc_pos hd
  unfold qc
  linarith

private lemma psi_le_uniform {d : ℕ} (hd : 2 ≤ d) (h : ℕ) : psi d h ≤ (qc d)⁻¹ ^ (d + 1) := by
  have hq := qc_pos hd
  have hqi := one_le_qinv hd
  have hpl0 : 0 ≤ min 1 ((1 - shi d h) / qc d) :=
    le_min zero_le_one (div_nonneg (sub_nonneg.2 (shi_le_one hd h)) hq.le)
  have hN0 : 0 < qc d + pc d * (min 1 ((1 - shi d h) / qc d)) ^ d :=
    add_pos_of_pos_of_nonneg hq (mul_nonneg (pc_pos hd).le (pow_nonneg hpl0 _))
  have hpu : max 1 ((1 - slo d h) / qc d) ≤ (qc d)⁻¹ := by
    apply max_le hqi
    rw [← one_div, div_le_div_iff₀ hq hq]
    have hs := mul_nonneg (slo_nonneg hd h) hq.le
    nlinarith
  have hpow : (max 1 ((1 - slo d h) / qc d)) ^ (d - 1) ≤ (qc d)⁻¹ ^ d := by
    calc
      (max 1 ((1 - slo d h) / qc d)) ^ (d - 1) ≤ ((qc d)⁻¹) ^ (d - 1) :=
        pow_le_pow_left₀ (by positivity) hpu _
      _ ≤ (qc d)⁻¹ ^ d := pow_le_pow_right₀ hqi (Nat.sub_le d 1)
  unfold psi psiE
  calc
    (max 1 ((1 - slo d h) / qc d)) ^ (d - 1) /
        (qc d + pc d * (min 1 ((1 - shi d h) / qc d)) ^ d) ≤ ((qc d)⁻¹ ^ d) / qc d := by
      rw [div_le_div_iff₀ hN0 hq]
      apply mul_le_mul hpow _ hq.le (pow_nonneg (by positivity) _)
      have := pc_pos hd
      have := mul_nonneg (pc_pos hd).le (pow_nonneg hpl0 d)
      linarith
    _ = (qc d)⁻¹ ^ (d + 1) := by rw [div_eq_inv_mul, pow_succ]; ring

private lemma prod_le_prefix_geom {f : ℕ → ℝ} (hf0 : ∀ h, 0 < f h) {M K : ℝ}
    (hM : 1 ≤ M) (hK : 1 ≤ K) (H₀ : ℕ) (hfM : ∀ h, f h ≤ M)
    (hfK : ∀ h, H₀ ≤ h → f h ≤ K) (L : ℕ) :
    ∏ h ∈ range L, f h ≤ M ^ H₀ * K ^ L := by
  have hM0 : 0 ≤ M := le_trans zero_le_one hM
  have hK0 : 0 ≤ K := le_trans zero_le_one hK
  have hprefix : ∀ m : ℕ, m ≤ H₀ → ∏ h ∈ range m, f h ≤ M ^ H₀ := by
    intro m hm
    calc
      ∏ h ∈ range m, f h ≤ ∏ _h ∈ range m, M := by
        exact Finset.prod_le_prod₀ (fun h _ => (hf0 h).le) (fun h _ => hfM h)
      _ = M ^ m := by rw [Finset.prod_const, Finset.card_range]
      _ ≤ M ^ H₀ := pow_le_pow_right₀ hM hm
  by_cases hL : L ≤ H₀
  · calc
      ∏ h ∈ range L, f h ≤ M ^ H₀ := hprefix L hL
      _ = M ^ H₀ * 1 := by ring
      _ ≤ M ^ H₀ * K ^ L := mul_le_mul_of_nonneg_left (one_le_pow₀ hK) (pow_nonneg hM0 _)
  · obtain ⟨r, rfl⟩ : ∃ r, L = H₀ + r := ⟨L - H₀, by omega⟩
    rw [prod_range_add]
    have htail : ∏ x ∈ range r, f (H₀ + x) ≤ K ^ r := by
      calc
        ∏ x ∈ range r, f (H₀ + x) ≤ ∏ _x ∈ range r, K := by
          exact Finset.prod_le_prod₀ (fun x _ => (hf0 _).le)
            (fun x _ => hfK _ (Nat.le_add_right H₀ x))
        _ = K ^ r := by rw [Finset.prod_const, Finset.card_range]
    calc
      (∏ h ∈ range H₀, f h) * (∏ x ∈ range r, f (H₀ + x)) ≤ M ^ H₀ * K ^ r := by
        exact mul_le_mul (hprefix H₀ le_rfl) htail
          (Finset.prod_nonneg fun x _ => (hf0 _).le) (pow_nonneg hM0 _)
      _ ≤ M ^ H₀ * K ^ (H₀ + r) := by
        apply mul_le_mul_of_nonneg_left _ (pow_nonneg hM0 _)
        exact pow_le_pow_right₀ hK (by omega)

/-- Frozen `lemmaT` statement, proved from the `(K2)` envelope and the two limits above. -/
theorem lemmaT_proof (hd : 2 ≤ n + 1) : LemmaTStmt n := by
  intro α hα
  have hD0 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n + 1)
  have hD1 : (1 : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hd
  have hδ : 0 < (1 - α) / 3 := by linarith
  let K : ℝ := ((n + 1 : ℕ) : ℝ) ^ ((1 - α) / 3)
  have hK : 1 < K := Real.one_lt_rpow hD1 hδ
  obtain ⟨H₀, hH₀⟩ := eventually_atTop.1 ((tendsto_order.1 (tendsto_psi hd)).2 K hK)
  obtain ⟨bR, hbR⟩ := eventually_atTop.1 ((tendsto_order.1 (tendsto_shellR hd)).2 K hK)
  let M : ℝ := (qc (n + 1))⁻¹ ^ (n + 2)
  have hM : 1 ≤ M := one_le_pow₀ (one_le_qinv hd)
  have htend : Tendsto (fun N : ℕ => ((n + 1 : ℕ) : ℝ) ^ ((1 - α) / 3 * (N : ℝ))) atTop atTop :=
    (tendsto_rpow_atTop_of_base_gt_one _ hD1).comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop hδ)
  obtain ⟨N, hN⟩ := (tendsto_atTop_atTop.1 htend (M ^ H₀))
  refine ⟨H₀ + N + 1, bR + 2, by omega, by omega, ?_⟩
  intro L hL b hb t ht τ s
  have hNL : N ≤ L := by omega
  have hH0L : H₀ ≤ L := by omega
  have hb2 : 2 ≤ b := by omega
  have hbRb : bR ≤ b := by omega
  have hKpow (m : ℕ) : K ^ m = ((n + 1 : ℕ) : ℝ) ^ ((1 - α) / 3 * (m : ℝ)) := by
    dsimp [K]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hD0.le]
  have habs : M ^ H₀ ≤ K ^ L := by
    rw [hKpow]
    exact hN L hNL
  have hprod : ∏ h ∈ range L, psi (n + 1) h ≤ M ^ H₀ * K ^ L :=
    prod_le_prefix_geom (psi_pos hd) hM hK.le H₀ (psi_le_uniform hd)
      (fun h hh => (hH₀ h hh).le) L
  have hRb : shellR (n + 1) b ≤ K := (hbR b hbRb).le
  have hRpow : shellR (n + 1) b ^ L ≤ K ^ L :=
    pow_le_pow_left₀ (shellR_pos hd hb2).le hRb _
  have hbound := blkA_abs_le hd hb2 L t ht τ s
  have hE0 : 0 ≤ (((n + 1 : ℕ) : ℝ)⁻¹) ^ L := by positivity
  have hK0 : 0 ≤ K := le_trans zero_le_one hK.le
  have hM0 : 0 ≤ M := le_trans zero_le_one hM
  calc
    |blkA (𝕜 := ℝ) L t τ s| ≤ (((n + 1 : ℕ) : ℝ)⁻¹) ^ L *
        (∏ h ∈ range L, psi (n + 1) h) * shellR (n + 1) b ^ L := hbound
    _ ≤ (((n + 1 : ℕ) : ℝ)⁻¹) ^ L * (M ^ H₀ * K ^ L) * K ^ L := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left hprod hE0) hRpow
        (pow_nonneg (shellR_pos hd hb2).le _)
        (mul_nonneg hE0 (mul_nonneg (pow_nonneg hM0 _) (pow_nonneg hK0 _)))
    _ ≤ (((n + 1 : ℕ) : ℝ)⁻¹) ^ L * (K ^ L * K ^ L) * K ^ L := by
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg hK0 _)
      apply mul_le_mul_of_nonneg_left _ hE0
      exact mul_le_mul_of_nonneg_right habs (pow_nonneg hK0 _)
    _ = ((n + 1 : ℕ) : ℝ) ^ (-(α * (L : ℝ))) := by
      have hinv : (((n + 1 : ℕ) : ℝ)⁻¹) ^ L = ((n + 1 : ℕ) : ℝ) ^ (-(L : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_neg_one, ← Real.rpow_mul hD0.le]
        congr 1
        ring
      rw [hinv, hKpow]
      rw [← Real.rpow_add hD0, ← Real.rpow_add hD0, ← Real.rpow_add hD0]
      congr 1
      push_cast
      ring

end CritFPTAS.SC.Proj.N
