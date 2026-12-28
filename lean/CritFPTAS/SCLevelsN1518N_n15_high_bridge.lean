import CritFPTAS.SCLevelsN1518Defs

/-!
# SC-LEVELS F3a/F3b quick node `n15_high_bridge` (`levels.md:227–240`)

Proves `N15HighBridgeStmt d` verbatim as `CritFPTAS.SCLevelsN1518.N.n15_high_bridge_proof`.
Zero `sorry`, standard axioms only.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Finset Real

namespace CritFPTAS.SCLevelsN1518.N

open CritFPTAS.SCLevelsN1518 CritFPTAS.ConcreteD CritFPTAS.SCLevels

private theorem mR_eq_of_compOf_n15 {Λ : Type} [Fintype Λ] [DecidableEq Λ]
    {H : SimpleGraph Λ} {mR : Λ → ℕ} (hmR : ∀ α β, H.Adj α β → mR α = mR β)
    {S : Finset Λ} {α β : Λ} (hα : α ∈ S) (hβ : β ∈ compOf H S α) : mR β = mR α := by
  obtain ⟨_, hreach⟩ := (mem_compOf_iff hα).1 hβ
  obtain ⟨p⟩ := hreach
  suffices h : ∀ {u v : (S : Set Λ)}, (H.induce (S : Set Λ)).Walk u v → mR v.1 = mR u.1 from h p
  intro u v q
  induction q with
  | nil => rfl
  | @cons x y z hxy _ ih => exact ih.trans (hmR x.1 y.1 hxy).symm

/-- The `δ` cap of the review-round `kappa0 > 0` argument: `min(m₀/(2(B₂+1)), 6 g_E, 6 g_A)` with
`m₀ = min(c₁, c₂(1))` at `ε = 0`, `g_E = m₀ − 2 b₅/C₊`, `g_A = c₁(ε=0) − b₅/C₋`. -/
private def δcapK (d Cm Cp : ℕ) (ct B2 : ℝ) : ℝ :=
  min (min (c1N9 d ct 0) (c2N9 d ct Cm 1 0) / (2 * (B2 + 1)))
    (min (6 * (min (c1N9 d ct 0) (c2N9 d ct Cm 1 0) - 2 * (b5N5 d / (Cp : ℝ))))
      (6 * (c1N9 d ct 0 - b5N5 d / (Cm : ℝ))))

private theorem δcapK_pos {d Cm Cp : ℕ} {ct B2 : ℝ} (hB2 : 0 ≤ B2)
    (hA2 : b5N5 d / (Cm : ℝ) < c1N9 d ct 0)
    (hE : b5N5 d / (Cp : ℝ) < min (c1N9 d ct 0) (c2N9 d ct Cm 1 0) / 2) (hb5 : 0 ≤ b5N5 d / (Cp : ℝ)) :
    0 < δcapK d Cm Cp ct B2 := by
  unfold δcapK
  refine lt_min (div_pos (by linarith) (by positivity)) (lt_min (by linarith) (by linarith))

/-- **Generalized `kappa0 > 0`** (review round P5): under `CmCpOK`'s two strict inequalities (the
`ε → 0` limits of `kappa0_pos`'s `hA2`, `hE`), `1 ≤ C₋`, `1/4 ≤ c_t`, `0 < δ ≤ δcapK`, and
`M₀ > 3 log d/(2 C₋ δ)` (which forces `ε(1/M₀) < δ/36`). -/
private theorem kappa0_pos_gen {d Cm Cp M0 : ℕ} {ct : ℝ} (hd : 2 ≤ d) (hct1 : 1 / 4 ≤ ct)
    (hCm1 : 1 ≤ Cm) (hCp1 : 1 ≤ Cp)
    (hA2 : b5N5 d / (Cm : ℝ) < c1N9 d ct 0)
    (hE : b5N5 d / (Cp : ℝ) < min (c1N9 d ct 0) (c2N9 d ct Cm 1 0) / 2)
    {B2 δ c14 : ℝ} (hB2 : 0 ≤ B2) (hδ : 0 < δ) (hδle : δ ≤ δcapK d Cm Cp ct B2)
    (hM0 : 3 * Real.log d / (2 * (Cm : ℝ) * δ) < (M0 : ℝ)) (hM0_1 : 1 ≤ M0) (hc14 : 0 < c14) :
    let ε : ℝ := epsN9 d ct Cm (1 / (M0 : ℝ))
    0 < Probe3LEVELS.kappa0
      (c1N9 d ct ε) (c2N9 d ct Cm 1 ε) (c2N9 d ct Cm (1 / (M0 : ℝ)) ε)
      (B2 * δ) (b5N5 d) δ c14 Cm Cp M0 := by
  intro ε
  set L := Real.log d with hLdef
  have hL : 0 < L := Real.log_pos (by exact_mod_cast (by omega : 1 < d))
  have hCmr : (1 : ℝ) ≤ Cm := by exact_mod_cast hCm1
  have hCpr : (1 : ℝ) ≤ Cp := by exact_mod_cast hCp1
  have hM0r : (1 : ℝ) ≤ M0 := by exact_mod_cast hM0_1
  have hb5 : b5N5 d = 3 * L := rfl
  have hb5Cp : 0 ≤ b5N5 d / (Cp : ℝ) := by rw [hb5]; positivity
  set m0 := min (c1N9 d ct 0) (c2N9 d ct Cm 1 0) with hm0def
  have hm0 : 0 < m0 := by linarith
  -- `ε(1/M₀) < δ/36`
  have hε2 : ε ≤ (1 / (M0 : ℝ)) * L / (24 * (Cm : ℝ)) := min_le_right _ _
  have hε0 : 0 ≤ ε := by
    refine le_min (by nlinarith) (by positivity)
  have hL3 : 3 * L < (M0 : ℝ) * (2 * (Cm : ℝ) * δ) := by
    rwa [div_lt_iff₀ (by positivity)] at hM0
  have hεδ : 36 * ε ≤ δ := by
    have h1 : ε * (24 * (Cm : ℝ) * (M0 : ℝ)) ≤ L := by
      have : (1 / (M0 : ℝ)) * L / (24 * (Cm : ℝ)) = L / (24 * (Cm : ℝ) * (M0 : ℝ)) := by
        field_simp
      rw [this] at hε2
      rwa [le_div_iff₀ (by positivity)] at hε2
    have hpos : 0 < 24 * (Cm : ℝ) * (M0 : ℝ) := by positivity
    by_contra hcon
    push Not at hcon
    have h2 : δ * (24 * (Cm : ℝ) * (M0 : ℝ)) < 36 * ε * (24 * (Cm : ℝ) * (M0 : ℝ)) :=
      mul_lt_mul_of_pos_right hcon hpos
    nlinarith
  have hc1e : c1N9 d ct ε = c1N9 d ct 0 - 3 * ε := by unfold c1N9; ring
  have hc2e : c2N9 d ct Cm 1 ε = c2N9 d ct Cm 1 0 - 3 * ε := by unfold c2N9; ring
  have hmine : min (c1N9 d ct ε) (c2N9 d ct Cm 1 ε) = m0 - 3 * ε := by
    rw [hc1e, hc2e, min_sub_sub_right]
  have hδ1 : δ ≤ m0 / (2 * (B2 + 1)) := le_trans hδle (min_le_left _ _)
  have hδ2 : δ ≤ 6 * (m0 - 2 * (b5N5 d / (Cp : ℝ))) :=
    le_trans hδle (le_trans (min_le_right _ _) (min_le_left _ _))
  have hδ3 : δ ≤ 6 * (c1N9 d ct 0 - b5N5 d / (Cm : ℝ)) :=
    le_trans hδle (le_trans (min_le_right _ _) (min_le_right _ _))
  have hδ1' : δ * (2 * (B2 + 1)) ≤ m0 := by rwa [le_div_iff₀ (by positivity)] at hδ1
  have hc3 : (1 / (M0 : ℝ)) * L / (8 * (Cm : ℝ)) ≤ c2N9 d ct Cm (1 / (M0 : ℝ)) ε :=
    c2N9_apriori hd hCm1 (by rw [div_le_one (by linarith)]; exact hM0r) hct1 hε2
  have hc3pos : 0 < c2N9 d ct Cm (1 / (M0 : ℝ)) ε := lt_of_lt_of_le (by positivity) hc3
  apply Probe3LEVELS.kappa0_pos
  · rw [hmine]; linarith
  · rw [hmine]; nlinarith
  · rw [hc1e]; linarith
  · exact hc3pos
  · rw [hb5, div_lt_iff₀ (by positivity : (0 : ℝ) < (M0 : ℝ) * (Cm : ℝ))]
    nlinarith
  · exact hc14

/-- **Node 11 (`n15_high_bridge`) proved** (`levels.md:227–240`): high levels `r ≥ N₁` of
`PerLevelN15` from `LVN15Stmt d`, `LVN13Stmt d`, and `LVN14Stmt d`. -/
theorem n15_high_bridge_proof {d : ℕ} (hd : 2 ≤ d) : N15HighBridgeStmt d := by
  classical
  intro h15 h13 h14 rc P C2t m_lab hCmCp hmult hm_lab hP hTree
  obtain ⟨hCm, hCp, hA2, hE⟩ := hCmCp
  have hL : 0 < Real.log d := Real.log_pos (by exact_mod_cast (by omega : 1 < d))
  set A0 : ℕ := max 4 (rc.CB + 1) with hA0def
  have hA0_4 : 4 ≤ A0 := le_max_left _ _
  have hCB_lt : rc.CB < A0 := Nat.lt_of_succ_le (le_max_right _ _)
  set m0 : ℕ := ⌈rc.mult⌉₊ with hm0def
  set ct : ℝ := 1 / 2 - 1 / (A0 : ℝ) with hctdef
  obtain ⟨δ13, hδ13, h13'⟩ := h13 P C2t hP hTree
  obtain ⟨δ14, hδ14, h14'⟩ := h14 P C2t hP hTree
  have hct1 : 1 / 4 ≤ ct := (ctRC_bounds rc).1
  have hb5Cp : 0 ≤ b5N5 d / (rc.Cp : ℝ) := by unfold b5N5; positivity
  set δcap : ℝ := δcapK d rc.Cm rc.Cp ct (b2N13 d : ℝ) with hδcapdef
  have hδcap : 0 < δcap := δcapK_pos (Nat.cast_nonneg _) hA2 hE hb5Cp
  refine ⟨min δ13 (min δ14 δcap), lt_min hδ13 (lt_min hδ14 hδcap), fun δ hδ hδle => ?_⟩
  have hδ13le : δ ≤ δ13 := le_trans hδle (min_le_left _ _)
  have hδ14le : δ ≤ δ14 := le_trans hδle (le_trans (min_le_right _ _) (min_le_left _ _))
  have hδcaple : δ ≤ δcap := le_trans hδle (le_trans (min_le_right _ _) (min_le_right _ _))
  obtain ⟨r13, C13, hr13, hC13, h13''⟩ := h13' δ hδ hδ13le
  obtain ⟨c14, hc14, h14''⟩ := h14' δ hδ hδ14le
  set M0 : ℕ := ⌈3 * Real.log d / (2 * (rc.Cm : ℝ) * δ)⌉₊ + 1 with hM0def
  have hM0_1 : 1 ≤ M0 := Nat.le_add_left 1 _
  have hM0_gt : 3 * Real.log d / (2 * (rc.Cm : ℝ) * δ) < (M0 : ℝ) := by
    rw [hM0def]; push_cast; linarith [Nat.le_ceil (3 * Real.log d / (2 * (rc.Cm : ℝ) * δ))]
  set ε : ℝ := epsN9 d ct rc.Cm (1 / (M0 : ℝ)) with hεdef
  have hct_pos : 0 < ct := by
    have hA0r : (4 : ℝ) ≤ A0 := by exact_mod_cast hA0_4
    have : 1 / (A0 : ℝ) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    dsimp [ct]; linarith
  have hε : 0 < ε := lt_min (by positivity) (by positivity)
  obtain ⟨C5, C1, C2, C3, hC5, hC1, hC2, hC3, h15'⟩ :=
    h15 rc.K rc.Cadm A0 rc.CB m0 hA0_4 hCB_lt rc.Cm M0 (by omega) hM0_1 ε hε le_rfl
  obtain ⟨r14, C14, hr14, hC14, h14'''⟩ :=
    h14'' (3 * (m0 : ℝ) * C5) (b5N5 d / ((M0 : ℝ) * (rc.Cm : ℝ))) m_lab
      (by positivity) (by unfold b5N5; positivity) hm_lab
  set N1min : ℕ := max (max r13 r14) (2 * A0) with hN1mindef
  have hN1min_1 : 1 ≤ N1min := le_trans hr13 (le_trans (le_max_left _ _) (le_max_left _ _))
  set κ : ℝ := Probe3LEVELS.kappa0 (c1N9 d ct ε) (c2N9 d ct rc.Cm 1 ε)
      (c2N9 d ct rc.Cm (1 / (M0 : ℝ)) ε) ((b2N13 d : ℝ) * δ) (b5N5 d) δ c14 rc.Cm rc.Cp M0
    with hκdef
  have hκ : 0 < κ := kappa0_pos_gen hd hct1 (by omega) (by omega) hA2 hE (Nat.cast_nonneg _) hδ hδcaple hM0_gt hM0_1 hc14
  set ChiRaw : ℝ := Probe3LEVELS.Cn15 (m0 : ℝ) C5 C1
    (C2 * (d : ℝ) ^ (2 * (1 + rc.CB + 1))) (C3 * (d : ℝ) ^ (2 * (1 + rc.CB + 1)))
    (m_lab : ℝ) C13 C14 with hChiRawdef
  set Chi : ℝ := max ChiRaw 1 with hChidef
  refine ⟨N1min, Chi, κ, hN1min_1, lt_of_lt_of_le one_pos (le_max_right _ _), hκ, ?_⟩
  intro N1 hN1 V _ _ G _ hdeg v t hbb rp hRowOK hMult hRec ν hν hν1 hac m₁ o₁ r hr
  have hN1_r13 : r13 ≤ N1 := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN1
  have hN1_r14 : r14 ≤ N1 := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN1
  have hN1_A0 : 2 * A0 ≤ N1 := le_trans (le_max_right _ _) hN1
  set J := winLongRows rp m₁ o₁ with hJdef
  obtain ⟨Λ, _, _, Ls, lab, hLabOK, _, hChangeEq, hEllRet, hEllUnret, hLabMult⟩ := hRec m₁ o₁
  have hZ1 : 1 ≤ zN5 G d (bbList v t) := zN5_ge_one G hd hdeg _
  have hK0 : 0 ≤ SCProb.kl ν (SCCutsPre.muC G d) :=
    SCProb.kl_nonneg_of_le ν _ hν (muC_nonneg G hd) hac (by rw [muC_sum G hd, hν1])
  -- Restricted `LvRows` on `ι := {i // i ∈ J}`
  let FJ : LvRows V d {i // i ∈ J} :=
    { pos := fun i => rp.F.pos i.1
      T := fun i => rp.F.T i.1
      y := fun i => rp.F.y i.1
      W := fun i => rp.F.W i.1
      pm := fun i => rp.F.pm i.1 }
  have hFJ_OK : ∀ i : {i // i ∈ J}, RowOK G d v t rc.K rc.Cadm rc.CB 1 FJ i := fun i => by
    have h := hRowOK i.1 (mem_filter.1 i.2).1
    exact ⟨h.pos_le, h.adj, h.fwd, h.wlo, h.whi, h.adm, h.ymem, h.ylen⟩
  have hFJ_mult : ∀ p : ℕ, ((univ : Finset {i // i ∈ J}).filter (fun i => FJ.pos i = p)).card ≤ m0 := by
    intro p
    have hcard_r : (((univ : Finset {i // i ∈ J}).filter (fun i => FJ.pos i = p)).card : ℝ) ≤
        (m0 : ℝ) := by
      have h1 : (((univ : Finset {i // i ∈ J}).filter (fun i => FJ.pos i = p)).card : ℝ) =
          ∑ i ∈ J, Probe3LEVELS.ind (rp.F.pos i = p) := by
        rw [← Finset.sum_boole,
          Finset.sum_coe_sort J (fun i => if rp.F.pos i = p then (1 : ℝ) else 0)]
        refine sum_congr rfl fun i _ => ?_
        by_cases h : rp.F.pos i = p <;> simp [Probe3LEVELS.ind, h]
      have hsub : J ⊆ (rowsL rp).filter (fun i => i.len = m₁ ∧ i.off = o₁) := fun i hi => by
        rw [hJdef, winLongRows, mem_filter] at hi
        rw [mem_filter]; exact ⟨hi.1, hi.2.1, hi.2.2.1⟩
      have h2 : ∑ i ∈ J, Probe3LEVELS.ind (rp.F.pos i = p) ≤ rc.mult :=
        (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Probe3LEVELS.ind_nonneg _).trans
          (hMult m₁ o₁ p)
      exact (h1.le.trans h2).trans (Nat.le_ceil rc.mult)
    exact_mod_cast hcard_r
  -- Wire the §4 record interface of `LVN15Stmt`
  let Rec := recSet G P N1 r δ Λ Ls
  let sel : Finset (RecItem G d P N1 r Λ Ls) → {i // i ∈ J} → Prop :=
    fun q i => ∃ S ∈ q, ∃ (k : Fin 3) (hR : S.1.1.val < rp.F.R i.1),
      lab S.1.1.val ⟨(i, k), hR⟩ ∈ S.1.2
  let U : ({i // i ∈ J} × Fin 3) → (V → Bool) → Prop := fun x σ =>
    ∃ (hR : r < rp.F.R x.1.1),
      isUnretained ((Ls r).prox G P.K0 r) ((Ls r).mR P.c0 r) (Real.exp (-δ * r)) ((Ls r).S G)
        (lab r ⟨x, hR⟩) σ
  have hsel : ∀ σ (i : {i // i ∈ J}), r < FJ.R i → ellC rp i.1 σ ≤ r →
      (r : ℕ∞) < SC.Phi.Geo3.capHi G v rc.Cm (FJ.pos i) → sel (Rec σ) i := by
    intro σ i hR hell _
    obtain ⟨l, hN1l, hlr, k, hret⟩ := hEllRet r hr σ i hR hell
    set α := lab l ⟨(i, k), lt_of_le_of_lt hlr hR⟩
    set H := (Ls l).prox G P.K0 l
    set mR := (Ls l).mR P.c0 l
    set mSet := markedSet (Real.exp (-δ * l)) ((Ls l).S G) σ
    set C := compOf H mSet α
    have hαm : α ∈ mSet := mem_filter.2 ⟨mem_univ _, hret.1⟩
    have hmRall : ∀ β ∈ C, mR β ≤ C.card := fun β hβ => by
      dsimp [mR]
      rw [mR_eq_of_compOf_n15 (fun _ _ h => (Ls l).mR_eq_of_prox G P.K0 l P.c0 h) hαm hβ]
      exact hret.2
    let S : RecItem G d P N1 r Λ Ls :=
      ⟨⟨⟨l, Nat.lt_succ_of_le hlr⟩, C⟩, hN1l, isConn_compOf hαm, hmRall⟩
    exact ⟨S, mem_filter.2 ⟨mem_univ _, α, mem_compOf_self hαm, rfl⟩, k,
      lt_of_le_of_lt hlr hR, mem_compOf_self hαm⟩
  have hsz : ∀ q : Finset (RecItem G d P N1 r Λ Ls),
      ∑ i : {i // i ∈ J}, Probe3LEVELS.ind (Probe3LEVELS.gRec r FJ.R
          (fun j => SC.Phi.Geo3.capHi G v rc.Cm (FJ.pos j)) sel q i) ≤
        (m_lab : ℝ) * recSz q := by
    intro q
    have hle_sel : ∑ i : {i // i ∈ J}, Probe3LEVELS.ind (Probe3LEVELS.gRec r FJ.R
        (fun j => SC.Phi.Geo3.capHi G v rc.Cm (FJ.pos j)) sel q i) ≤
        ∑ i : {i // i ∈ J}, Probe3LEVELS.ind (sel q i) :=
      sum_le_sum fun i _ => Probe3LEVELS.ind_mono fun h => h.1
    refine hle_sel.trans ?_
    have h1 : ∀ i : {i // i ∈ J}, Probe3LEVELS.ind (sel q i) ≤
        ∑ S ∈ q, ∑ k : Fin 3,
          Probe3LEVELS.ind (∃ hR : S.1.1.val < rp.F.R i.1, lab S.1.1.val ⟨(i, k), hR⟩ ∈ S.1.2) := by
      intro i
      by_cases hs : sel q i
      · obtain ⟨S, hSq, k, hR, hk⟩ := hs
        rw [Probe3LEVELS.ind_true ⟨S, hSq, k, hR, hk⟩]
        calc (1 : ℝ) = Probe3LEVELS.ind (∃ hR' : S.1.1.val < rp.F.R i.1,
                lab S.1.1.val ⟨(i, k), hR'⟩ ∈ S.1.2) := (Probe3LEVELS.ind_true ⟨hR, hk⟩).symm
          _ ≤ ∑ k' : Fin 3, Probe3LEVELS.ind (∃ hR' : S.1.1.val < rp.F.R i.1,
                lab S.1.1.val ⟨(i, k'), hR'⟩ ∈ S.1.2) :=
              single_le_sum (f := fun k' : Fin 3 => Probe3LEVELS.ind
                (∃ hR' : S.1.1.val < rp.F.R i.1, lab S.1.1.val ⟨(i, k'), hR'⟩ ∈ S.1.2))
                (fun _ _ => Probe3LEVELS.ind_nonneg _) (mem_univ k)
          _ ≤ ∑ S' ∈ q, ∑ k' : Fin 3, Probe3LEVELS.ind (∃ hR' : S'.1.1.val < rp.F.R i.1,
                lab S'.1.1.val ⟨(i, k'), hR'⟩ ∈ S'.1.2) :=
              single_le_sum (f := fun S' => ∑ k' : Fin 3, Probe3LEVELS.ind
                (∃ hR' : S'.1.1.val < rp.F.R i.1, lab S'.1.1.val ⟨(i, k'), hR'⟩ ∈ S'.1.2))
                (fun _ _ => sum_nonneg fun _ _ => Probe3LEVELS.ind_nonneg _) hSq
      · rw [Probe3LEVELS.ind_false hs]
        exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => Probe3LEVELS.ind_nonneg _
    calc ∑ i : {i // i ∈ J}, Probe3LEVELS.ind (sel q i)
        ≤ ∑ i : {i // i ∈ J}, ∑ S ∈ q, ∑ k : Fin 3,
            Probe3LEVELS.ind (∃ hR : S.1.1.val < rp.F.R i.1, lab S.1.1.val ⟨(i, k), hR⟩ ∈ S.1.2) :=
          sum_le_sum fun i _ => h1 i
      _ = ∑ S ∈ q, ∑ x : {i // i ∈ J} × Fin 3,
            Probe3LEVELS.ind (∃ hR : S.1.1.val < rp.F.R x.1.1, lab S.1.1.val ⟨x, hR⟩ ∈ S.1.2) := by
          rw [sum_comm]
          exact sum_congr rfl fun S _ =>
            (Fintype.sum_prod_type (fun x : {i // i ∈ J} × Fin 3 =>
              Probe3LEVELS.ind (∃ hR : S.1.1.val < rp.F.R x.1.1, lab S.1.1.val ⟨x, hR⟩ ∈ S.1.2))).symm
      _ ≤ ∑ S ∈ q, (m_lab : ℝ) * recItemSz S := by
          refine sum_le_sum fun S _ => ?_
          let Act := {x : {i // i ∈ J} × Fin 3 // S.1.1.val < rp.F.R x.1.1}
          have hact : ∑ x : {i // i ∈ J} × Fin 3,
                Probe3LEVELS.ind (∃ hR : S.1.1.val < rp.F.R x.1.1, lab S.1.1.val ⟨x, hR⟩ ∈ S.1.2) =
              ∑ y : Act, Probe3LEVELS.ind (lab S.1.1.val y ∈ S.1.2) := by
            symm
            have hfilt : ∑ y : Act, Probe3LEVELS.ind (lab S.1.1.val y ∈ S.1.2) =
                ∑ x ∈ (univ : Finset ({i // i ∈ J} × Fin 3)).filter
                  (fun x => S.1.1.val < rp.F.R x.1.1),
                  Probe3LEVELS.ind (∃ hR : S.1.1.val < rp.F.R x.1.1,
                    lab S.1.1.val ⟨x, hR⟩ ∈ S.1.2) := by
              refine Finset.sum_bij (fun y _ => y.1) ?_ ?_ ?_ ?_
              · intro y _; exact mem_filter.2 ⟨mem_univ _, y.2⟩
              · intro y₁ _ y₂ _ h; exact Subtype.ext h
              · intro x hx; exact ⟨⟨x, (mem_filter.1 hx).2⟩, mem_univ _, rfl⟩
              · intro y _; congr 1; exact propext ⟨fun h => ⟨y.2, h⟩, fun ⟨_, h⟩ => h⟩
            rw [hfilt, sum_filter]
            refine sum_congr rfl fun x _ => ?_
            by_cases hR : S.1.1.val < rp.F.R x.1.1
            · rw [if_pos hR]
            · rw [if_neg hR, Probe3LEVELS.ind_false (fun ⟨hR', _⟩ => hR hR')]
          rw [hact]
          have hfib : ∑ y : Act, Probe3LEVELS.ind (lab S.1.1.val y ∈ S.1.2) =
              ∑ α ∈ S.1.2, (((univ : Finset Act).filter (fun y => lab S.1.1.val y = α)).card : ℝ) := by
            have hleft : ∑ y : Act, Probe3LEVELS.ind (lab S.1.1.val y ∈ S.1.2) =
                ∑ y ∈ (univ : Finset Act).filter (fun y => lab S.1.1.val y ∈ S.1.2), (1 : ℝ) := by
              rw [sum_filter]
              refine sum_congr rfl fun y _ => ?_
              by_cases h : lab S.1.1.val y ∈ S.1.2 <;> simp [Probe3LEVELS.ind, h]
            rw [hleft, ← Finset.sum_fiberwise_of_maps_to (g := lab S.1.1.val)
              (fun y hy => (mem_filter.1 hy).2)]
            refine sum_congr rfl fun α hα => ?_
            have hfeq : ((univ : Finset Act).filter (fun y => lab S.1.1.val y ∈ S.1.2)).filter
                (fun y => lab S.1.1.val y = α) =
                (univ : Finset Act).filter (fun y => lab S.1.1.val y = α) := by
              ext y; simp only [mem_filter, mem_univ, true_and]
              exact ⟨fun h => h.2, fun h => ⟨h ▸ hα, h⟩⟩
            rw [hfeq, sum_const, nsmul_eq_mul, mul_one]
          rw [hfib]
          calc ∑ α ∈ S.1.2, (((univ : Finset Act).filter (fun y => lab S.1.1.val y = α)).card : ℝ)
              ≤ ∑ _α ∈ S.1.2, (m_lab : ℝ) :=
                sum_le_sum fun α _ => by exact_mod_cast hLabMult S.1.1.val S.2.1 α
            _ = (m_lab : ℝ) * recItemSz S := by
                unfold recItemSz; rw [sum_const, nsmul_eq_mul, mul_comm]
      _ = (m_lab : ℝ) * recSz q := by unfold recSz; rw [mul_sum]
  have hN13_ok := h13'' N1 hN1_r13 V G hdeg (zN5 G d (bbList v t)) hZ1 Λ Ls hLabOK r hr ν hν hν1 hac
  have hA3pt : ∀ (x : {i // i ∈ J} × Fin 3) (σ : V → Bool),
      r < FJ.R x.1 → A0 * (1 + 1) + (N1 - 2 * A0) ≤ r → r < ellC rp x.1.1 σ →
      |rowS G v FJ r x σ| ≤ Real.exp (-δ * r) ∨ U x σ := by
    intro x σ hR _ hell
    have heq : rowS G v FJ r x σ = (Ls r).S G (lab r ⟨x, hR⟩) σ := hChangeEq r hr x hR σ
    rw [heq]
    by_cases hmk : Real.exp (-δ * r) < |(Ls r).S G (lab r ⟨x, hR⟩) σ|
    · right
      have hnot := hEllUnret r hr σ x hR hell
      refine ⟨hR, hmk, ?_⟩
      by_contra hge
      exact hnot ⟨hmk, Nat.le_of_not_lt hge⟩
    · left; exact le_of_not_gt hmk
  have hN14_ok : ∀ I : Finset ({i // i ∈ J} × Fin 3),
      (I.card : ℝ) ≤ (3 * (m0 : ℝ) * C5) *
          Real.exp ((b5N5 d / ((M0 : ℝ) * (rc.Cm : ℝ))) * r) * zN5 G d (bbList v t) →
      ∑ σ, ν σ * ∑ x ∈ I, Probe3LEVELS.ind (U x σ) ≤
        C14 * Real.exp (-c14 * r) * (zN5 G d (bbList v t) + SCProb.kl ν (SCCutsPre.muC G d)) := by
    intro I hI
    let ActR := {x : {i // i ∈ J} × Fin 3 // r < rp.F.R x.1.1}
    let Iact : Finset ActR := univ.filter (fun y => y.1 ∈ I)
    have hIcard : Iact.card ≤ I.card := by
      have hinj : Set.InjOn Subtype.val (Iact : Set ActR) := fun _ _ _ _ h => Subtype.ext h
      calc Iact.card = (Iact.image Subtype.val).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ I.card := card_le_card fun x hx => by
            obtain ⟨y, hy, rfl⟩ := mem_image.1 hx
            exact (mem_filter.1 hy).2
    have hIact_bd : (Iact.card : ℝ) ≤ (3 * (m0 : ℝ) * C5) *
        Real.exp ((b5N5 d / ((M0 : ℝ) * (rc.Cm : ℝ))) * r) * zN5 G d (bbList v t) :=
      le_trans (by exact_mod_cast hIcard) hI
    have hsum_eq : ∀ σ, ∑ x ∈ I, Probe3LEVELS.ind (U x σ) =
        ∑ y ∈ Iact, Probe3LEVELS.ind (isUnretained ((Ls r).prox G P.K0 r) ((Ls r).mR P.c0 r)
          (Real.exp (-δ * r)) ((Ls r).S G) (lab r y) σ) := by
      intro σ
      have h1 : ∑ y ∈ Iact, Probe3LEVELS.ind (isUnretained ((Ls r).prox G P.K0 r) ((Ls r).mR P.c0 r)
            (Real.exp (-δ * r)) ((Ls r).S G) (lab r y) σ) =
          ∑ x ∈ I.filter (fun x => r < rp.F.R x.1.1), Probe3LEVELS.ind (U x σ) := by
        refine Finset.sum_bij (fun y _ => y.1) ?_ ?_ ?_ ?_
        · intro y hy; exact mem_filter.2 ⟨(mem_filter.1 hy).2, y.2⟩
        · intro y₁ _ y₂ _ h; exact Subtype.ext h
        · intro x hx
          obtain ⟨hxI, hxR⟩ := mem_filter.1 hx
          exact ⟨⟨x, hxR⟩, mem_filter.2 ⟨mem_univ _, hxI⟩, rfl⟩
        · intro y _
          congr 1; exact propext ⟨fun h => ⟨y.2, h⟩, fun ⟨_, h⟩ => h⟩
      rw [h1, sum_filter]
      refine sum_congr rfl fun x _ => ?_
      by_cases hR : r < rp.F.R x.1.1
      · rw [if_pos hR]
      · rw [if_neg hR, Probe3LEVELS.ind_false (fun ⟨hR', _⟩ => hR hR')]
    simp_rw [hsum_eq]
    exact h14''' V G hdeg r (le_trans hN1_r14 hr) (zN5 G d (bbList v t)) hZ1
      (Ls r) (lab r) (hLabOK r hr) (hLabMult r hr) ν hν hν1 hac Iact hIact_bd
  have hres := h15' rc.Cp (by omega) (m_lab : ℝ) C13 ((b2N13 d : ℝ) * δ) C14 c14
    (3 * (m0 : ℝ) * C5) (b5N5 d / ((M0 : ℝ) * (rc.Cm : ℝ))) δ
    (Nat.cast_nonneg _) hC13 (by positivity) hC14 le_rfl le_rfl
    V G hdeg v t hbb FJ 1 A0 (N1 - 2 * A0) r le_rfl (by omega) hFJ_OK hFJ_mult
    ν hν hν1 hac (fun i σ => ellC rp i.1 σ) Rec sel recSz U (Real.exp (-δ * r))
    hsel hsz recSz_nonneg hN13_ok (Real.exp_pos _).le le_rfl hA3pt hN14_ok
  have hlhs : ∑ σ, ν σ * ∑ i ∈ J,
        (rowA G v rc.Cm rp.F r (ellC rp) i σ ^ 2 + |rowE G v t rc.Cm rc.Cp rp.F r i σ|) =
      ∑ σ, ν σ * ∑ i : {i // i ∈ J},
        (rowA G v rc.Cm FJ r (fun i σ => ellC rp i.1 σ) i σ ^ 2 +
          |rowE G v t rc.Cm rc.Cp FJ r i σ|) := by
    refine sum_congr rfl fun σ _ => congrArg (ν σ * ·) ?_
    rw [← Finset.sum_coe_sort J]
    rfl
  rw [hlhs]
  refine hres.trans ?_
  have hZK : 0 ≤ zN5 G d (bbList v t) + SCProb.kl ν (SCCutsPre.muC G d) := by linarith
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_left ChiRaw 1) (Real.exp_pos _).le) hZK

end CritFPTAS.SCLevelsN1518.N
