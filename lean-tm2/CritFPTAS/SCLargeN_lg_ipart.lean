import CritFPTAS.SCLargeDefs
import CritFPTAS.SCTransportFinal
import CritFPTAS.SCPathCountBasic

/-!
# SC-LARGE node [IPART] (proof/large.md:187-192): PROVED from REG-NET, [L4], [L7]

Proves `lg_ipart_proof : LgIPartStmt d` from `RegNetStmt d`, `LgL4Stmt d`, `LgL7Stmt d`
by applying `RegNetStmt` to the active rows `i ∈ I_R` at scales `k ≥ k₀` (zeroed off the
active set), with `κ' = κ/4`, `c_b = 1/16`, `C_bias' = C_bias`, `m' = 3m`, `C_cnt = 3 C_{L4}`.
-/

noncomputable section

set_option linter.unusedVariables false

namespace CritFPTAS.SCLarge

open Finset Walks SCPositive

private lemma ip_fullBall_mono {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d : ℕ} {x : V} {l l' : ℕ}
    (h : SCCutsPre.FullBall G d x l) (hl : l' ≤ l) : SCCutsPre.FullBall G d x l' :=
  ⟨fun γ hγ hlen => h.1 γ hγ (hlen.trans hl), fun γ hγ γ' hγ' h1 h2 he =>
    h.2 γ hγ γ' hγ' (h1.trans (by omega)) (h2.trans (by omega)) he⟩

private lemma ip_one_le_zL {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (d : ℕ) (K : ℝ) {h : V → ℝ} (hh : ∀ x, 0 ≤ h x) (P : List V) :
    1 ≤ zL G d K h P := by
  have hθ : 0 ≤ SCTransport.thetaDy G d K (SCTransport.setA G P) :=
    tsum_nonneg fun k => by positivity
  have hV0 : 0 ≤ ∑ v ∈ SCTransport.setA G P, SCTransport.V0 G d h v := by
    refine Finset.sum_nonneg fun v _ => ?_
    unfold SCTransport.V0 SCTransport.Sop
    refine le_min zero_le_one (Finset.sum_nonneg fun l _ => mul_nonneg (by positivity)
      (Finset.sum_nonneg fun y _ => mul_nonneg (SCPos0.greenLen_nonneg G d l v y) ?_))
    have he := SCPos0.posE_nonneg G d y
    have hcard : (0 : ℝ) ≤ (Fintype.card V : ℝ)⁻¹ := inv_nonneg.2 (Nat.cast_nonneg _)
    linarith [hh y]
  have hN1 : 0 ≤ SCPathCount.pcN1a d V G P := by
    unfold SCPathCount.pcN1a
    have h0 : 0 ∈ range (Fintype.card V + 1) := mem_range.2 (Nat.succ_pos _)
    have hsup : 0 ≤ (range (Fintype.card V + 1)).sup' nonempty_range_add_one
        (fun l => SCPathCount.pairLen G d P l / ((1 : ℝ) + l) ^ 2) :=
      le_trans (div_nonneg (SCPathCount.pairLen_nonneg (G := G) (d := d) P 0) (by positivity))
        (Finset.le_sup' (fun l => SCPathCount.pairLen G d P l / ((1 : ℝ) + l) ^ 2) h0)
    linarith
  unfold zL
  linarith

private lemma ip_scale_card_le_three {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d Cs k₀ s : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    {R : LgRows ι V} {sD : ℕ → ℕ}
    (hCs : 2 * Cs ≤ 2 ^ k₀) (hGeom : LgGeom G d Cs R sD) {T : Finset ι}
    (hT : ∀ i ∈ T, k₀ ≤ R.sc i ∧ sD (R.sc i) = s ∧ 0 < R.wt i) :
    (T.image R.sc).card ≤ 3 := by
  set Ks := T.image R.sc
  have hmem : ∀ k ∈ Ks, 2 ^ k ≤ 2 * s ∧ 2 * s ≤ 7 * 2 ^ k := by
    intro k hk
    obtain ⟨i, hiT, rfl⟩ := Finset.mem_image.1 hk
    obtain ⟨hk0, hs, hwi⟩ := hT i hiT
    obtain ⟨-, -, hlo, hhi, -⟩ := hGeom i hwi
    rw [hs] at hlo hhi
    have hpow : 2 ^ k₀ ≤ 2 ^ R.sc i := Nat.pow_le_pow_right (by norm_num) hk0
    omega
  rcases Ks.eq_empty_or_nonempty with hKe | hKne
  · simp [hKe]
  · set kmin := Ks.min' hKne
    have hkmin : kmin ∈ Ks := Ks.min'_mem hKne
    have hsub : Ks ⊆ Finset.Icc kmin (kmin + 2) := by
      intro k hk
      refine Finset.mem_Icc.2 ⟨Ks.min'_le k hk, ?_⟩
      have h1 := (hmem k hk).1
      have h2 := (hmem kmin hkmin).2
      have hpos : 0 < 2 ^ kmin := Nat.pow_pos (by norm_num)
      have hlt : 2 ^ k < 2 ^ (kmin + 3) := by
        calc 2 ^ k ≤ 2 * s := h1
          _ ≤ 7 * 2 ^ kmin := h2
          _ < 8 * 2 ^ kmin := by omega
          _ = 2 ^ (kmin + 3) := by rw [pow_add]; ring
      have := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).1 hlt
      omega
    calc Ks.card ≤ (Finset.Icc kmin (kmin + 2)).card := Finset.card_le_card hsub
      _ = 3 := by rw [Nat.card_Icc]; omega

/-- **[IPART] PROVED** (proof/large.md:187-192) from REG-NET, [L4], and [L7]. -/
theorem lg_ipart_proof {d : ℕ} (hd : 2 ≤ d) (hRN : RegNetStmt d) (hL4 : LgL4Stmt d)
    (hL7 : LgL7Stmt d) : LgIPartStmt d := by
  intro lamLo κ Cbias Cs hlo hκ hCb
  obtain ⟨δ, hδ, HRN⟩ :=
    hRN lamLo (κ / 4) (1 / 16) hlo (by positivity) (by norm_num) (by norm_num)
  obtain ⟨ω4, hω4, HL4⟩ := hL4 (δ / 2) (by positivity)
  obtain ⟨ω7, hω7, HL7⟩ := hL7 lamLo κ Cbias Cs hlo hκ hCb
  refine ⟨min ω4 ω7, lt_min hω4 hω7, fun ω hωpos hωle => ?_⟩
  intro B K C₂ Ch c₀ Cov Nov m hK hC₂ hCh hc₀
  obtain ⟨k₁₄, CL4, hCL4, HL4'⟩ :=
    HL4 ω hωpos (hωle.trans (min_le_left _ _)) Cs B K C₂ Ch c₀ m hK hC₂ hCh hc₀
  obtain ⟨k₁₇, CL7, hCL7, HL7'⟩ :=
    HL7 ω hωpos (hωle.trans (min_le_right _ _)) B K C₂ Ch c₀ Cov Nov m hK hC₂ hCh hc₀
  obtain ⟨CB, hCB, HQ4B⟩ := SCTransport.q4_bounded hd B
  obtain ⟨c, C, hc, hC, HRN'⟩ := HRN Cbias (3 * CL4) CL7 (3 * m) hCb (by positivity) hCL7
  set k₁ : ℕ := max (max k₁₄ k₁₇) (max (max 2 (2 * Cs + 2)) ⌈C₂ * CB * K⌉₊)
  refine ⟨k₁, c, C, hc, hC, fun k₀ hk₀ => ?_⟩
  intro V _ _ G _ hdeg h W hh hGh hW P lam hlam ι _ _ R sD hH
  set S : Finset ι := univ.filter (fun i => i ∈ Iset G d ω R sD ∧ k₀ ≤ R.sc i)
  set Z : ℝ := zL G d K h P + ∑ x, W x
  have hWsum : 0 ≤ ∑ x, W x := Finset.sum_nonneg fun x _ => hW x
  have hzL1 : 1 ≤ zL G d K h P := ip_one_le_zL G d K (fun x => (hh x).1) P
  have hZ1 : 1 ≤ Z := by linarith
  have hzL_le_Z : zL G d K h P ≤ Z := by linarith
  -- Threshold inequalities for k₁ and k₀
  have hk₁₄ : k₁₄ ≤ k₁ := (le_max_left _ _).trans (le_max_left _ _)
  have hk₁₇ : k₁₇ ≤ k₁ := (le_max_right _ _).trans (le_max_left _ _)
  have hk2 : 2 ≤ k₁ := ((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)
  have hkCs : 2 * Cs + 2 ≤ k₁ :=
    ((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)
  have hkCeil : ⌈C₂ * CB * K⌉₊ ≤ k₁ := (le_max_right _ _).trans (le_max_right _ _)
  have hCs_pow : 2 * Cs ≤ 2 ^ k₀ := by
    have hlt : k₀ < 2 ^ k₀ := Nat.lt_two_pow_self
    omega
  -- Active REG-NET rows (zero weight outside S)
  let R' : RegRows ι V :=
    { tl := R.tl
      hd := R.hd
      dep := fun i => sD (R.sc i)
      wt := fun i => if i ∈ S then R.wt i else 0 }
  have hw' : ∀ i, 0 ≤ R'.wt i := fun i => by
    show 0 ≤ if i ∈ S then R.wt i else 0
    split_ifs
    · exact (hH.1.1 i).1
    · exact le_rfl
  have hwt_pos_iff : ∀ i, 0 < R'.wt i ↔ i ∈ S ∧ 0 < R.wt i := fun i => by
    show (0 < if i ∈ S then R.wt i else 0) ↔ i ∈ S ∧ 0 < R.wt i
    by_cases hi : i ∈ S <;> simp [hi]
  -- 1. RegLocal
  have hloc' : RegLocal G d lamLo (κ / 4) (1 / 16) Cbias lam R' := by
    intro i hwi'
    obtain ⟨hiS, hwi⟩ := (hwt_pos_iff i).1 hwi'
    have hRwt : R'.wt i = R.wt i := if_pos hiS
    have hk_ge_k₀ : k₀ ≤ R.sc i := (Finset.mem_filter.1 hiS).2.2
    obtain ⟨hadj, hs1, hlo_s, hhi_s, hball⟩ := hH.2.1 i hwi
    obtain ⟨hcrit, hbias⟩ := hH.2.2.1 i hwi
    dsimp only [R']
    set k := R.sc i
    set s := sD k
    have hk_ge_k₁ : k₁ ≤ k := hk₀.trans hk_ge_k₀
    have hk_pow_gt : k < 2 ^ k := Nat.lt_two_pow_self
    refine ⟨?_, ?_, hadj, ?_, hcrit, ?_⟩
    · -- R'.wt i ≤ 1 via LgQ4 and SCTransport.q4_bounded
      rw [if_pos hiS]
      have hsingle : R.wt i ≤
          ∑ j ∈ univ.filter (fun j => R.org j = R.org i ∧ R.sc j = k), R.wt j :=
        Finset.single_le_sum (fun j _ => (hH.1.1 j).1)
          (Finset.mem_filter.2 ⟨Finset.mem_univ i, rfl, rfl⟩)
      have hq4 := hH.1.2 k (R.org i)
      have hq4b := HQ4B V G hdeg K c₀ h W (SCTransport.setA G P) k (R.org i) hK.le
      have hC_le : C₂ * CB * K ≤ (2 : ℝ) ^ k := by
        have h1 : C₂ * CB * K ≤ (⌈C₂ * CB * K⌉₊ : ℝ) := Nat.le_ceil _
        have h2 : (⌈C₂ * CB * K⌉₊ : ℝ) ≤ (k : ℝ) := by
          exact_mod_cast hkCeil.trans hk_ge_k₁
        have h3 : (k : ℝ) ≤ (2 : ℝ) ^ k := by
          exact_mod_cast hk_pow_gt.le
        linarith
      calc R.wt i
          ≤ C₂ * SCTransport.q4Maj G d c₀ B h W
              (SCTransport.retSet G d K c₀ h W (SCTransport.setA G P) k) k (R.org i) :=
            hsingle.trans hq4
        _ ≤ C₂ * (CB * K * (1 / 2 : ℝ) ^ k) := mul_le_mul_of_nonneg_left hq4b hC₂
        _ = (C₂ * CB * K) * (1 / 2 : ℝ) ^ k := by ring
        _ ≤ (2 : ℝ) ^ k * (1 / 2 : ℝ) ^ k :=
            mul_le_mul_of_nonneg_right hC_le (by positivity)
        _ = (2 * (1 / 2 : ℝ)) ^ k := (mul_pow 2 (1 / 2) k).symm
        _ = 1 := by norm_num
    · -- 2 ≤ s
      omega
    · -- FullBall of radius 2 * s
      exact ip_fullBall_mono G hball (by omega)
    · -- BiasOK at ⌊(1/16) * s⌋₊ with rate κ / 4
      intro j hj γ hγ
      have hs4 : s ≤ 4 * 2 ^ k := by omega
      have hdiv4 : 4 * (2 ^ k / 4) = 2 ^ k := by
        have hdvd : 4 ∣ 2 ^ k := by
          have hk_eq : k = (k - 2) + 2 := by omega
          rw [hk_eq, pow_add]
          exact dvd_mul_left 4 _
        exact Nat.mul_div_cancel' hdvd
      have hs16 : s ≤ 16 * (2 ^ k / 4) := by omega
      have hs16R : (1 / 16 : ℝ) * (s : ℝ) ≤ ((2 ^ k / 4 : ℕ) : ℝ) := by
        have : (s : ℝ) ≤ 16 * ((2 ^ k / 4 : ℕ) : ℝ) := by exact_mod_cast hs16
        linarith
      have hfl : ⌊(1 / 16 : ℝ) * (s : ℝ)⌋₊ ≤ 2 ^ k / 4 :=
        (Nat.floor_mono hs16R).trans_eq (Nat.floor_natCast _)
      have hb := hbias j (hj.trans hfl) γ hγ
      have hexp : Real.exp (-(κ * (2 : ℝ) ^ k)) ≤ Real.exp (-((κ / 4) * (s : ℝ))) := by
        apply Real.exp_le_exp.2
        have hs4R : (s : ℝ) ≤ 4 * (2 : ℝ) ^ k := by exact_mod_cast hs4
        nlinarith
      exact hb.trans (mul_le_mul_of_nonneg_left hexp hCb)
  -- 2. RegCount
  have hcnt' : RegCount δ (3 * CL4) Z R' := by
    intro s
    set Fs := univ.filter (fun i : ι => R'.dep i = s ∧ 0 < R'.wt i)
    set Ks := Fs.image R.sc
    have hFs_prop : ∀ i ∈ Fs, k₀ ≤ R.sc i ∧ sD (R.sc i) = s ∧ 0 < R.wt i := by
      intro i hi
      obtain ⟨-, hdep, hwi'⟩ := Finset.mem_filter.1 hi
      obtain ⟨hiS, hwi⟩ := (hwt_pos_iff i).1 hwi'
      exact ⟨(Finset.mem_filter.1 hiS).2.2, hdep, hwi⟩
    have hKs_card : Ks.card ≤ 3 := ip_scale_card_le_three G hCs_pow hH.2.1 hFs_prop
    have hfib : (Fs.card : ℝ) =
        ∑ k ∈ Ks, ((Fs.filter (fun i => R.sc i = k)).card : ℝ) := by
      have hmaps : ∀ i ∈ Fs, R.sc i ∈ Ks := fun i hi => Finset.mem_image_of_mem R.sc hi
      have h1 := Finset.sum_fiberwise_of_maps_to (f := fun _ : ι => (1 : ℝ)) hmaps
      simpa using h1.symm
    rw [hfib]
    have hterm : ∀ k ∈ Ks, ((Fs.filter (fun i => R.sc i = k)).card : ℝ) ≤
        CL4 * Real.exp (δ * s) * Z := by
      intro k hk
      obtain ⟨i₀, hi₀, rfl⟩ := Finset.mem_image.1 hk
      obtain ⟨hk_ge_k₀, hs_eq, hwi₀⟩ := hFs_prop i₀ hi₀
      obtain ⟨-, -, hlo_s, -, -⟩ := hH.2.1 i₀ hwi₀
      rw [hs_eq] at hlo_s
      have hsub : Fs.filter (fun i => R.sc i = R.sc i₀) ⊆
          univ.filter (fun i => i ∈ Iset G d ω R sD ∧ R.sc i = R.sc i₀ ∧ 0 < R.wt i) := by
        intro i hi
        obtain ⟨hiF, hsc⟩ := Finset.mem_filter.1 hi
        obtain ⟨-, -, hwi'⟩ := Finset.mem_filter.1 hiF
        obtain ⟨hiS, hwi⟩ := (hwt_pos_iff i).1 hwi'
        exact Finset.mem_filter.2 ⟨Finset.mem_univ i, (Finset.mem_filter.1 hiS).2.1, hsc, hwi⟩
      have hcard_le : ((Fs.filter (fun i => R.sc i = R.sc i₀)).card : ℝ) ≤
          ((univ.filter (fun i => i ∈ Iset G d ω R sD ∧ R.sc i = R.sc i₀ ∧ 0 < R.wt i)).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
      have hL4_k := HL4' V G hdeg h W hh hGh hW P ι R sD hH.1 hH.2.1 hH.2.2.2.2 (R.sc i₀)
        (hk₁₄.trans (hk₀.trans hk_ge_k₀))
      have hpow_le : 2 ^ R.sc i₀ ≤ 2 * s := by
        have hpow : 2 ^ k₀ ≤ 2 ^ R.sc i₀ := Nat.pow_le_pow_right (by norm_num) hk_ge_k₀
        omega
      have hexp : Real.exp ((δ / 2) * (2 : ℝ) ^ R.sc i₀) ≤ Real.exp (δ * (s : ℝ)) := by
        apply Real.exp_le_exp.2
        have hpowR : (2 : ℝ) ^ R.sc i₀ ≤ 2 * (s : ℝ) := by exact_mod_cast hpow_le
        nlinarith
      have hmul1 : CL4 * Real.exp ((δ / 2) * (2 : ℝ) ^ R.sc i₀) ≤ CL4 * Real.exp (δ * (s : ℝ)) :=
        mul_le_mul_of_nonneg_left hexp hCL4
      have hmul2 : CL4 * Real.exp ((δ / 2) * (2 : ℝ) ^ R.sc i₀) * zL G d K h P ≤
          CL4 * Real.exp (δ * (s : ℝ)) * Z :=
        mul_le_mul hmul1 hzL_le_Z (by linarith) (by positivity)
      exact (hcard_le.trans hL4_k).trans hmul2
    calc ∑ k ∈ Ks, ((Fs.filter (fun i => R.sc i = k)).card : ℝ)
        ≤ ∑ _k ∈ Ks, (CL4 * Real.exp (δ * s) * Z) := Finset.sum_le_sum hterm
      _ = (Ks.card : ℝ) * (CL4 * Real.exp (δ * s) * Z) := by simp
      _ ≤ (3 : ℝ) * (CL4 * Real.exp (δ * s) * Z) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hKs_card) (by positivity)
      _ = 3 * CL4 * Real.exp (δ * s) * Z := by ring
  -- 3. RegMult
  have hmult' : RegMult (3 * m) R' := by
    intro s a z
    set Gs := univ.filter (fun i : ι => R'.dep i = s ∧ R'.tl i = a ∧ R'.hd i = z ∧ 0 < R'.wt i)
    set Ks := Gs.image R.sc
    have hGs_prop : ∀ i ∈ Gs, k₀ ≤ R.sc i ∧ sD (R.sc i) = s ∧ 0 < R.wt i := by
      intro i hi
      obtain ⟨-, hdep, -, -, hwi'⟩ := Finset.mem_filter.1 hi
      obtain ⟨hiS, hwi⟩ := (hwt_pos_iff i).1 hwi'
      exact ⟨(Finset.mem_filter.1 hiS).2.2, hdep, hwi⟩
    have hKs_card : Ks.card ≤ 3 := ip_scale_card_le_three G hCs_pow hH.2.1 hGs_prop
    have hfib : Gs.card = ∑ k ∈ Ks, (Gs.filter (fun i => R.sc i = k)).card := by
      have hmaps : ∀ i ∈ Gs, R.sc i ∈ Ks := fun i hi => Finset.mem_image_of_mem R.sc hi
      have h1 := Finset.sum_fiberwise_of_maps_to (f := fun _ : ι => (1 : ℕ)) hmaps
      simpa using h1.symm
    rw [hfib]
    have hterm : ∀ k ∈ Ks, (Gs.filter (fun i => R.sc i = k)).card ≤ m := by
      intro k _
      have hsub : Gs.filter (fun i => R.sc i = k) ⊆
          univ.filter (fun i => R.sc i = k ∧ R.tl i = a ∧ R.hd i = z ∧ 0 < R.wt i) := by
        intro i hi
        obtain ⟨hiG, hsc⟩ := Finset.mem_filter.1 hi
        obtain ⟨-, -, htl, hhd, hwi'⟩ := Finset.mem_filter.1 hiG
        exact Finset.mem_filter.2 ⟨Finset.mem_univ i, hsc, htl, hhd, (hwt_pos_iff i).1 hwi' |>.2⟩
      exact (Finset.card_le_card hsub).trans (hH.2.2.2.2 k a z)
    calc ∑ k ∈ Ks, (Gs.filter (fun i => R.sc i = k)).card
        ≤ ∑ _k ∈ Ks, m := Finset.sum_le_sum hterm
      _ = Ks.card * m := by simp
      _ ≤ 3 * m := Nat.mul_le_mul_right m hKs_card
  -- 4. RegScalar from [L7]
  have hsc' : RegScalar G d lam CL7 Z R' := by
    intro v
    have hL7_v := HL7' k₀ (hk₁₇.trans hk₀) V G hdeg h W hh hGh hW P lam hlam ι R sD hH v
    have hfun : (fun σ => ∑ i, v i * Real.sqrt (R'.wt i) * R'.M G d lam σ i) =
        (fun σ => ∑ i ∈ S, v i * Real.sqrt (R.wt i) *
          Mproj G d lam (R.tl i) (R.hd i) (sD (R.sc i)) σ) := by
      funext σ
      refine (Finset.sum_subset (Finset.subset_univ S) fun i _ hi => ?_).symm.trans ?_
      · show v i * Real.sqrt (if i ∈ S then R.wt i else 0) *
            Mproj G d lam (R.tl i) (R.hd i) (sD (R.sc i)) σ = 0
        simp [hi]
      · refine Finset.sum_congr rfl fun i hi => ?_
        show v i * Real.sqrt (if i ∈ S then R.wt i else 0) *
            Mproj G d lam (R.tl i) (R.hd i) (sD (R.sc i)) σ = _
        simp [hi]
    rw [hfun]
    exact hL7_v
  -- 5. Apply REG-NET and identify the exponent sum
  have hres := HRN' V G hdeg lam hlam Z hZ1 ι R' hw' hloc' hcnt' hmult' hsc'
  have hgoal_fun : (fun σ => c * ∑ i, R'.wt i * R'.F G d σ i ^ 2) =
      (fun σ => c * ∑ i ∈ S, R.wt i * R.F G d sD σ i ^ 2) := by
    funext σ
    congr 1
    refine (Finset.sum_subset (Finset.subset_univ S) fun i _ hi => ?_).symm.trans ?_
    · show (if i ∈ S then R.wt i else 0) * R.F G d sD σ i ^ 2 = 0
      simp [hi]
    · refine Finset.sum_congr rfl fun i hi => ?_
      show (if i ∈ S then R.wt i else 0) * R.F G d sD σ i ^ 2 = _
      simp [hi]
  rw [hgoal_fun] at hres
  exact hres

end CritFPTAS.SCLarge
