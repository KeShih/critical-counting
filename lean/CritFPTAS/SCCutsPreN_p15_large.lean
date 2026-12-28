import CritFPTAS.SCCutsPreStmts
import CritFPTAS.SCTransportFinal

/-!
# CUTS-PRE node [P15-LARGE] `p15_large`: proof (cuts.md:146–148)
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset

namespace CritFPTAS.SCCutsPre.N

open CritFPTAS.SCCutsPre

namespace p15_large_aux

lemma dyScale_pos (n : ℕ) : 1 ≤ dyScale n := Nat.one_le_two_pow

lemma lt_two_mul_dyScale (n : ℕ) : n < 2 * dyScale n := by
  unfold dyScale
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · norm_num
  · have h := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) n
    rw [pow_succ'] at h
    exact h

lemma dyScale_le_self {n : ℕ} (hn : 1 ≤ n) : dyScale n ≤ n := by
  unfold dyScale
  exact Nat.pow_log_le_self 2 (by omega)

lemma sq_le_one_add_rpow {u b : ℝ} (hu : 0 ≤ u) (hb : 2 ≤ b) : u ^ 2 ≤ 1 + u ^ b := by
  by_cases h1 : u ≤ 1
  · have hsq : u ^ 2 ≤ 1 := by nlinarith
    linarith [Real.rpow_nonneg hu b]
  · have h1' : 1 ≤ u := by linarith
    have hr : u ^ (2 : ℝ) ≤ u ^ b := Real.rpow_le_rpow_of_exponent_le h1' hb
    rw [Real.rpow_two] at hr
    linarith

lemma greenLen_eq_sum_pl {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (d k : ℕ) (x y : V) :
    Walks.greenLen G d k x y =
      ∑ _γ ∈ (Walks.pl G x y).filter (fun γ => γ.length = k + 1), ((d : ℝ)⁻¹) ^ k := by
  unfold Walks.greenLen
  rw [Finset.sum_filter,
    Walks.sum_path_eq_sum_live G (fun n => if n = k then ((d : ℝ)⁻¹) ^ n else 0) x y]
  change ∑ γ ∈ Walks.pl G x y, (if γ.length - 1 = k then ((d : ℝ)⁻¹) ^ (γ.length - 1) else 0) = _
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun γ hγ => ?_
  have hne : γ ≠ [] := Walks.ne_nil_of_head (Walks.mem_pl.1 hγ).1
  have hpos : 1 ≤ γ.length := List.length_pos_iff.2 hne
  by_cases hk : γ.length = k + 1
  · rw [if_pos (by omega), if_pos hk, show γ.length - 1 = k by omega]
  · rw [if_neg (by omega), if_neg hk]

lemma sum_pfrom_len_eq_greenLen {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (d k : ℕ) (x : V) (h : V → ℝ) :
    ∑ γ ∈ (Walks.pfrom G x).filter (fun γ => γ.length = k + 1),
        ((d : ℝ)⁻¹) ^ k * h (γ.getLastD x) =
      ∑ z, Walks.greenLen G d k x z * h z := by
  rw [Finset.sum_filter, Walks.sum_pfrom (G := G) x]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [greenLen_eq_sum_pl G d k x z, Finset.sum_mul, Finset.sum_filter]
  refine Finset.sum_congr rfl fun γ hγ => ?_
  have hlast : γ.getLastD x = z := by
    rw [Walks.pl_eq_filter] at hγ
    exact (Finset.mem_filter.1 hγ).2
  rw [hlast]

lemma sum_pfrom_len_sq_le {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d : ℕ} (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1)
    {b Cc : ℝ} (hb : 2 ≤ b) (x : V) (c : List V → ℝ) (k : ℕ)
    (hc : ∑ γ ∈ (Walks.pfrom G x).filter (fun γ => γ.length = k + 1),
        ((d : ℝ)⁻¹) ^ k * |(d : ℝ) ^ k * c γ| ^ b ≤ Cc) :
    ∑ γ ∈ (Walks.pfrom G x).filter (fun γ => γ.length = k + 1),
        ((d : ℝ)⁻¹) ^ k * |(d : ℝ) ^ k * c γ| ^ 2 ≤ ((d : ℝ) + 1) / d + Cc := by
  have hd0 : (0 : ℝ) ≤ (d : ℝ)⁻¹ := inv_nonneg.2 (Nat.cast_nonneg d)
  have h1 : ∑ γ ∈ (Walks.pfrom G x).filter (fun γ => γ.length = k + 1),
        ((d : ℝ)⁻¹) ^ k * |(d : ℝ) ^ k * c γ| ^ 2 ≤
      ∑ γ ∈ (Walks.pfrom G x).filter (fun γ => γ.length = k + 1),
        (((d : ℝ)⁻¹) ^ k * 1 + ((d : ℝ)⁻¹) ^ k * |(d : ℝ) ^ k * c γ| ^ b) := by
    refine Finset.sum_le_sum fun γ _ => ?_
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (sq_le_one_add_rpow (abs_nonneg _) hb) (pow_nonneg hd0 k)
  rw [Finset.sum_add_distrib] at h1
  have hmass : ∑ γ ∈ (Walks.pfrom G x).filter (fun γ => γ.length = k + 1),
        ((d : ℝ)⁻¹) ^ k * (1 : ℝ) ≤ ((d : ℝ) + 1) / d := by
    rw [sum_pfrom_len_eq_greenLen G d k x (fun _ => (1 : ℝ))]
    simpa only [mul_one] using SCTransport.v0b_rowSum G (by omega) hdeg k x
  linarith

lemma le_pow_of_isChain {V : Type*} {G : SimpleGraph V} {g : V → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hadj : ∀ u v, G.Adj u v → g u ≤ C * g v) :
    ∀ (l : List V) (x : V), l.head? = some x → l.IsChain G.Adj →
      g x ≤ C ^ (l.length - 1) * g (l.getLastD x)
  | [], x, hhead, _ => by simp at hhead
  | [a], x, hhead, _ => by
      simp only [List.head?_cons, Option.some.injEq] at hhead
      subst hhead
      simp
  | a :: b :: t, x, hhead, hch => by
      simp only [List.head?_cons, Option.some.injEq] at hhead
      subst hhead
      rw [List.isChain_cons_cons] at hch
      have ih := le_pow_of_isChain hC hadj (b :: t) b rfl hch.2
      have hlast : (a :: b :: t).getLastD a = (b :: t).getLastD b := by simp [List.getLastD]
      rw [hlast]
      have hlen : (a :: b :: t).length - 1 = ((b :: t).length - 1) + 1 := by simp
      rw [hlen, pow_succ']
      calc g a ≤ C * g b := hadj a b hch.1
        _ ≤ C * (C ^ ((b :: t).length - 1) * g ((b :: t).getLastD b)) :=
            mul_le_mul_of_nonneg_left ih hC
        _ = C * C ^ ((b :: t).length - 1) * g ((b :: t).getLastD b) := by ring

lemma rIdx_le_of_mul_le {d : ℕ} (hd : 2 ≤ d) {CV Vx Vz : ℝ} (hCV : 1 ≤ CV)
    (hx : 0 < Vx) (hz : 0 < Vz) (hz1 : Vz ≤ 1) {k : ℕ} (hcomp : Vx ≤ CV ^ k * Vz) :
    (SCTransport.rIdx d Vz : ℝ) ≤ (k : ℝ) * Real.logb d CV + (SCTransport.rIdx d Vx : ℝ) + 1 := by
  have hd1 : (1 : ℝ) < d := by exact_mod_cast (by omega : 1 < d)
  have hd0 : (0 : ℝ) < d := by linarith
  have hCV0 : (0 : ℝ) < CV := by linarith
  have hlogd : 0 < Real.log d := Real.log_pos hd1
  have hVx_le : 1 / Vx ≤ (d : ℝ) ^ SCTransport.rIdx d Vx := by
    have htx : Real.logb d (1 / Vx) ≤ (SCTransport.rIdx d Vx : ℝ) := Nat.le_ceil _
    have h1 : (d : ℝ) ^ Real.logb d (1 / Vx) = 1 / Vx :=
      Real.rpow_logb hd0 hd1.ne' (by positivity)
    have h2 := Real.rpow_le_rpow_of_exponent_le hd1.le htx
    rw [h1, Real.rpow_natCast] at h2
    exact h2
  have hVz_le : 1 / Vz ≤ CV ^ k * (d : ℝ) ^ SCTransport.rIdx d Vx := by
    have hstep : 1 / Vz ≤ CV ^ k * (1 / Vx) := by
      rw [one_div, mul_one_div, le_div_iff₀ hx, inv_mul_le_iff₀ hz]
      linarith
    exact hstep.trans (mul_le_mul_of_nonneg_left hVx_le (pow_nonneg hCV0.le k))
  have hlog1 : Real.logb d (1 / Vz) ≤ Real.logb d (CV ^ k * (d : ℝ) ^ SCTransport.rIdx d Vx) :=
    Real.logb_le_logb_of_le hd1 (by positivity) hVz_le
  have hrhs : Real.logb d (CV ^ k * (d : ℝ) ^ SCTransport.rIdx d Vx) =
      (k : ℝ) * Real.logb d CV + (SCTransport.rIdx d Vx : ℝ) := by
    rw [Real.logb, Real.log_mul (pow_pos hCV0 k).ne' (pow_pos hd0 _).ne',
      Real.log_pow, Real.log_pow, add_div, mul_div_assoc, mul_div_cancel_right₀ _ hlogd.ne']
    rfl
  have hlog0 : 0 ≤ Real.logb d (1 / Vz) := Real.logb_nonneg hd1 (one_le_one_div hz hz1)
  have hceil : (SCTransport.rIdx d Vz : ℝ) < Real.logb d (1 / Vz) + 1 :=
    Nat.ceil_lt_add_one hlog0
  linarith

lemma scale_overlap_card {cLo cHi rbar : ℝ} (hlo : 0 < cLo) (T : Finset ℕ)
    (hT : ∀ m ∈ T, cLo * (2 : ℝ) ^ m ≤ rbar ∧ rbar ≤ cHi * (2 : ℝ) ^ m) :
    T.card ≤ ⌈cHi / cLo⌉₊ + 1 := by
  set K := ⌈cHi / cLo⌉₊
  rcases T.eq_empty_or_nonempty with rfl | hne
  · simp
  · set m₀ := T.min' hne
    have hm₀ : m₀ ∈ T := T.min'_mem hne
    have hsub : T ⊆ Finset.Icc m₀ (m₀ + K) := by
      intro m hm
      rw [Finset.mem_Icc]
      refine ⟨T.min'_le m hm, ?_⟩
      have h1 : cLo * (2 : ℝ) ^ m ≤ cHi * (2 : ℝ) ^ m₀ := (hT m hm).1.trans (hT m₀ hm₀).2
      have h2 : (2 : ℝ) ^ m ≤ (cHi / cLo) * (2 : ℝ) ^ m₀ := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hlo]
        linarith
      have hK : cHi / cLo < (2 : ℝ) ^ K := by
        calc cHi / cLo ≤ (K : ℝ) := Nat.le_ceil _
          _ < ((2 ^ K : ℕ) : ℝ) := by exact_mod_cast (Nat.lt_two_pow_self : K < 2 ^ K)
          _ = (2 : ℝ) ^ K := by push_cast; rfl
      have hlt : (2 : ℝ) ^ m < (2 : ℝ) ^ (m₀ + K) := by
        calc (2 : ℝ) ^ m ≤ (cHi / cLo) * (2 : ℝ) ^ m₀ := h2
          _ < (2 : ℝ) ^ K * (2 : ℝ) ^ m₀ := mul_lt_mul_of_pos_right hK (by positivity)
          _ = (2 : ℝ) ^ (m₀ + K) := by rw [pow_add, mul_comm]
      have hm_lt : m < m₀ + K := (pow_lt_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 hlt
      omega
    calc T.card ≤ (Finset.Icc m₀ (m₀ + K)).card := Finset.card_le_card hsub
      _ = K + 1 := by rw [Nat.card_Icc]; omega

end p15_large_aux

/-- **[P15-LARGE]** (cuts.md:146–148). -/
theorem p15_large_proof {d : ℕ} (hd : 2 ≤ d) (hc : P9ColStmt d) (h4c : P4ChargeStmt d) :
    P15LargeStmt d := by
  intro b Cc δ K ε Cl mult hb hCc hδ hK hε
  obtain ⟨Ch, _, H4c⟩ := h4c
  obtain ⟨CV, hCV, HV⟩ := SCTransport.v_bundle hd Ch
  obtain ⟨Ccol, hCcol, Hcol⟩ := hc K hK (2 * Cl) mult
  have hd1 : (1 : ℝ) < d := by exact_mod_cast (by omega : 1 < d)
  have hd0 : (0 : ℝ) < d := by linarith
  have hlogCV : 0 ≤ Real.logb d CV := Real.logb_nonneg hd1 hCV
  set M2 : ℝ := ((d : ℝ) + 1) / d + Cc with hM2_def
  have hM2 : 0 ≤ M2 := by positivity
  set cLo : ℝ := min 1 (ε * δ) with hcLo_def
  have hcLo : 0 < cLo := lt_min zero_lt_one (mul_pos hε hδ)
  set cHi : ℝ := 2 * (Cl : ℝ) * Real.logb d CV + 4 with hcHi_def
  have hcHi : 0 < cHi := by positivity
  set Nov : ℕ := ⌈cHi / cLo⌉₊ + 1 with hNov_def
  set C : ℝ := ((2 * Cl + 1 : ℕ) : ℝ) * M2 * Ccol * cLo⁻¹ * (Nov : ℝ) with hC_def
  refine ⟨C, by positivity, ?_⟩
  intro V _ _ G _ hdeg P W hW ι _ _ x n c hA hmult hP12 hcomp hrn hret f hf
  obtain ⟨hh, hG, -⟩ := H4c V G hdeg
  obtain ⟨hVbd, -, hadj, -⟩ := HV V G hdeg (cutCharge G d) hh hG W hW
  have hVpos : ∀ z, 0 < Vc G d W z := fun z => (hVbd z).1
  have hVle1 : ∀ z, Vc G d W z ≤ 1 := fun z => (hVbd z).2.1
  have hVadj : ∀ u v, G.Adj u v → Vc G d W u ≤ CV * Vc G d W v := hadj
  -- Active vertex set at dyadic scale `R`
  let E : ℕ → Finset V := fun R =>
    univ.filter (fun z => cLo * (R : ℝ) ≤ 1 + (rx G d W z : ℝ) ∧
      1 + (rx G d W z : ℝ) ≤ cHi * (R : ℝ))
  -- Row sum
  let rowSum : ι → ℝ := fun i =>
    ∑ γ ∈ (Walks.pfrom G (x i)).filter
      (fun γ => ε * (rx G d W (x i) : ℝ) ≤ (rx G d W (γ.getLastD (x i)) : ℝ)),
      |c i γ| * f (γ.getLastD (x i))
  -- Step 1: endpoint scale membership for every path of length `k ≤ 2 * Cl * R` passing the filter
  have hmemE : ∀ (i : ι) (k : ℕ) (γ : List V),
      k ≤ 2 * Cl * dyScale (n i) → γ ∈ Walks.pfrom G (x i) → γ.length = k + 1 →
      ε * (rx G d W (x i) : ℝ) ≤ (rx G d W (γ.getLastD (x i)) : ℝ) →
      γ.getLastD (x i) ∈ E (dyScale (n i)) := by
    intro i k γ hk hγ hlen hfilt
    set R := dyScale (n i) with hR_def
    have hR1 : 1 ≤ R := p15_large_aux.dyScale_pos (n i)
    have hnlt : n i < 2 * R := p15_large_aux.lt_two_mul_dyScale (n i)
    have hrle : rx G d W (x i) ≤ 2 * R := (hrn i).trans (le_of_lt hnlt)
    rw [Finset.mem_filter]
    refine ⟨mem_univ _, ?_, ?_⟩
    · -- Lower bound: `cLo * R ≤ 1 + rx z`
      rcases Nat.eq_zero_or_pos (n i) with hn0 | hn1
      · have hR_eq : R = 1 := by simp [hR_def, dyScale, hn0]
        rw [hR_eq, Nat.cast_one, mul_one]
        have h1 : cLo ≤ 1 := min_le_left _ _
        have hrz : (0 : ℝ) ≤ (rx G d W (γ.getLastD (x i)) : ℝ) := Nat.cast_nonneg _
        linarith
      · have hRle : R ≤ n i := p15_large_aux.dyScale_le_self hn1
        have hcomp_i : δ * (n i : ℝ) ≤ (rx G d W (x i) : ℝ) := hcomp i
        have hRleR : (R : ℝ) ≤ (n i : ℝ) := by exact_mod_cast hRle
        have hcLo_ed : cLo ≤ ε * δ := min_le_right _ _
        have h1 : cLo * (R : ℝ) ≤ (ε * δ) * (R : ℝ) :=
          mul_le_mul_of_nonneg_right hcLo_ed (Nat.cast_nonneg R)
        have h2 : (ε * δ) * (R : ℝ) ≤ ε * (δ * (n i : ℝ)) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hRleR hδ.le) hε.le
        have h3 : ε * (δ * (n i : ℝ)) ≤ ε * (rx G d W (x i) : ℝ) :=
          mul_le_mul_of_nonneg_left hcomp_i hε.le
        linarith
    · -- Upper bound: `1 + rx z ≤ cHi * R`
      obtain ⟨hhead, -, hch⟩ := Walks.mem_pfrom.1 hγ
      have hchain := p15_large_aux.le_pow_of_isChain (by linarith : 0 ≤ CV) hVadj γ (x i) hhead hch
      rw [show γ.length - 1 = k by omega] at hchain
      have hr_le := p15_large_aux.rIdx_le_of_mul_le hd hCV (hVpos (x i))
        (hVpos (γ.getLastD (x i))) (hVle1 (γ.getLastD (x i))) hchain
      have hkr : (k : ℝ) ≤ 2 * (Cl : ℝ) * (R : ℝ) := by exact_mod_cast hk
      have hrr : (SCTransport.rIdx d (Vc G d W (x i)) : ℝ) ≤ 2 * (R : ℝ) := by exact_mod_cast hrle
      have hR1r : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR1
      have hmul : (k : ℝ) * Real.logb d CV ≤ (2 * (Cl : ℝ) * (R : ℝ)) * Real.logb d CV :=
        mul_le_mul_of_nonneg_right hkr hlogCV
      change 1 + (SCTransport.rIdx d (Vc G d W (γ.getLastD (x i))) : ℝ) ≤ cHi * (R : ℝ)
      rw [hcHi_def]
      nlinarith
  -- Step 2: per-row bound via Cauchy-Schwarz per length and across lengths
  have hrow_sq : ∀ i : ι,
      rowSum i ^ 2 ≤ ((2 * Cl + 1 : ℕ) : ℝ) * M2 * (dyScale (n i) : ℝ) *
        ∑ z, (∑ k ∈ range (2 * Cl * dyScale (n i) + 1), Walks.greenLen G d k (x i) z) *
          (if z ∈ E (dyScale (n i)) then f z ^ 2 else 0) := by
    intro i
    set R := dyScale (n i) with hR_def
    have hR1 : 1 ≤ R := p15_large_aux.dyScale_pos (n i)
    have hnlt : n i < 2 * R := p15_large_aux.lt_two_mul_dyScale (n i)
    have hrle : rx G d W (x i) ≤ 2 * R := (hrn i).trans (le_of_lt hnlt)
    set L := 2 * Cl * R + 1 with hL_def
    let Fi := (Walks.pfrom G (x i)).filter
      (fun γ => ε * (rx G d W (x i) : ℝ) ≤ (rx G d W (γ.getLastD (x i)) : ℝ))
    let Tik : ℕ → Finset (List V) := fun k =>
      (Walks.pfrom G (x i)).filter
        (fun γ => γ.length = k + 1 ∧ ε * (rx G d W (x i) : ℝ) ≤ (rx G d W (γ.getLastD (x i)) : ℝ))
    let Aik : ℕ → ℝ := fun k => ∑ γ ∈ Tik k, |c i γ| * f (γ.getLastD (x i))
    -- Rewrite `rowSum i` as `∑ k ∈ range L, Aik k`
    have hsplit_row : rowSum i = ∑ k ∈ range L, Aik k := by
      have htrim : rowSum i =
          ∑ γ ∈ Fi.filter (fun γ => γ.length ≤ L), |c i γ| * f (γ.getLastD (x i)) := by
        symm
        refine Finset.sum_subset (filter_subset _ _) fun γ hγ hnot => ?_
        rw [Finset.mem_filter] at hnot
        have hgt : L < γ.length := by
          have : ¬ γ.length ≤ L := fun hle => hnot ⟨hγ, hle⟩
          omega
        have hc0 : c i γ = 0 := by
          by_contra hne
          have hlen_le : γ.length ≤ Cl * rx G d W (x i) + 1 := ((hP12 i).1 γ hne).2
          have hCl_le : Cl * rx G d W (x i) ≤ 2 * Cl * R := by
            calc Cl * rx G d W (x i) ≤ Cl * (2 * R) := Nat.mul_le_mul_left Cl hrle
              _ = 2 * Cl * R := by ring
          omega
        simp [hc0]
      rw [htrim]
      rw [← Finset.sum_fiberwise_of_maps_to (s := Fi.filter (fun γ => γ.length ≤ L))
        (t := range L) (g := fun γ => γ.length - 1)]
      · refine Finset.sum_congr rfl fun k hk => ?_
        have hkL : k < L := Finset.mem_range.1 hk
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext γ
        simp only [Finset.mem_filter, Fi, Tik]
        constructor
        · rintro ⟨⟨⟨hp, hfilt⟩, _⟩, hlen⟩
          have hne : γ ≠ [] := Walks.ne_nil_of_head (Walks.mem_pfrom.1 hp).1
          have hpos : 1 ≤ γ.length := List.length_pos_iff.2 hne
          exact ⟨hp, by omega, hfilt⟩
        · rintro ⟨hp, hlen, hfilt⟩
          exact ⟨⟨⟨hp, hfilt⟩, by omega⟩, by omega⟩
      · intro γ hγ
        rw [Finset.mem_filter] at hγ
        have hp : γ ∈ Walks.pfrom G (x i) := (Finset.mem_filter.1 hγ.1).1
        have hne : γ ≠ [] := Walks.ne_nil_of_head (Walks.mem_pfrom.1 hp).1
        have hpos : 1 ≤ γ.length := List.length_pos_iff.2 hne
        exact Finset.mem_range.2 (by omega)
    -- Per-length Cauchy-Schwarz bound
    have hAik_sq : ∀ k ∈ range L, Aik k ^ 2 ≤
        M2 * ∑ z, Walks.greenLen G d k (x i) z * (if z ∈ E R then f z ^ 2 else 0) := by
      intro k hk
      have hk_le : k ≤ 2 * Cl * R := by
        have := Finset.mem_range.1 hk
        omega
      have hdk_cancel : ((d : ℝ)⁻¹) ^ k * (d : ℝ) ^ k = 1 := by
        rw [← mul_pow, inv_mul_cancel₀ hd0.ne', one_pow]
      have hAik_eq : Aik k =
          ((d : ℝ)⁻¹) ^ k * ∑ γ ∈ Tik k, |(d : ℝ) ^ k * c i γ| * f (γ.getLastD (x i)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun γ _ => ?_
        rw [abs_mul, abs_of_nonneg (pow_nonneg hd0.le k)]
        calc |c i γ| * f (γ.getLastD (x i))
            = (((d : ℝ)⁻¹) ^ k * (d : ℝ) ^ k) * (|c i γ| * f (γ.getLastD (x i))) := by
                rw [hdk_cancel, one_mul]
          _ = ((d : ℝ)⁻¹) ^ k * ((d : ℝ) ^ k * |c i γ| * f (γ.getLastD (x i))) := by ring
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Tik k)
        (fun γ => |(d : ℝ) ^ k * c i γ|) (fun γ => f (γ.getLastD (x i)))
      have hAik_cs : Aik k ^ 2 ≤
          (∑ γ ∈ Tik k, ((d : ℝ)⁻¹) ^ k * |(d : ℝ) ^ k * c i γ| ^ 2) *
          (∑ γ ∈ Tik k, ((d : ℝ)⁻¹) ^ k * f (γ.getLastD (x i)) ^ 2) := by
        rw [hAik_eq, mul_pow]
        calc (((d : ℝ)⁻¹) ^ k) ^ 2 *
              (∑ γ ∈ Tik k, |(d : ℝ) ^ k * c i γ| * f (γ.getLastD (x i))) ^ 2
            ≤ (((d : ℝ)⁻¹) ^ k) ^ 2 *
              ((∑ γ ∈ Tik k, |(d : ℝ) ^ k * c i γ| ^ 2) *
                (∑ γ ∈ Tik k, f (γ.getLastD (x i)) ^ 2)) :=
              mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
          _ = (((d : ℝ)⁻¹) ^ k * ∑ γ ∈ Tik k, |(d : ℝ) ^ k * c i γ| ^ 2) *
              (((d : ℝ)⁻¹) ^ k * ∑ γ ∈ Tik k, f (γ.getLastD (x i)) ^ 2) := by ring
          _ = (∑ γ ∈ Tik k, ((d : ℝ)⁻¹) ^ k * |(d : ℝ) ^ k * c i γ| ^ 2) *
              (∑ γ ∈ Tik k, ((d : ℝ)⁻¹) ^ k * f (γ.getLastD (x i)) ^ 2) := by
              rw [Finset.mul_sum, Finset.mul_sum]
      set Pik := (Walks.pfrom G (x i)).filter (fun γ => γ.length = k + 1)
      have hsub_TP : Tik k ⊆ Pik := by
        intro γ hγ
        simp only [Tik, Pik, Finset.mem_filter] at hγ ⊢
        exact ⟨hγ.1, hγ.2.1⟩
      -- Bound first factor by `M2`
      have hfac1 : ∑ γ ∈ Tik k, ((d : ℝ)⁻¹) ^ k * |(d : ℝ) ^ k * c i γ| ^ 2 ≤ M2 := by
        calc ∑ γ ∈ Tik k, ((d : ℝ)⁻¹) ^ k * |(d : ℝ) ^ k * c i γ| ^ 2
            ≤ ∑ γ ∈ Pik, ((d : ℝ)⁻¹) ^ k * |(d : ℝ) ^ k * c i γ| ^ 2 :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub_TP
                (fun _ _ _ => mul_nonneg (by positivity) (sq_nonneg _))
          _ ≤ M2 := p15_large_aux.sum_pfrom_len_sq_le G hd hdeg hb (x i) (c i) k ((hP12 i).2 k)
      -- Bound second factor by `∑ z, G_k(x i, z) * 1_{E R}(z) * f z ^ 2`
      have hfac2 : ∑ γ ∈ Tik k, ((d : ℝ)⁻¹) ^ k * f (γ.getLastD (x i)) ^ 2 ≤
          ∑ z, Walks.greenLen G d k (x i) z * (if z ∈ E R then f z ^ 2 else 0) := by
        rw [← p15_large_aux.sum_pfrom_len_eq_greenLen G d k (x i)
          (fun z => if z ∈ E R then f z ^ 2 else 0)]
        calc ∑ γ ∈ Tik k, ((d : ℝ)⁻¹) ^ k * f (γ.getLastD (x i)) ^ 2
            = ∑ γ ∈ Tik k, ((d : ℝ)⁻¹) ^ k *
                (if γ.getLastD (x i) ∈ E R then f (γ.getLastD (x i)) ^ 2 else 0) := by
              refine Finset.sum_congr rfl fun γ hγ => ?_
              simp only [Tik, Finset.mem_filter] at hγ
              rw [if_pos (hmemE i k γ hk_le hγ.1 hγ.2.1 hγ.2.2)]
          _ ≤ ∑ γ ∈ Pik, ((d : ℝ)⁻¹) ^ k *
                (if γ.getLastD (x i) ∈ E R then f (γ.getLastD (x i)) ^ 2 else 0) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub_TP (fun _ _ _ => by
                split_ifs
                · exact mul_nonneg (by positivity) (sq_nonneg _)
                · simp)
      have hfac2_nn : 0 ≤ ∑ γ ∈ Tik k, ((d : ℝ)⁻¹) ^ k * f (γ.getLastD (x i)) ^ 2 :=
        Finset.sum_nonneg fun _ _ => mul_nonneg (by positivity) (sq_nonneg _)
      exact hAik_cs.trans (mul_le_mul hfac1 hfac2 hfac2_nn hM2)
    -- Cauchy-Schwarz across lengths `k ∈ range L`
    have hL_le : (L : ℝ) ≤ ((2 * Cl + 1 : ℕ) : ℝ) * (R : ℝ) := by
      have : L ≤ (2 * Cl + 1) * R := by
        rw [hL_def, add_mul, one_mul]
        omega
      exact_mod_cast this
    have hsum_nn : 0 ≤ ∑ k ∈ range L,
        ∑ z, Walks.greenLen G d k (x i) z * (if z ∈ E R then f z ^ 2 else 0) :=
      Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun z _ => by
        split_ifs
        · exact mul_nonneg (SCPos0.greenLen_nonneg G d k (x i) z) (sq_nonneg _)
        · simp
    have hcsL : (∑ k ∈ range L, Aik k) ^ 2 ≤ (L : ℝ) * ∑ k ∈ range L, Aik k ^ 2 := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq (range L) (fun _ => (1 : ℝ)) Aik
      simpa using h
    calc rowSum i ^ 2 = (∑ k ∈ range L, Aik k) ^ 2 := by rw [hsplit_row]
      _ ≤ (L : ℝ) * ∑ k ∈ range L, Aik k ^ 2 := hcsL
      _ ≤ (L : ℝ) * ∑ k ∈ range L,
            M2 * ∑ z, Walks.greenLen G d k (x i) z * (if z ∈ E R then f z ^ 2 else 0) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hAik_sq) (Nat.cast_nonneg L)
      _ = (L : ℝ) * M2 * ∑ k ∈ range L,
            ∑ z, Walks.greenLen G d k (x i) z * (if z ∈ E R then f z ^ 2 else 0) := by
          rw [← Finset.mul_sum, mul_assoc]
      _ ≤ (((2 * Cl + 1 : ℕ) : ℝ) * (R : ℝ)) * M2 * ∑ k ∈ range L,
            ∑ z, Walks.greenLen G d k (x i) z * (if z ∈ E R then f z ^ 2 else 0) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hL_le hM2) hsum_nn
      _ = ((2 * Cl + 1 : ℕ) : ℝ) * M2 * (R : ℝ) *
            ∑ z, (∑ k ∈ range L, Walks.greenLen G d k (x i) z) *
              (if z ∈ E R then f z ^ 2 else 0) := by
          rw [Finset.sum_comm]
          have e : ∑ z, ∑ k ∈ range L,
                Walks.greenLen G d k (x i) z * (if z ∈ E R then f z ^ 2 else 0) =
              ∑ z, (∑ k ∈ range L, Walks.greenLen G d k (x i) z) *
                (if z ∈ E R then f z ^ 2 else 0) :=
            Finset.sum_congr rfl fun z _ => (Finset.sum_mul _ _ _).symm
          rw [e]; ring
  -- Step 3: group rows by `m = Nat.log 2 (n i)`, apply [P9-COL], and use bounded scale overlap
  set Mset : Finset ℕ := univ.image (fun i : ι => Nat.log 2 (n i)) with hMset_def
  have hgroup : ∀ m ∈ Mset,
      ∑ i ∈ univ.filter (fun i : ι => Nat.log 2 (n i) = m), rowSum i ^ 2 ≤
        ((2 * Cl + 1 : ℕ) : ℝ) * M2 * Ccol * cLo⁻¹ *
          ∑ z, if z ∈ E (2 ^ m) then (1 + (rx G d W z : ℝ)) * f z ^ 2 else 0 := by
    intro m _
    set R := 2 ^ m with hR_def
    have hR1 : 1 ≤ R := Nat.one_le_two_pow
    let Fm : Finset ι := univ.filter (fun i : ι => Nat.log 2 (n i) = m)
    let FiltR : Finset ι :=
      univ.filter (fun i : ι => x i ∉ SCTransport.Hset G d K (1 / (R : ℝ)) (SCTransport.setA G P))
    have hsub_F : Fm ⊆ FiltR := by
      intro i hi
      simp only [Fm, FiltR, Finset.mem_filter, mem_univ, true_and] at hi ⊢
      have hdy : dyScale (n i) = R := by rw [dyScale, hi]
      rw [← hdy]
      exact hret i
    have hstep1 : ∑ i ∈ Fm, rowSum i ^ 2 ≤
        ((2 * Cl + 1 : ℕ) : ℝ) * M2 * (R : ℝ) *
          ∑ i ∈ FiltR, ∑ z, (∑ k ∈ range (2 * Cl * R + 1), Walks.greenLen G d k (x i) z) *
            (if z ∈ E R then f z ^ 2 else 0) := by
      calc ∑ i ∈ Fm, rowSum i ^ 2
          ≤ ∑ i ∈ Fm, ((2 * Cl + 1 : ℕ) : ℝ) * M2 * (R : ℝ) *
              ∑ z, (∑ k ∈ range (2 * Cl * R + 1), Walks.greenLen G d k (x i) z) *
                (if z ∈ E R then f z ^ 2 else 0) := by
            refine Finset.sum_le_sum fun i hi => ?_
            have hdy : dyScale (n i) = R := by
              rw [dyScale, (Finset.mem_filter.1 hi).2]
            simpa only [hdy] using hrow_sq i
        _ = ((2 * Cl + 1 : ℕ) : ℝ) * M2 * (R : ℝ) *
              ∑ i ∈ Fm, ∑ z, (∑ k ∈ range (2 * Cl * R + 1), Walks.greenLen G d k (x i) z) *
                (if z ∈ E R then f z ^ 2 else 0) := by rw [← Finset.mul_sum]
        _ ≤ ((2 * Cl + 1 : ℕ) : ℝ) * M2 * (R : ℝ) *
              ∑ i ∈ FiltR, ∑ z, (∑ k ∈ range (2 * Cl * R + 1), Walks.greenLen G d k (x i) z) *
                (if z ∈ E R then f z ^ 2 else 0) := by
            refine mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum_of_subset_of_nonneg hsub_F fun i _ _ =>
                Finset.sum_nonneg fun z _ => by
                  split_ifs
                  · exact mul_nonneg
                      (Finset.sum_nonneg fun k _ => SCPos0.greenLen_nonneg G d k (x i) z)
                      (sq_nonneg _)
                  · simp) (by positivity)
    have hstep2 : ∑ i ∈ FiltR, ∑ z, (∑ k ∈ range (2 * Cl * R + 1), Walks.greenLen G d k (x i) z) *
          (if z ∈ E R then f z ^ 2 else 0) ≤
        Ccol * ∑ z, (if z ∈ E R then f z ^ 2 else 0) := by
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_le_sum fun z _ => ?_
      rw [← Finset.sum_mul]
      split_ifs
      · exact mul_le_mul_of_nonneg_right
          (Hcol V G hdeg (SCTransport.setA G P) ι x hA hmult R hR1 z) (sq_nonneg _)
      · simp
    have hstep3 : (R : ℝ) * ∑ z, (if z ∈ E R then f z ^ 2 else 0) ≤
        cLo⁻¹ * ∑ z, if z ∈ E R then (1 + (rx G d W z : ℝ)) * f z ^ 2 else 0 := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun z _ => ?_
      by_cases hz : z ∈ E R
      · rw [if_pos hz, if_pos hz]
        have hlo_z : cLo * (R : ℝ) ≤ 1 + (rx G d W z : ℝ) := (Finset.mem_filter.1 hz).2.1
        have hR_le : (R : ℝ) ≤ cLo⁻¹ * (1 + (rx G d W z : ℝ)) := by
          rw [← div_eq_inv_mul, le_div_iff₀ hcLo]
          linarith
        calc (R : ℝ) * f z ^ 2 ≤ (cLo⁻¹ * (1 + (rx G d W z : ℝ))) * f z ^ 2 :=
              mul_le_mul_of_nonneg_right hR_le (sq_nonneg _)
          _ = cLo⁻¹ * ((1 + (rx G d W z : ℝ)) * f z ^ 2) := by ring
      · rw [if_neg hz, if_neg hz, mul_zero, mul_zero]
    calc ∑ i ∈ Fm, rowSum i ^ 2
        ≤ ((2 * Cl + 1 : ℕ) : ℝ) * M2 * (R : ℝ) *
            (Ccol * ∑ z, (if z ∈ E R then f z ^ 2 else 0)) :=
          hstep1.trans (mul_le_mul_of_nonneg_left hstep2 (by positivity))
      _ = ((2 * Cl + 1 : ℕ) : ℝ) * M2 * Ccol *
            ((R : ℝ) * ∑ z, (if z ∈ E R then f z ^ 2 else 0)) := by ring
      _ ≤ ((2 * Cl + 1 : ℕ) : ℝ) * M2 * Ccol *
            (cLo⁻¹ * ∑ z, if z ∈ E R then (1 + (rx G d W z : ℝ)) * f z ^ 2 else 0) :=
          mul_le_mul_of_nonneg_left hstep3 (by positivity)
      _ = ((2 * Cl + 1 : ℕ) : ℝ) * M2 * Ccol * cLo⁻¹ *
            ∑ z, if z ∈ E R then (1 + (rx G d W z : ℝ)) * f z ^ 2 else 0 := by ring
  -- Step 4: sum over dyadic scales `m ∈ Mset` and bound overlap per vertex `z`
  have hfib : ∑ i : ι, rowSum i ^ 2 =
      ∑ m ∈ Mset, ∑ i ∈ univ.filter (fun i : ι => Nat.log 2 (n i) = m), rowSum i ^ 2 := by
    rw [Finset.sum_fiberwise_of_maps_to (s := univ) (t := Mset)
      (g := fun i : ι => Nat.log 2 (n i)) (fun i _ => Finset.mem_image_of_mem _ (mem_univ i))]
  have hoverlap : ∑ m ∈ Mset, ∑ z, (if z ∈ E (2 ^ m) then (1 + (rx G d W z : ℝ)) * f z ^ 2 else 0) ≤
      (Nov : ℝ) * ∑ z, (1 + (rx G d W z : ℝ)) * f z ^ 2 := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun z _ => ?_
    have hcnt : ∑ m ∈ Mset, (if z ∈ E (2 ^ m) then (1 + (rx G d W z : ℝ)) * f z ^ 2 else 0) =
        ((Mset.filter (fun m => z ∈ E (2 ^ m))).card : ℝ) *
          ((1 + (rx G d W z : ℝ)) * f z ^ 2) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rw [hcnt]
    refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (by positivity) (sq_nonneg _))
    have hcard : (Mset.filter (fun m => z ∈ E (2 ^ m))).card ≤ Nov := by
      refine p15_large_aux.scale_overlap_card (rbar := 1 + (rx G d W z : ℝ)) hcLo _ fun m hm => ?_
      have hzE := (Finset.mem_filter.1 hm).2
      have hbd := (Finset.mem_filter.1 hzE).2
      simpa only [Nat.cast_pow, Nat.cast_ofNat] using hbd
    exact_mod_cast hcard
  calc ∑ i : ι, rowSum i ^ 2
      = ∑ m ∈ Mset, ∑ i ∈ univ.filter (fun i : ι => Nat.log 2 (n i) = m), rowSum i ^ 2 := hfib
    _ ≤ ∑ m ∈ Mset, ((2 * Cl + 1 : ℕ) : ℝ) * M2 * Ccol * cLo⁻¹ *
          ∑ z, if z ∈ E (2 ^ m) then (1 + (rx G d W z : ℝ)) * f z ^ 2 else 0 :=
        Finset.sum_le_sum hgroup
    _ = ((2 * Cl + 1 : ℕ) : ℝ) * M2 * Ccol * cLo⁻¹ *
          ∑ m ∈ Mset, ∑ z, if z ∈ E (2 ^ m) then (1 + (rx G d W z : ℝ)) * f z ^ 2 else 0 := by
        rw [← Finset.mul_sum]
    _ ≤ ((2 * Cl + 1 : ℕ) : ℝ) * M2 * Ccol * cLo⁻¹ *
          ((Nov : ℝ) * ∑ z, (1 + (rx G d W z : ℝ)) * f z ^ 2) :=
        mul_le_mul_of_nonneg_left hoverlap (by positivity)
    _ = C * ∑ z, (1 + (rx G d W z : ℝ)) * f z ^ 2 := by rw [hC_def]; ring

end CritFPTAS.SCCutsPre.N

#print axioms CritFPTAS.SCCutsPre.N.p15_large_proof
