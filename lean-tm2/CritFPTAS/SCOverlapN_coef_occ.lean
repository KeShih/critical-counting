import CritFPTAS.SCOverlapDefs
import CritFPTAS.SCTransportFinal
import CritFPTAS.scclkrowsN_c8
import CritFPTAS.SCCutsPreN_p11_r_le_n

/-!
# SC-OVERLAP node `N.coef_occ`: occurrence certificate with insertion and reversal counts (`overlap.md:119–123`)

Frozen sub-node of `[COEF]` (agy repair 2026-12-25). Inputs: none (combinatorial on `rowCoef`,
`bInt`, `finInt`, `chkPre`, `chkFwd`, `avgPar`). Upgraded to all `ε0 > 0` by `coefCertFor_of_half`.

Reused: `SCTransport.scale_bounds`, `SCTransport.vb_greenLen_symm`, `SCTransport.v0b_le_Sop`,
`SCTransport.v0b_Sop_nonneg`, `SCClkRows.NP.c8_sum_greenLen_le`, `SCClkRows.NP.c8_path_list`,
`SCCutsPre.N.cutCharge_nonneg`, `SCPos0.posE_nonneg`, `SCPos0.greenLen_nonneg`,
`Walks.mem_pfrom`, `Walks.mem_pl`, `Walks.pl_eq_filter`, `Walks.sum_pfrom`, `Walks.sum_le_of_inj`,
`Walks.sum_biUnion_le'`, `Walks.getLastD_eq_iff`, `Walks.ne_nil_of_head`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Finset

namespace CritFPTAS.SCOverlap

open CritFPTAS CritFPTAS.SCBatches

/-! ## Section 1: Elementary scale, parameter-set, and geometric-sum helpers -/

section elem

private lemma geom_sum_three_quarters (n : ℕ) :
    ∑ j ∈ range n, ((3 : ℝ) / 4) ^ j ≤ 4 := by
  rw [geom_sum_eq (by norm_num)]
  have hnn : (0 : ℝ) ≤ ((3 : ℝ) / 4) ^ n := by positivity
  have e : (((3 : ℝ) / 4) ^ n - 1) / ((3 : ℝ) / 4 - 1) = 4 - 4 * ((3 : ℝ) / 4) ^ n := by ring
  rw [e]; linarith

private lemma rpow_cancel_le {d : ℕ} (hd : 2 ≤ d) {ε0 : ℝ} (hε0h : ε0 ≤ 1 / 2) (j : ℕ) :
    (d : ℝ) ^ j * (d : ℝ) ^ (-(2 - ε0) * (j : ℝ)) ≤ ((3 : ℝ) / 4) ^ j := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd1 : (1 : ℝ) ≤ d := by linarith
  have hd0 : (0 : ℝ) < d := by linarith
  have hlhs : (d : ℝ) ^ j * (d : ℝ) ^ (-(2 - ε0) * (j : ℝ)) =
      ((d : ℝ) ^ (-(1 - ε0))) ^ j := by
    rw [← Real.rpow_natCast (d : ℝ) j, ← Real.rpow_add hd0,
      ← Real.rpow_natCast ((d : ℝ) ^ (-(1 - ε0))) j, ← Real.rpow_mul hd0.le]
    congr 1; ring
  rw [hlhs]
  refine pow_le_pow_left₀ (Real.rpow_nonneg hd0.le _) ?_ j
  have hstep1 : (d : ℝ) ^ (-(1 - ε0)) ≤ (d : ℝ) ^ (-(1 / 2 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hd1 (by linarith)
  have hsq : ((d : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 ≤ ((3 : ℝ) / 4) ^ 2 := by
    have h1 : ((d : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 = (d : ℝ)⁻¹ := by
      rw [← Real.rpow_natCast ((d : ℝ) ^ (-(1 / 2 : ℝ))) 2, ← Real.rpow_mul hd0.le]
      norm_num [Real.rpow_neg_one]
    rw [h1]
    have hinv : (d : ℝ)⁻¹ ≤ 1 / 2 := by
      rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hd2
    linarith
  have hstep2 : (d : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 3 / 4 := by
    nlinarith [Real.rpow_nonneg hd0.le (-(1 / 2 : ℝ))]
  exact hstep1.trans hstep2

private lemma Vc_pos_and_le_one {d : ℕ} (hd : 2 ≤ d) {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hdeg : ∀ v, G.degree v ≤ d + 1)
    {W : V → ℝ} (hW : ∀ z, 0 ≤ W z) (x : V) :
    0 < SCCutsPre.Vc G d W x ∧ SCCutsPre.Vc G d W x ≤ 1 := by
  refine ⟨?_, min_le_left _ _⟩
  set g : V → ℝ := fun y =>
    SCPos0.posE G d y + (Fintype.card V : ℝ)⁻¹ + SCCutsPre.cutCharge G d y
  have hg : ∀ y, 0 ≤ g y := fun y =>
    add_nonneg (add_nonneg (SCPos0.posE_nonneg G d y) (by positivity))
      (SCCutsPre.N.cutCharge_nonneg hd G hdeg y)
  have hcard : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos_iff.2 ⟨x⟩
  have hgx : 0 < g x := by
    have h1 := SCPos0.posE_nonneg G d x
    have h2 : (0 : ℝ) < (Fintype.card V : ℝ)⁻¹ := inv_pos.2 hcard
    have h3 := SCCutsPre.N.cutCharge_nonneg hd G hdeg x
    linarith
  have hSop_g : 0 < SCTransport.Sop G d g x :=
    lt_of_lt_of_le hgx (SCTransport.v0b_le_Sop G d g hg x)
  have hV0 : 0 < SCTransport.V0 G d (SCCutsPre.cutCharge G d) x := lt_min one_pos hSop_g
  have hSop_W : 0 ≤ SCTransport.Sop G d W x := SCTransport.v0b_Sop_nonneg G d W hW x
  unfold SCCutsPre.Vc SCTransport.Vfun
  exact lt_min one_pos (by linarith)

private lemma Rsc_le_c0_mul_rx {d : ℕ} (hd : 2 ≤ d) {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hdeg : ∀ v, G.degree v ≤ d + 1)
    {c0 : ℝ} (hc0 : 0 < c0) {W : V → ℝ} (hW : ∀ z, 0 ≤ W z) (x : V)
    (hR2 : 2 ≤ Rsc G d c0 W x) :
    (Rsc G d c0 W x : ℝ) ≤ c0 * (SCCutsPre.rx G d W x : ℝ) := by
  have hv := Vc_pos_and_le_one hd G hdeg hW x
  set v := SCCutsPre.Vc G d W x
  set s := SCTransport.scIdx d c0 v
  have hs1 : 1 ≤ s := by
    by_contra h0
    have hs0 : s = 0 := by omega
    unfold Rsc at hR2
    change 2 ≤ 2 ^ s at hR2
    rw [hs0] at hR2; omega
  have hsb := (SCTransport.scale_bounds hd hc0 hv.1 hv.2).2 hs1
  have hR_eq : (Rsc G d c0 W x : ℝ) = (2 : ℝ) ^ s := by
    unfold Rsc; push_cast; rfl
  have hd1 : (1 : ℝ) < d := by exact_mod_cast (by omega : 1 < d)
  have hdpos : (0 : ℝ) < d := by linarith
  have hinv : (d : ℝ) ^ ((Rsc G d c0 W x : ℝ) / c0) ≤ 1 / v := by
    rw [one_div, le_inv_comm₀ (Real.rpow_pos_of_pos hdpos _) hv.1,
      ← Real.rpow_neg hdpos.le, ← neg_div, hR_eq]
    exact hsb
  have hlog : (Rsc G d c0 W x : ℝ) / c0 ≤ Real.logb (d : ℝ) (1 / v) := by
    have := Real.logb_le_logb_of_le hd1 (Real.rpow_pos_of_pos hdpos _) hinv
    rwa [Real.logb_rpow hdpos hd1.ne'] at this
  have hceil : Real.logb (d : ℝ) (1 / v) ≤ (SCCutsPre.rx G d W x : ℝ) :=
    Nat.le_ceil _
  exact (div_le_iff₀ hc0).1 (hlog.trans hceil) |>.trans_eq (mul_comm _ _)

private lemma Rsc_le_rx_of_le_half {d : ℕ} (hd : 2 ≤ d) {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hdeg : ∀ v, G.degree v ≤ d + 1)
    {c0 : ℝ} (hc0 : 0 < c0) (hc0h : c0 ≤ 1 / 2) {W : V → ℝ} (hW : ∀ z, 0 ≤ W z) (x : V)
    (hR2 : 2 ≤ Rsc G d c0 W x) :
    Rsc G d c0 W x ≤ SCCutsPre.rx G d W x := by
  have h1 := Rsc_le_c0_mul_rx hd G hdeg hc0 hW x hR2
  have h2 : (Rsc G d c0 W x : ℝ) ≤ (SCCutsPre.rx G d W x : ℝ) := by
    nlinarith [Nat.cast_nonneg (α := ℝ) (SCCutsPre.rx G d W x)]
  exact_mod_cast h2

private lemma parSet_nonempty {c0 : ℝ} (hc0 : 0 < c0) (hc0h : c0 ≤ 1 / 2) {K R : ℕ}
    (hR : 1 ≤ R) : (parSet c0 K R).Nonempty := by
  have hlen_ne : (lenSet c0 R).Nonempty := by
    set lo := ⌈5 * (R : ℝ) / c0⌉₊
    set hi := ⌊10 * (R : ℝ) / c0⌋₊
    have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast hR
    have hdiff : (lo : ℝ) + 1 ≤ 10 * (R : ℝ) / c0 := by
      have hceil : (lo : ℝ) < 5 * (R : ℝ) / c0 + 1 := Nat.ceil_lt_add_one (by positivity)
      have hgap : (2 : ℝ) ≤ 5 * (R : ℝ) / c0 := by
        rw [le_div_iff₀ hc0]; nlinarith
      have h10 : 10 * (R : ℝ) / c0 = 2 * (5 * (R : ℝ) / c0) := by ring
      linarith
    have hlo_hi : lo + 1 ≤ hi := Nat.le_floor (by push_cast; exact hdiff)
    rcases Nat.even_or_odd lo with hev | ⟨k, hk⟩
    · exact ⟨lo, Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨le_rfl, by omega⟩, hev⟩⟩
    · refine ⟨lo + 1, Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨by omega, hlo_hi⟩, ?_⟩⟩
      exact ⟨k + 1, by omega⟩
  have hdep_ne : (depSet R).Nonempty :=
    ⟨2 * R, Finset.mem_Icc.2 ⟨le_rfl, by omega⟩⟩
  unfold parSet
  refine Finset.Nonempty.product ?_ ?_
  · exact Fintype.piFinset_nonempty.2 fun _ => hlen_ne
  · exact Fintype.piFinset_nonempty.2 fun _ => Fintype.piFinset_nonempty.2 fun _ => hdep_ne

private lemma bfac_nonneg {d : ℕ} {V : Type} [Fintype V] [DecidableEq V]
    (ε : ℝ) (μ : (V → Bool) → ℝ) (L : List (Tst V d)) (σ : V → Bool) :
    0 ≤ bfac ε μ L σ := by
  unfold bfac
  have hsum : 0 ≤ (L.map (fun t => (d : ℝ) ^ (ε * (t.sc : ℝ)) * tfail μ t σ)).sum := by
    refine List.sum_nonneg fun z hz => ?_
    rcases List.mem_map.1 hz with ⟨t, _, rfl⟩
    refine mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg d) _) ?_
    unfold tfail; split_ifs <;> norm_num
  linarith

end elem

/-! ## Section 2: Contiguity and bounds for `batches`, `batAt`, `batEnd`, `totLen`, `nBat` -/

section batches

private def Contig (a b : ℕ) : List Bat → Prop
  | [] => a = b
  | B :: L => B.start = a ∧ 1 ≤ B.len ∧ Contig (B.start + B.len) b L

private lemma Contig.append {a b c : ℕ} {L₁ L₂ : List Bat}
    (h1 : Contig a b L₁) (h2 : Contig b c L₂) : Contig a c (L₁ ++ L₂) := by
  induction L₁ generalizing a with
  | nil => simp only [Contig] at h1; simpa [h1] using h2
  | cons B L ih => exact ⟨h1.1, h1.2.1, ih h1.2.2⟩

private lemma Contig.head_start {a b : ℕ} {L : List Bat} (h : Contig a b L) (hne : 0 < L.length) :
    L[0].start = a := by
  cases L with
  | nil => simp at hne
  | cons B L' => exact h.1

private lemma Contig.len_pos {a b : ℕ} {L : List Bat} (h : Contig a b L) :
    ∀ i (hi : i < L.length), 1 ≤ L[i].len := by
  induction L generalizing a with
  | nil => intro i hi; simp at hi
  | cons B L' ih =>
    intro i hi
    cases i with
    | zero => exact h.2.1
    | succ i' => exact ih h.2.2 i' (by simpa using hi)

private lemma Contig.step {a b : ℕ} {L : List Bat} (h : Contig a b L) :
    ∀ i (hi : i + 1 < L.length), L[i].start + L[i].len = L[i + 1].start := by
  induction L generalizing a with
  | nil => intro i hi; simp at hi
  | cons B L' ih =>
    intro i hi
    cases i with
    | zero =>
      have hne : 0 < L'.length := by simpa using hi
      simpa using (h.2.2.head_start hne).symm
    | succ i' => exact ih h.2.2 i' (by simpa using hi)

private lemma Contig.last_end {a b : ℕ} {L : List Bat} (h : Contig a b L) (hne : 0 < L.length) :
    L[L.length - 1].start + L[L.length - 1].len = b := by
  induction L generalizing a with
  | nil => simp at hne
  | cons B L' ih =>
    cases L' with
    | nil => simp only [Contig] at h; simpa using h.2.2
    | cons B2 L'' => exact ih h.2.2 (by simp)

private lemma Contig.mono_start {a b : ℕ} {L : List Bat} (h : Contig a b L) :
    ∀ {i j : ℕ} (hi : i < L.length) (hj : j < L.length), i ≤ j → L[i].start ≤ L[j].start := by
  intro i j hi hj hij
  induction j with
  | zero =>
    have : i = 0 := by omega
    subst this; exact le_rfl
  | succ j' ih =>
    rcases hij.eq_or_lt with rfl | hlt
    · exact le_rfl
    · have hj' : j' < L.length := by omega
      have hstep := h.step j' hj
      have := ih hj' (by omega)
      omega

private lemma Contig.add_len_le_start {a b : ℕ} {L : List Bat} (h : Contig a b L)
    {i j : ℕ} (hi : i < L.length) (hj : j < L.length) (hlt : i < j) :
    L[i].start + L[i].len ≤ L[j].start := by
  have hi1 : i + 1 < L.length := by omega
  rw [h.step i hi1]
  exact h.mono_start hi1 hj (by omega)

private lemma Contig.end_le {a b : ℕ} {L : List Bat} (h : Contig a b L)
    {i : ℕ} (hi : i < L.length) : L[i].start + L[i].len ≤ b := by
  by_cases hlast : i = L.length - 1
  · subst hlast; exact (h.last_end (by omega)).le
  · have h1 := h.add_len_le_start hi (by omega : L.length - 1 < L.length) (by omega)
    have h2 := h.last_end (by omega)
    omega

private lemma blkStart_zero {K NB : ℕ} (θ : RPar K NB) : blkStart θ 0 = 0 := by
  unfold blkStart; simp

private lemma blkStart_succ {K NB : ℕ} (θ : RPar K NB) (h : Fin K) :
    blkStart θ (h.1 + 1) = blkStart θ h.1 + θ.1 h := by
  unfold blkStart
  have h1 : ∀ h' : Fin K,
      (if h'.1 < h.1 + 1 then θ.1 h' else 0) =
        (if h'.1 < h.1 then θ.1 h' else 0) + (if h' = h then θ.1 h' else 0) := by
    intro h'
    by_cases heq : h' = h
    · subst heq; simp
    · have hne : h'.1 ≠ h.1 := fun hc => heq (Fin.ext hc)
      by_cases hlt : h'.1 < h.1
      · have hlt' : h'.1 < h.1 + 1 := by omega
        simp [hlt, hlt', heq]
      · have hlt' : ¬ h'.1 < h.1 + 1 := by omega
        simp [hlt, hlt', heq]
  simp only [h1, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private lemma parSet_len_bounds {c0 : ℝ} {K R : ℕ} (hc0 : 0 < c0) (hR : 1 ≤ R)
    {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R) (h : Fin K) :
    1 ≤ θ.1 h ∧ (θ.1 h : ℝ) ≤ 10 * (R : ℝ) / c0 := by
  have h1 : θ.1 ∈ Fintype.piFinset (fun _ : Fin K => lenSet c0 R) := (Finset.mem_product.1 hθ).1
  have h2 : θ.1 h ∈ lenSet c0 R := (Fintype.mem_piFinset.1 h1) h
  have h3 := Finset.mem_Icc.1 (Finset.mem_filter.1 h2).1
  have h4 : (0 : ℝ) < 5 * (R : ℝ) / c0 := by positivity
  have h5 : 0 < ⌈5 * (R : ℝ) / c0⌉₊ := Nat.ceil_pos.2 h4
  refine ⟨by omega, (Nat.cast_le.2 h3.2).trans (Nat.floor_le (by positivity))⟩

private lemma blockBats_contig {K NB : ℕ} (R : ℕ) (hR : 1 ≤ R) (θ : RPar K NB)
    (h : Fin K) (hℓ : 1 ≤ θ.1 h) :
    Contig (blkStart θ h.1) (blkStart θ h.1 + θ.1 h)
      ((List.range (nbIn R (θ.1 h))).map (fun b =>
        ⟨h.1, blkStart θ h.1 + b * R, min R (θ.1 h - b * R), depAt θ R h b,
          decide (b + 1 = nbIn R (θ.1 h))⟩)) := by
  set ℓ := θ.1 h
  set m := nbIn R ℓ
  have hm_ge : ℓ ≤ m * R := by
    have hdiv : R * m + (ℓ + R - 1) % R = ℓ + R - 1 := Nat.div_add_mod (ℓ + R - 1) R
    have hmod : (ℓ + R - 1) % R < R := Nat.mod_lt _ (by omega)
    have hcomm : R * m = m * R := mul_comm _ _
    omega
  have hstep : ∀ r ≤ m,
      Contig (blkStart θ h.1) (blkStart θ h.1 + min (r * R) ℓ)
        ((List.range r).map (fun b =>
          ⟨h.1, blkStart θ h.1 + b * R, min R (ℓ - b * R), depAt θ R h b,
            decide (b + 1 = m)⟩)) := by
    intro r
    induction r with
    | zero => intro _; simp [Contig]
    | succ r ih =>
      intro hr
      have hrlt : r * R < ℓ := by
        have h1 : r + 1 ≤ (ℓ + R - 1) / R := hr
        have h2 : (r + 1) * R ≤ ℓ + R - 1 := (Nat.le_div_iff_mul_le (by omega)).1 h1
        have : (r + 1) * R = r * R + R := by ring
        omega
      rw [List.range_succ, List.map_append]
      have hih := ih (by omega)
      rw [min_eq_left (Nat.le_of_lt hrlt)] at hih
      refine hih.append ?_
      simp only [List.map_cons, List.map_nil, Contig, true_and]
      refine ⟨by omega, ?_⟩
      have : (r + 1) * R = r * R + R := by ring
      omega
  have hfin := hstep m le_rfl
  rwa [min_eq_right hm_ge] at hfin

private lemma batches_contig {c0 : ℝ} {K R : ℕ} (hc0 : 0 < c0) (hR : 1 ≤ R)
    {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R) :
    Contig 0 (totLen θ) (batches R θ) := by
  let f : Fin K → List Bat := fun h =>
    (List.range (nbIn R (θ.1 h))).map (fun b =>
      ⟨h.1, blkStart θ h.1 + b * R, min R (θ.1 h - b * R), depAt θ R h b,
        decide (b + 1 = nbIn R (θ.1 h))⟩)
  have hpref : ∀ n (hn : n ≤ K), Contig 0 (blkStart θ n) (((List.finRange K).take n).flatMap f) := by
    intro n
    induction n with
    | zero => intro _; simp [Contig, blkStart_zero]
    | succ n ih =>
      intro hn
      have hn' : n < K := by omega
      have htake : (List.finRange K).take (n + 1) =
          (List.finRange K).take n ++ [⟨n, hn'⟩] := by
        apply List.ext_getElem
        · simp [Nat.min_eq_left (by omega : n + 1 ≤ K), Nat.min_eq_left (by omega : n ≤ K)]
        · intro i h1 h2
          by_cases hin : i < n
          · rw [List.getElem_take, List.getElem_append_left (by simp; omega), List.getElem_take]
          · have hi : i = n := by simp at h1; omega
            rw [List.getElem_take, List.getElem_append_right (by simp; omega)]
            simp [hi, Nat.min_eq_left (by omega : n ≤ K)]
      rw [htake, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        blkStart_succ θ ⟨n, hn'⟩]
      exact (ih (by omega)).append
        (blockBats_contig R hR θ ⟨n, hn'⟩ (parSet_len_bounds hc0 hR hθ ⟨n, hn'⟩).1)
  have hK := hpref K le_rfl
  rwa [List.take_of_length_le (by simp)] at hK

private lemma batAt_eq_getElem {K NB : ℕ} (R : ℕ) (θ : RPar K NB) {k : ℕ} (hk : k < nBat R θ) :
    batAt R θ k = (batches R θ)[k] := by
  unfold batAt; exact List.getD_eq_getElem _ _ hk

private def batEnd {K NB : ℕ} (R : ℕ) (θ : RPar K NB) (m : ℕ) : ℕ :=
  if m < nBat R θ then (batAt R θ m).start else totLen θ

private lemma batEnd_zero {c0 : ℝ} {K R : ℕ} (hc0 : 0 < c0) (hR : 1 ≤ R)
    {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R) : batEnd R θ 0 = 0 := by
  have hc := batches_contig hc0 hR hθ
  unfold batEnd
  split_ifs with h0
  · rw [batAt_eq_getElem R θ h0]; exact hc.head_start h0
  · have hnil : batches R θ = [] := List.eq_nil_of_length_eq_zero (by unfold nBat at h0; omega)
    rw [hnil] at hc; exact hc.symm

private lemma batEnd_lt {K NB : ℕ} (R : ℕ) (θ : RPar K NB) {k : ℕ} (hk : k < nBat R θ) :
    batEnd R θ k = (batAt R θ k).start := by
  simp [batEnd, hk]

private lemma batEnd_nBat {K NB : ℕ} (R : ℕ) (θ : RPar K NB) :
    batEnd R θ (nBat R θ) = totLen θ := by
  simp [batEnd]

private lemma batEnd_succ {c0 : ℝ} {K R : ℕ} (hc0 : 0 < c0) (hR : 1 ≤ R)
    {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R) {k : ℕ} (hk : k < nBat R θ) :
    batEnd R θ (k + 1) = (batAt R θ k).start + (batAt R θ k).len := by
  have hc := batches_contig hc0 hR hθ
  unfold batEnd
  split_ifs with h1
  · rw [batAt_eq_getElem R θ h1, batAt_eq_getElem R θ hk]
    exact (hc.step k h1).symm
  · have hlast : k = (batches R θ).length - 1 := by unfold nBat at hk h1; omega
    rw [batAt_eq_getElem R θ hk]
    have := hc.last_end (by unfold nBat at hk; omega)
    simpa [hlast] using this.symm

private lemma batEnd_le_totLen {c0 : ℝ} {K R : ℕ} (hc0 : 0 < c0) (hR : 1 ≤ R)
    {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R) {m : ℕ} (hm : m ≤ nBat R θ) :
    batEnd R θ m ≤ totLen θ := by
  have hc := batches_contig hc0 hR hθ
  unfold batEnd
  split_ifs with hlt
  · rw [batAt_eq_getElem R θ hlt]
    have := hc.end_le hlt; omega
  · exact le_rfl

private lemma batEnd_mono {c0 : ℝ} {K R : ℕ} (hc0 : 0 < c0) (hR : 1 ≤ R)
    {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R) {m₁ m₂ : ℕ}
    (h12 : m₁ ≤ m₂) (hm2 : m₂ ≤ nBat R θ) : batEnd R θ m₁ ≤ batEnd R θ m₂ := by
  induction m₂ with
  | zero =>
    have : m₁ = 0 := by omega
    subst this; exact le_rfl
  | succ m₂ ih =>
    rcases h12.eq_or_lt with rfl | hlt
    · exact le_rfl
    · have hle := ih (by omega) (by omega)
      rw [batEnd_succ hc0 hR hθ (by omega), ← batEnd_lt R θ (by omega)]
      omega

private lemma batAt_bounds {c0 : ℝ} {K R : ℕ} (hc0 : 0 < c0) (hR : 1 ≤ R)
    {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R) {k : ℕ} (hk : k < nBat R θ) :
    1 ≤ (batAt R θ k).len ∧ (batAt R θ k).len ≤ R ∧
      2 * R ≤ (batAt R θ k).dep ∧ (batAt R θ k).dep ≤ 3 * R := by
  have hmem : batAt R θ k ∈ batches R θ := by
    rw [batAt_eq_getElem R θ hk]; exact List.getElem_mem hk
  have hlen1 : 1 ≤ (batAt R θ k).len := by
    have hc := batches_contig hc0 hR hθ
    rw [batAt_eq_getElem R θ hk]; exact hc.len_pos k hk
  unfold batches at hmem
  rw [List.mem_flatMap] at hmem
  obtain ⟨h, _, hbmem⟩ := hmem
  rw [List.mem_map] at hbmem
  obtain ⟨b, _, hBeq⟩ := hbmem
  rw [← hBeq] at hlen1 ⊢
  have h2 : θ.2 ∈ Fintype.piFinset
      (fun _ : Fin K => Fintype.piFinset (fun _ : Fin (nbMax c0) => depSet R)) :=
    (Finset.mem_product.1 hθ).2
  have hdep : 2 * R ≤ depAt θ R h b ∧ depAt θ R h b ≤ 3 * R := by
    unfold depAt
    split_ifs with hb
    · exact Finset.mem_Icc.1 ((Fintype.mem_piFinset.1 ((Fintype.mem_piFinset.1 h2) h)) ⟨b, hb⟩)
    · omega
  exact ⟨hlen1, Nat.min_le_left _ _, hdep.1, hdep.2⟩

private lemma totLen_le_Bc {c0 : ℝ} {K R : ℕ} (hc0 : 0 < c0) (hR : 1 ≤ R)
    {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R) :
    totLen θ ≤ Bc c0 K * R := by
  have hreal : (totLen θ : ℝ) ≤ (Bc c0 K : ℝ) * (R : ℝ) := by
    have hsum : (totLen θ : ℝ) = ∑ h : Fin K, (θ.1 h : ℝ) := by
      unfold totLen blkStart
      push_cast
      exact Finset.sum_congr rfl fun h _ => by simp [h.2]
    rw [hsum]
    calc ∑ h : Fin K, (θ.1 h : ℝ)
        ≤ ∑ _h : Fin K, (10 * (R : ℝ) / c0) :=
          Finset.sum_le_sum fun h _ => (parSet_len_bounds hc0 hR hθ h).2
      _ = (K : ℝ) * (10 * (R : ℝ) / c0) := by simp
      _ ≤ (11 * (K : ℝ) / c0) * (R : ℝ) := by
          have : (K : ℝ) * (10 * (R : ℝ) / c0) = (10 * (K : ℝ) / c0) * (R : ℝ) := by ring
          rw [this]
          refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg R)
          rw [div_le_div_iff_of_pos_right hc0]
          nlinarith [Nat.cast_nonneg (α := ℝ) K]
      _ ≤ (Bc c0 K : ℝ) * (R : ℝ) := by
          refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg R)
          unfold Bc; push_cast
          linarith [Nat.le_ceil (11 * (K : ℝ) / c0)]
  exact_mod_cast hreal

private lemma nBat_le {c0 : ℝ} {K R : ℕ} (hc0 : 0 < c0) (hR : 1 ≤ R)
    {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R) :
    nBat R θ ≤ K * nbMax c0 := by
  unfold nBat batches
  rw [List.length_flatMap]
  have hmap : ∀ h : Fin K,
      ((List.range (nbIn R (θ.1 h))).map (fun b =>
        (⟨h.1, blkStart θ h.1 + b * R, min R (θ.1 h - b * R), depAt θ R h b,
          decide (b + 1 = nbIn R (θ.1 h))⟩ : Bat))).length ≤ nbMax c0 := by
    intro h
    rw [List.length_map, List.length_range]
    have hlen := (parSet_len_bounds hc0 hR hθ h).2
    have hle_mul : θ.1 h ≤ ⌈10 / c0⌉₊ * R := by
      have : (θ.1 h : ℝ) ≤ (⌈10 / c0⌉₊ : ℝ) * (R : ℝ) := by
        calc (θ.1 h : ℝ) ≤ 10 * (R : ℝ) / c0 := hlen
          _ = (10 / c0) * (R : ℝ) := by ring
          _ ≤ (⌈10 / c0⌉₊ : ℝ) * (R : ℝ) :=
              mul_le_mul_of_nonneg_right (Nat.le_ceil _) (Nat.cast_nonneg R)
      exact_mod_cast this
    unfold nbIn nbMax
    have hdiv : (θ.1 h + R - 1) / R ≤ ⌈10 / c0⌉₊ := by
      have h1 : θ.1 h + R - 1 < (⌈10 / c0⌉₊ + 1) * R := by
        have : (⌈10 / c0⌉₊ + 1) * R = ⌈10 / c0⌉₊ * R + R := by ring
        omega
      have := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
      omega
    omega
  calc ((List.finRange K).map _).sum
      ≤ ((List.finRange K).map (fun _ => nbMax c0)).sum :=
        List.sum_le_sum fun h _ => hmap h
    _ = K * nbMax c0 := by simp

end batches

/-! ## Section 3: Route prefixes, `card_rtPre_take_eq_le`, and `hbField` support -/

section routes

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

private lemma mem_rtPre_iff {a₀ x : V} {M : ℕ} {u : List V} :
    u ∈ rtPre G a₀ x M ↔
      u.head? = some x ∧ u.Nodup ∧ u.IsChain G.Adj ∧ u.length = M + 1 ∧ a₀ ∉ u := by
  unfold rtPre; rw [Finset.mem_filter, Walks.mem_pfrom]; tauto

private lemma vtx_eq_getElem {x : V} {u : List V} {t : ℕ} (ht : t < u.length) :
    vtx x u t = u[t]'ht := by
  unfold vtx; exact List.getD_eq_getElem u x ht

private lemma prd_eq_getElem {a₀ : V} {u : List V} {t : ℕ} (ht0 : 1 ≤ t) (ht : t - 1 < u.length) :
    prd a₀ u t = u[t - 1]'ht := by
  unfold prd; rw [if_neg (by omega)]; exact List.getD_eq_getElem u a₀ ht

private lemma vtx_zero_eq {x : V} {u : List V} (hh : u.head? = some x) :
    vtx x u 0 = x := by
  cases u with
  | nil => simp at hh
  | cons v vs => simp only [List.head?_cons, Option.some.injEq] at hh; simp [vtx, hh]

private lemma getLastD_eq_getElem {l : List V} (hne : l ≠ []) (dv : V) :
    l.getLastD dv = l[l.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hne) Nat.one_pos) := by
  rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hne, Option.getD_some,
    List.getLast_eq_getElem]

private lemma getLastD_eq_getElem_of_length {α : Type*} {q : List α} {n : ℕ} (dflt : α)
    (h : q.length = n + 1) : q.getLastD dflt = q[n]'(by omega) := by
  rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?]
  have h1 : q.length - 1 = n := by omega
  rw [h1, List.getElem?_eq_getElem (by omega)]; rfl

private lemma rtPre_adj_prd_vtx {a₀ x : V} (hadj : G.Adj a₀ x) {M : ℕ} {u : List V}
    (hu : u ∈ rtPre G a₀ x M) {t : ℕ} (ht : t ≤ M) :
    G.Adj (prd a₀ u t) (vtx x u t) := by
  obtain ⟨hh, _, hch, hlen, _⟩ := (mem_rtPre_iff G).1 hu
  cases t with
  | zero => rw [vtx_zero_eq hh]; simpa [prd] using hadj
  | succ t' =>
    rw [prd_eq_getElem (by omega) (by omega), vtx_eq_getElem (by omega)]
    exact List.isChain_iff_getElem.1 hch t' (by omega)

private lemma rtPre_next_mem_kidsF {a₀ x : V} {M : ℕ} {u : List V}
    (hu : u ∈ rtPre G a₀ x M) {t : ℕ} (ht : t < M) :
    vtx x u (t + 1) ∈ kidsF G (prd a₀ u t) (vtx x u t) := by
  obtain ⟨_, hnd, hch, hlen, ha0⟩ := (mem_rtPre_iff G).1 hu
  unfold kidsF
  rw [Finset.mem_erase, SimpleGraph.mem_neighborFinset]
  refine ⟨?_, ?_⟩
  · cases t with
    | zero =>
      rw [vtx_eq_getElem (by omega)]
      simp only [prd, ↓reduceIte]
      intro heq; exact ha0 (heq ▸ List.getElem_mem (by omega))
    | succ t' =>
      rw [vtx_eq_getElem (by omega), prd_eq_getElem (by omega) (by omega)]
      intro heq
      have := (List.nodup_iff_injective_getElem.1 hnd) (a₁ := ⟨t' + 2, by omega⟩)
        (a₂ := ⟨t', by omega⟩) heq
      simp at this
  · rw [vtx_eq_getElem (by omega), vtx_eq_getElem (by omega)]
    exact List.isChain_iff_getElem.1 hch t (by omega)

private lemma rtPre_take {a₀ x : V} {M M' : ℕ} {u : List V} (hu : u ∈ rtPre G a₀ x M)
    (hle : M' ≤ M) : u.take (M' + 1) ∈ rtPre G a₀ x M' := by
  obtain ⟨hh, hnd, hch, hlen, ha0⟩ := (mem_rtPre_iff G).1 hu
  rw [mem_rtPre_iff]
  refine ⟨?_, hnd.take, hch.take _, ?_, fun h => ha0 (List.mem_of_mem_take h)⟩
  · rw [List.head?_take, if_neg (by omega)]; exact hh
  · rw [List.length_take]; omega

private lemma mem_extSet_iff {a₀ x : V} {M j : ℕ} {u u' : List V}
    (hu : u ∈ rtPre G a₀ x M) :
    u' ∈ extSet G a₀ x u j ↔ u' ∈ rtPre G a₀ x (M + j) ∧ u'.take (M + 1) = u := by
  have hlen : u.length = M + 1 := ((mem_rtPre_iff G).1 hu).2.2.2.1
  unfold extSet
  rw [Finset.mem_filter, hlen, show M + 1 - 1 + j = M + j by omega]
  constructor
  · rintro ⟨hu', hpref⟩
    refine ⟨hu', ?_⟩
    obtain ⟨t, rfl⟩ := hpref
    rw [List.take_left' hlen]
  · rintro ⟨hu', htake⟩
    refine ⟨hu', ?_⟩
    rw [← htake]; exact List.take_prefix (M + 1) u'

private lemma extSet_zero {a₀ x : V} {M : ℕ} {u : List V} (hu : u ∈ rtPre G a₀ x M) :
    extSet G a₀ x u 0 = {u} := by
  ext u'
  rw [mem_extSet_iff G hu, add_zero, Finset.mem_singleton]
  constructor
  · rintro ⟨hu', htake⟩
    have hl : u'.length = M + 1 := ((mem_rtPre_iff G).1 hu').2.2.2.1
    rw [← htake, List.take_of_length_le (by omega)]
  · intro h
    rw [h]
    have hl : u.length = M + 1 := ((mem_rtPre_iff G).1 hu).2.2.2.1
    exact ⟨hu, List.take_of_length_le (by omega)⟩

private lemma sum_extSet_split {a₀ x : V} {M : ℕ} {u : List V} (hu : u ∈ rtPre G a₀ x M)
    (j₁ j₂ : ℕ) (f : List V → ℝ) :
    ∑ u' ∈ extSet G a₀ x u (j₁ + j₂), f u' =
      ∑ w ∈ extSet G a₀ x u j₁, ∑ u' ∈ extSet G a₀ x w j₂, f u' := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := extSet G a₀ x u (j₁ + j₂))
    (t := extSet G a₀ x u j₁) (g := fun u' => u'.take (M + j₁ + 1)) ?_]
  · refine Finset.sum_congr rfl fun w hw => ?_
    have hw_rt : w ∈ rtPre G a₀ x (M + j₁) := ((mem_extSet_iff G hu).1 hw).1
    have hw_take : w.take (M + 1) = u := ((mem_extSet_iff G hu).1 hw).2
    congr 1; ext u'
    rw [Finset.mem_filter, mem_extSet_iff G hu, mem_extSet_iff G hw_rt]
    have hadd : M + (j₁ + j₂) = M + j₁ + j₂ := by omega
    rw [hadd]
    constructor
    · rintro ⟨⟨hu', _⟩, hwt⟩; exact ⟨hu', hwt⟩
    · rintro ⟨hu', hwt⟩
      refine ⟨⟨hu', ?_⟩, hwt⟩
      rw [← hw_take, ← hwt, List.take_take, Nat.min_eq_left (by omega)]
  · intro u' hu'
    rw [mem_extSet_iff G hu] at hu' ⊢
    refine ⟨rtPre_take G hu'.1 (by omega), ?_⟩
    rw [List.take_take, Nat.min_eq_left (by omega), hu'.2]

private lemma getElem_eq_of_take_eq {α : Type*} {a b : List α} {n i : ℕ}
    (h : a.take n = b) (hlt : i < n) (hi : i < a.length) (hi' : i < b.length) :
    a[i]'hi = b[i]'hi' := by
  cases h; simp

private lemma card_extSet_one_le {d : ℕ} (hdeg : ∀ v, G.degree v ≤ d + 1) {a₀ x : V}
    (hadj : G.Adj a₀ x) {M : ℕ} {u : List V} (hu : u ∈ rtPre G a₀ x M) :
    (extSet G a₀ x u 1).card ≤ d := by
  have hlen : u.length = M + 1 := ((mem_rtPre_iff G).1 hu).2.2.2.1
  have hmaps : ∀ u' ∈ extSet G a₀ x u 1,
      u'.getLastD x ∈ kidsF G (prd a₀ u M) (vtx x u M) := by
    intro u' hu'
    rw [mem_extSet_iff G hu] at hu'
    have hlen' : u'.length = M + 2 := ((mem_rtPre_iff G).1 hu'.1).2.2.2.1
    have hlast : u'.getLastD x = vtx x u' (M + 1) := by
      rw [getLastD_eq_getElem_of_length x hlen', vtx_eq_getElem (by omega)]
    have hv_eq : vtx x u' M = vtx x u M := by
      rw [vtx_eq_getElem (by omega), vtx_eq_getElem (by omega)]
      exact getElem_eq_of_take_eq hu'.2 (by omega) (by omega) (by omega)
    have hp_eq : prd a₀ u' M = prd a₀ u M := by
      cases M with
      | zero => simp [prd]
      | succ M' =>
        rw [prd_eq_getElem (by omega) (by omega), prd_eq_getElem (by omega) (by omega)]
        exact getElem_eq_of_take_eq hu'.2 (by omega) (by omega) (by omega)
    rw [hlast, ← hv_eq, ← hp_eq]
    exact rtPre_next_mem_kidsF G hu'.1 (by omega)
  have hinj : Set.InjOn (fun u' : List V => u'.getLastD x) (extSet G a₀ x u 1 : Set (List V)) := by
    intro u₁ h1 u₂ h2 heq
    rw [Finset.mem_coe, mem_extSet_iff G hu] at h1 h2
    have hl1 : u₁.length = M + 2 := ((mem_rtPre_iff G).1 h1.1).2.2.2.1
    have hl2 : u₂.length = M + 2 := ((mem_rtPre_iff G).1 h2.1).2.2.2.1
    apply List.ext_getElem (by omega)
    intro i hi1 hi2
    by_cases hlt : i < M + 1
    · have e1 : u₁[i]'hi1 = u[i]'(by omega) := getElem_eq_of_take_eq h1.2 hlt hi1 (by omega)
      have e2 : u₂[i]'hi2 = u[i]'(by omega) := getElem_eq_of_take_eq h2.2 hlt hi2 (by omega)
      exact e1.trans e2.symm
    · have hi : i = M + 1 := by omega
      subst hi
      rw [← getLastD_eq_getElem_of_length x hl1, ← getLastD_eq_getElem_of_length x hl2]
      exact heq
  have hcard_le := Finset.card_le_card_of_injOn (fun u' : List V => u'.getLastD x) hmaps hinj
  have hkids_le : (kidsF G (prd a₀ u M) (vtx x u M)).card ≤ d := by
    unfold kidsF
    have hadj' : G.Adj (vtx x u M) (prd a₀ u M) := (rtPre_adj_prd_vtx G hadj hu le_rfl).symm
    rw [Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset G _ _).2 hadj'),
      SimpleGraph.card_neighborFinset_eq_degree]
    have := hdeg (vtx x u M); omega
  exact hcard_le.trans hkids_le

private lemma card_extSet_le {d : ℕ} (hdeg : ∀ v, G.degree v ≤ d + 1) {a₀ x : V}
    (hadj : G.Adj a₀ x) {M : ℕ} {u : List V} (hu : u ∈ rtPre G a₀ x M) (j : ℕ) :
    (extSet G a₀ x u j).card ≤ d ^ j := by
  induction j with
  | zero => rw [extSet_zero G hu]; simp
  | succ j ih =>
    have hsum : ((extSet G a₀ x u (j + 1)).card : ℝ) ≤ (d : ℝ) ^ (j + 1) := by
      have e := sum_extSet_split G hu j 1 (fun _ => (1 : ℝ))
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at e
      rw [e]
      calc ∑ w ∈ extSet G a₀ x u j, ((extSet G a₀ x w 1).card : ℝ)
          ≤ ∑ _w ∈ extSet G a₀ x u j, (d : ℝ) := Finset.sum_le_sum fun w hw => by
            exact_mod_cast card_extSet_one_le G hdeg hadj ((mem_extSet_iff G hu).1 hw).1
        _ = ((extSet G a₀ x u j).card : ℝ) * (d : ℝ) := by simp
        _ ≤ (d : ℝ) ^ j * (d : ℝ) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast ih) (Nat.cast_nonneg d)
        _ = (d : ℝ) ^ (j + 1) := by rw [pow_succ]
    exact_mod_cast hsum

private lemma card_rtPre_take_eq_le {d : ℕ} (hdeg : ∀ v, G.degree v ≤ d + 1) {a₀ x : V}
    (hadj : G.Adj a₀ x) (a j : ℕ) (hj : j ≤ a) (p : List V) :
    ((rtPre G a₀ x a).filter (fun u => u.take (a - j + 1) = p)).card ≤ d ^ j := by
  by_cases hne : ((rtPre G a₀ x a).filter (fun u => u.take (a - j + 1) = p)).Nonempty
  · obtain ⟨u₀, hu₀⟩ := hne
    rw [Finset.mem_filter] at hu₀
    have hp : p ∈ rtPre G a₀ x (a - j) := hu₀.2 ▸ rtPre_take G hu₀.1 (by omega)
    have hsub : (rtPre G a₀ x a).filter (fun u => u.take (a - j + 1) = p) ⊆
        extSet G a₀ x p j := by
      intro u hu
      rw [Finset.mem_filter] at hu
      rw [mem_extSet_iff G hp, show a - j + j = a by omega]
      exact hu
    exact (Finset.card_le_card hsub).trans (card_extSet_le G hdeg hadj hp j)
  · rw [Finset.not_nonempty_iff_eq_empty.1 hne, Finset.card_empty]
    exact Nat.zero_le _

private lemma slotStep_slot {d : ℕ} (sl : Walks.SlotLabel G d) {y u : V} (h : G.Adj y u) :
    slotStep G d sl y (sl.slot y u) = u := by
  have hex : ∃ u', G.Adj y u' ∧ sl.slot y u' = sl.slot y u := ⟨u, h, rfl⟩
  unfold slotStep
  rw [dif_pos hex]
  exact sl.inj (Classical.choose_spec hex).1 h (Classical.choose_spec hex).2

private lemma wlab_pword {d : ℕ} (sl : Walks.SlotLabel G d) :
    ∀ {γ : List V} {r : V}, γ.head? = some r → γ.IsChain G.Adj →
      wlab G d sl r (pword G d sl γ) = γ.getLastD r := by
  intro γ
  induction γ with
  | nil => intro _ h; simp at h
  | cons a t ih =>
    intro r hhd hch
    simp only [List.head?_cons, Option.some.injEq] at hhd
    subst hhd
    cases t with
    | nil => rfl
    | cons b t' =>
      obtain ⟨hab, ht⟩ := List.isChain_cons_cons.1 hch
      change wlab G d sl (slotStep G d sl a (sl.slot a b)) (pword G d sl (b :: t')) = _
      rw [slotStep_slot G sl hab, ih rfl ht]
      simp [List.getLast?_eq_some_getLast (List.cons_ne_nil b t')]

private lemma hbField_eq_zero_of_not_mem {d : ℕ} (sl : Walks.SlotLabel G d) (P : HBProv d)
    (lam : V → ℝ) (I : Finset V) (r : V) (a0 : ℝ) (wv : V → ℝ) (σ : V → Bool)
    {ζ : V} (hζ : ζ ∉ I) :
    hbField G d sl P lam I r a0 wv σ ζ = 0 := by
  unfold hbField
  refine Finset.sum_eq_zero fun z hz => ?_
  exfalso
  rw [Finset.mem_filter] at hz
  obtain ⟨hzfree, hwlab⟩ := hz
  unfold freeS at hzfree
  rw [Finset.mem_image] at hzfree
  obtain ⟨γ', hγ', rfl⟩ := hzfree
  rw [Finset.mem_filter] at hγ'
  have hγ'ip := hγ'.1
  unfold ipath at hγ'ip
  rw [Finset.mem_filter, Walks.mem_pfrom] at hγ'ip
  have hne : γ' ≠ [] := Walks.ne_nil_of_head hγ'ip.1.1
  have hlast_eq : wlab G d sl r (pword G d sl γ') = γ'.getLastD r :=
    wlab_pword G sl hγ'ip.1.1 hγ'ip.1.2.2
  have hmem : γ'.getLastD r ∈ I :=
    hγ'ip.2 _ (List.mem_of_getLast? ((Walks.getLastD_eq_iff hne).1 rfl))
  exact hζ (hwlab ▸ hlast_eq ▸ hmem)

private lemma fieldFin_eq_zero_of_not_mem {d K NB : ℕ} (sl : Walks.SlotLabel G d) (P : HBProv d)
    (lam : V → ℝ) (R : ℕ) (θ : RPar K NB) (a₀ x : V) (u : List V) (σ : V → Bool)
    {ζ : V} (hζ : ζ ∉ finInt G R θ a₀ x u) :
    fieldFin G d sl P lam R θ a₀ x u σ ζ = 0 := by
  unfold fieldFin
  rw [hbField_eq_zero_of_not_mem G sl P lam _ _ _ _ σ hζ, mul_zero]

end routes

/-! ## Section 4: Tree geometry of `bInt` and `finInt`, path lengths, and `O`-avoidance -/

section tree_geom

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

private lemma list_first_mem (S : Finset V) :
    ∀ {l : List V}, (∃ z ∈ l, z ∈ S) →
      ∃ A z B, l = A ++ z :: B ∧ z ∈ S ∧ ∀ w ∈ A, w ∉ S
  | [], ⟨_, hz, _⟩ => absurd hz (by simp)
  | b :: rest, h => by
    by_cases hb : b ∈ S
    · exact ⟨[], b, rest, rfl, hb, by simp⟩
    · obtain ⟨z, hz, hzS⟩ := h
      have hz' : z ∈ rest := by
        rcases List.mem_cons.1 hz with rfl | h1
        · exact absurd hzS hb
        · exact h1
      obtain ⟨A, z', B, h1, h2, h3⟩ := list_first_mem S ⟨z, hz', hzS⟩
      refine ⟨b :: A, z', B, by simp [h1], h2, ?_⟩
      intro w hw
      rcases List.mem_cons.1 hw with rfl | hw'
      · exact hb
      · exact h3 w hw'

private lemma mem_fwdPaths_iff {p v : V} {j : ℕ} {q : List V} :
    q ∈ SCLarge.fwdPaths G p v j ↔
      q.head? = some p ∧ q.Nodup ∧ q.IsChain G.Adj ∧ q.length = j + 2 ∧ q[1]? = some v := by
  unfold SCLarge.fwdPaths; rw [Finset.mem_filter, Walks.mem_pfrom]; tauto

private lemma fwdPaths_zero {p v : V} (hadj : G.Adj p v) : [p, v] ∈ SCLarge.fwdPaths G p v 0 := by
  rw [mem_fwdPaths_iff]
  exact ⟨rfl, List.nodup_cons.2 ⟨by simp [hadj.ne], List.nodup_singleton _⟩,
    List.isChain_cons_cons.2 ⟨hadj, List.isChain_singleton _⟩, rfl, rfl⟩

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
  refine ⟨?_, hnd.take, hch.take _, by rw [List.length_take]; omega, ?_⟩
  · cases q with
    | nil => simp at hh
    | cons a rest => simpa using hh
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
    congr 1; trans A[i]'(by omega); · congr 1; omega
    · simp [hA, hz]
  have hBrev_head : B.reverse.head? = some (q.getLastD p) := by
    rw [List.head?_reverse]
    have : B.getLast? = q.getLast? := by
      rw [← hqAB, List.getLast?_append_of_ne_nil _ hBne]
    rw [this, (Walks.getLastD_eq_iff hne).1 rfl]
  have hγ2_ch : (A ++ B.reverse).IsChain G.Adj := by
    rw [List.isChain_append]
    refine ⟨hch.take _,
      List.isChain_reverse.2 ((hch.drop _).imp fun _ _ h => h.symm),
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
    · cases i with
      | zero => omega
      | succ m => simpa [hA] using h1
  have hγ2 : A ++ B.reverse ∈ SCLarge.fwdPaths G p v j :=
    (mem_fwdPaths_iff G).2 ⟨hγ2_head, hγ2_nd, hγ2_ch, by simp [hAlen, hBlen]; omega, hγ2_idx1⟩
  have hlast1 : (q.take (i + 2)).getLastD p = q[i + 1]'(by omega) := by
    have hne1 : q.take (i + 2) ≠ [] := by intro he; have := congrArg List.length he; simp [hlen] at this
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
  obtain ⟨hh, _, _, hlen, _⟩ := (mem_fwdPaths_iff G).1 hq
  have hne : q ≠ [] := Walks.ne_nil_of_head hh
  intro hz
  rw [List.mem_iff_getElem] at hz
  obtain ⟨i, hi, hzi⟩ := hz
  by_cases hi0 : i = 0
  · subst hi0
    have hq0 : q[0]'hi = p := by
      cases q with
      | nil => exact absurd rfl hne
      | cons a rest => simp at hh; exact hh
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
        | cons a rest =>
          have := ((mem_fwdPaths_iff G).1 hq₁).1; simp at this; exact this
      exact fwdPaths_getLast_ne_head G hq₂ (by rw [← hqi, hq10])
    have hi_lt : i < j₁ + 1 := by
      by_contra hge
      have hieq : i = j₁ + 1 := by omega
      subst hieq
      have hlast1 : q₁.getLastD p = q₁[j₁ + 1]'hi := by
        rw [getLastD_eq_getElem hne₁]; congr 1; omega
      rw [hlast1, hqi] at hadj
      exact G.loopless.irrefl _ hadj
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
      have hnd₁ := ((mem_fwdPaths_iff G).1 hq₁).2.1
      have := (List.Nodup.getElem_inj_iff hnd₁).1 hqr; omega
    have hj2_eq : j₂ = i - 1 := by
      have h1 := ((mem_fwdPaths_iff G).1 hq₂).2.2.2.1
      have h2 := ((mem_fwdPaths_iff G).1 htake).2.2.2.1
      rw [hq2eq] at h1; omega
    have happ : q₂ ++ [q₁.getLastD p] ∈ SCLarge.fwdPaths G p v (j₂ + 1) :=
      fwdPaths_append G hq₂ hadj.symm hnotmem
    have happ_last : (q₂ ++ [q₁.getLastD p]).getLastD p = q₁.getLastD p := by simp
    exact hinj j₁ (by omega) (j₂ + 1) (by omega) q₁ hq₁ _ happ happ_last.symm
  · left
    have happ : q₁ ++ [q₂.getLastD p] ∈ SCLarge.fwdPaths G p v (j₁ + 1) :=
      fwdPaths_append G hq₁ hadj hmem
    have happ_last : (q₁ ++ [q₂.getLastD p]).getLastD p = q₂.getLastD p := by simp
    exact hinj j₂ (by omega) (j₁ + 1) (by omega) q₂ hq₂ _ happ happ_last.symm

private def IsTree (I : Finset V) (r : V) : Prop :=
  r ∈ I ∧
  (∀ y ∈ I, ∃ γ ∈ ipath G I r, γ.getLastD r = y) ∧
  (∀ γ ∈ ipath G I r, ∀ γ' ∈ ipath G I r, γ.getLastD r = γ'.getLastD r → γ = γ')

private lemma mem_ipath_iff {I : Finset V} {r : V} {γ : List V} :
    γ ∈ ipath G I r ↔ γ.head? = some r ∧ γ.Nodup ∧ γ.IsChain G.Adj ∧ ∀ y ∈ γ, y ∈ I := by
  unfold ipath; rw [Finset.mem_filter, Walks.mem_pfrom]; tauto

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
        have hm1_mem : γ[m + 1]'hi ∈ fwdSet G p v D := hsub _ (List.getElem_mem hi)
        simp only [fwdSet, mem_biUnion, mem_range, mem_image] at hm1_mem
        obtain ⟨j', hj'D, q', hq', hq'last⟩ := hm1_mem
        have hqm_last : (p :: γ.take (m + 1)).getLastD p = γ[m]'(by omega) := by
          have hne_m : p :: γ.take (m + 1) ≠ [] := List.cons_ne_nil _ _
          rw [getLastD_eq_getElem hne_m]
          have hlt : (γ.take (m + 1)).length = m + 1 := by rw [List.length_take]; omega
          simp [hlt, List.getElem_take]
        have hadj_m : G.Adj ((p :: γ.take (m + 1)).getLastD p) (q'.getLastD p) := by
          rw [hqm_last, hq'last]; exact List.isChain_iff_getElem.1 hch m hi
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
    obtain ⟨j, hjD, hq⟩ := hstep (γ.length - 1) (Nat.sub_lt (List.length_pos_of_ne_nil hne) Nat.one_pos)
    have htake_all : γ.take (γ.length - 1 + 1) = γ := by
      rw [Nat.sub_add_cancel (List.length_pos_of_ne_nil hne), List.take_length]
    rw [htake_all] at hq
    exact ⟨j, hjD, hq⟩
  refine ⟨⟨hv_mem, ?_, ?_⟩, hpath_eq⟩
  · intro y hy
    simp only [fwdSet, mem_biUnion, mem_range, mem_image] at hy
    obtain ⟨j, hjD, q, hq, hqlast⟩ := hy
    obtain ⟨hh, hnd, hch, hlen, h1⟩ := (mem_fwdPaths_iff G).1 hq
    rcases q with _ | ⟨a, _ | ⟨b, rest⟩⟩
    · simp at hlen
    · simp at hlen
    · simp only [List.head?_cons, Option.some.injEq] at hh
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at h1
      subst hh; subst h1
      refine ⟨b :: rest, (mem_ipath_iff G).2 ⟨rfl, hnd.of_cons, hch.tail, ?_⟩, ?_⟩
      · intro w hw
        rw [List.mem_iff_getElem] at hw
        obtain ⟨idx, hidx, rfl⟩ := hw
        have hidx_le : idx ≤ j := by simp only [List.length_cons] at hlen hidx; omega
        simp only [fwdSet, mem_biUnion, mem_range, mem_image]
        refine ⟨idx, by omega, (a :: b :: rest).take (idx + 2), fwdPaths_take G hq hidx_le, ?_⟩
        have hnet : (a :: b :: rest).take (idx + 2) ≠ [] := by simp
        rw [getLastD_eq_getElem hnet]
        have hlt : ((a :: b :: rest).take (idx + 2)).length = idx + 2 := by
          rw [List.length_take, hlen]; omega
        trans ((a :: b :: rest).take (idx + 2))[idx + 1]'(by omega)
        · congr 1; omega
        · rw [List.getElem_take]; rfl
      · rw [← hqlast, Walks.getLastD_eq_iff (List.cons_ne_nil b rest),
          ← List.getLast?_cons_of_ne_nil (x := a) (List.cons_ne_nil b rest),
          ← Walks.getLastD_eq_iff (List.cons_ne_nil a _)]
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
    have heq := hinj j (by omega) j' (by omega) (p :: γ) hq (p :: γ') hq' (by rw [hl1, hl2, hlast])
    exact (List.cons.inj heq).2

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
        have hwU := hsub w (by rw [hγeq]; exact List.mem_append_left _ hw)
        rcases mem_union.1 hwU with h1 | h2
        · exact h1
        · exact absurd h2 (hA_notT2 w hw)
      have hAne : A ≠ [] := by
        intro hAnil
        rw [hAnil, List.nil_append] at hγeq
        rw [hγeq] at hh
        simp only [List.head?_cons, Option.some.injEq] at hh
        subst hh
        exact Finset.disjoint_left.1 hdisj hT1.1 hzT2
      have hA_head : A.head? = some r₁ := by
        rwa [hγeq, List.head?_append_of_ne_nil _ hAne] at hh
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
          intro hCnil
          rw [hCnil, List.nil_append] at hzBeq
          have : z = u := (List.cons.inj hzBeq).1
          exact Finset.disjoint_left.1 hdisj (this ▸ huT1) hzT2
        have hchC := List.isChain_append.1 (hzBeq ▸ hch_split.2.1)
        have hClast_mem : C.getLastD z ∈ C :=
          List.mem_of_getLast? ((Walks.getLastD_eq_iff hCne).1 rfl)
        have hClast_adj : G.Adj (C.getLastD z) u :=
          hchC.2.2 (C.getLastD z) ((Walks.getLastD_eq_iff hCne).1 rfl) u (by simp)
        obtain ⟨hup2, _⟩ := hbridge u huT1 (C.getLastD z) (hC_T2 _ hClast_mem) hClast_adj.symm
        have hu_in_zB : u ∈ z :: B := by rw [hzBeq]; exact List.mem_append_right _ List.mem_cons_self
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
  have hseg_nd : seg.Nodup := hnd.drop.take
  have hseg_ch : seg.IsChain G.Adj := (hch.drop t₀).take (len + 1)
  rw [mem_fwdPaths_iff]
  refine ⟨rfl, List.nodup_cons.2 ⟨hp_not_seg, hseg_nd⟩, ?_, by simp [hseglen],
    by rw [List.getElem?_cons_succ, ← List.head?_eq_getElem?]; exact hseg_head⟩
  rcases seg with _ | ⟨b, rest⟩
  · simp at hseglen
  · simp only [List.head?_cons, Option.some.injEq] at hseg_head
    rw [List.isChain_cons_cons]
    exact ⟨hseg_head ▸ rtPre_adj_prd_vtx G hadj0 hu (by omega), hseg_ch⟩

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
    have hr_len : r.length = (m - l') + 2 := by
      simp [hr_def, List.length_drop, hqlen]; omega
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
      (mem_fwdPaths_iff G).2 ⟨hr_head, hnd.drop, hch.drop l', hr_len, hr_idx1⟩
    have hr_last : r.getLastD p_end = q.getLastD p' := by
      have hne_r : r ≠ [] := Walks.ne_nil_of_head hr_head
      have hne_q : q ≠ [] := Walks.ne_nil_of_head ((mem_fwdPaths_iff G).1 hq).1
      rw [getLastD_eq_getElem hne_r, getLastD_eq_getElem hne_q]
      trans r[m - l' + 1]'(by omega)
      · congr 1; omega
      · simp only [hr_def, List.getElem_drop]; congr 1; omega
    simp only [fwdSet, mem_biUnion, mem_range, mem_image]
    exact ⟨m - l', by omega, r, hr_mem, hr_last⟩

/-- Structural invariant of `retInt G R θ a₀ x u m` for `0 < m ≤ nBat R θ`. -/
private def RetInv {K NB : ℕ} (R : ℕ) (θ : RPar K NB) (a₀ x : V) (u : List V) (m : ℕ) : Prop :=
  0 < m →
    IsTree G (retInt G R θ a₀ x u m) x ∧
    (∀ γ ∈ ipath G (retInt G R θ a₀ x u m) x, γ.length ≤ batEnd R θ m + 3 * R) ∧
    (∀ s < batEnd R θ m, vtx x u s ∈ retInt G R θ a₀ x u m) ∧
    vtx x u (batEnd R θ m) ∉ retInt G R θ a₀ x u m ∧
    (∀ y ∈ retInt G R θ a₀ x u m,
      G.Adj (vtx x u (batEnd R θ m)) y → y = prd a₀ u (batEnd R θ m))

/-- Gluing `retInt m` with a forward tree `F = fwdSet (prd (batEnd m)) (vtx (batEnd m)) D`
under `RetInv m` and `chkFwd` at `batEnd m`. -/
private lemma glue_retInt_fwdSet {d : ℕ} {c0 : ℝ} {K R : ℕ} (hc0 : 0 < c0) (hR : 1 ≤ R)
    {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R)
    {O : Finset V} {a₀ x : V} (hadj0 : G.Adj a₀ x)
    {M m D : ℕ} (hm : m ≤ nBat R θ) (hM : batEnd R θ m ≤ M)
    (hD1 : 1 ≤ D) (hD3 : D ≤ 3 * R)
    {u : List V} (hu : u ∈ rtPre G a₀ x M)
    (hRet : RetInv G R θ a₀ x u m)
    (hfwd : chkFwd G d O (insert a₀ (retInt G R θ a₀ x u m))
      (prd a₀ u (batEnd R θ m)) (vtx x u (batEnd R θ m)) (3 * R)) :
    let F := fwdSet G (prd a₀ u (batEnd R θ m)) (vtx x u (batEnd R θ m)) D
    IsTree G (retInt G R θ a₀ x u m ∪ F) x ∧
    Disjoint (retInt G R θ a₀ x u m) F ∧
    (∀ γ ∈ ipath G (retInt G R θ a₀ x u m ∪ F) x, γ.length ≤ batEnd R θ m + 3 * R) ∧
    (∀ γ ∈ ipath G (retInt G R θ a₀ x u m ∪ F) x,
      γ ∈ ipath G (retInt G R θ a₀ x u m) x ∨
      ∃ γ₂ ∈ ipath G F (vtx x u (batEnd R θ m)), γ = u.take (batEnd R θ m) ++ γ₂) := by
  dsimp only
  set t := batEnd R θ m with htdef
  set p := prd a₀ u t with hpdef
  set v := vtx x u t with hvdef
  set F := fwdSet G p v D with hFdef
  have hadj_m : G.Adj p v := rtPre_adj_prd_vtx G hadj0 hu hM
  have hF_tree := isTree_fwdSet G hadj_m hD1 hD3 hfwd.2.1
  have hF_len : ∀ γ₂ ∈ ipath G F v, γ₂.length ≤ D := fun γ₂ hγ₂ => by
    obtain ⟨j, hjD, hq⟩ := hF_tree.2 γ₂ hγ₂
    have hqlen := ((mem_fwdPaths_iff G).1 hq).2.2.2.1
    simp at hqlen; omega
  cases m with
  | zero =>
    have ht0 : t = 0 := batEnd_zero hc0 hR hθ
    have hret0 : retInt G R θ a₀ x u 0 = ∅ := by simp [retInt]
    have hv0 : v = x := by
      rw [hvdef, ht0]; exact vtx_zero_eq ((mem_rtPre_iff G).1 hu).1
    have hU : retInt G R θ a₀ x u 0 ∪ F = F := by rw [hret0, empty_union]
    rw [hU]
    refine ⟨hv0 ▸ hF_tree.1, by rw [hret0]; exact Finset.disjoint_empty_left F, ?_, ?_⟩
    · intro γ hγ
      have hlen := hF_len γ (hv0.symm ▸ hγ)
      omega
    · intro γ hγ
      right
      refine ⟨γ, hv0.symm ▸ hγ, ?_⟩
      simp [ht0]
  | succ m' =>
    obtain ⟨hRetTree, hRetLen, hRetVtx, hRetNotV, hRetAdj⟩ := hRet (Nat.succ_pos m')
    have ht_pos : 0 < t := by
      have h0lt : 0 < nBat R θ := by omega
      have hlen1 := (batAt_bounds hc0 hR hθ h0lt).1
      have h1 : batEnd R θ 1 ≤ batEnd R θ (m' + 1) := batEnd_mono hc0 hR hθ (by omega) hm
      rw [batEnd_succ hc0 hR hθ h0lt] at h1
      omega
    have hulen : u.length = M + 1 := ((mem_rtPre_iff G).1 hu).2.2.2.1
    have hp_ret : p ∈ retInt G R θ a₀ x u (m' + 1) := by
      have hpv : p = vtx x u (t - 1) := by
        rw [hpdef, prd_eq_getElem ht_pos (by omega), vtx_eq_getElem (by omega)]
      exact hpv ▸ hRetVtx (t - 1) (by omega)
    have hdisj : Disjoint (retInt G R θ a₀ x u (m' + 1)) F := by
      rw [Finset.disjoint_left]
      intro y hyR hyF
      simp only [hFdef, fwdSet, mem_biUnion, mem_range, mem_image] at hyF
      obtain ⟨j, hj, q, hq, hqlast⟩ := hyF
      cases j with
      | zero =>
        obtain ⟨hh, _, _, hlen, h1⟩ := (mem_fwdPaths_iff G).1 hq
        have hy_eq : y = v := by
          rcases q with _ | ⟨a, _ | ⟨b, rest⟩⟩
          · simp at hlen
          · simp at hlen
          · simp at hh h1 hlen; subst hh; subst h1; simpa [hlen] using hqlast.symm
        exact hRetNotV (by rw [← htdef, ← hvdef, ← hy_eq]; exact hyR)
      | succ j' =>
        have hnot := (hfwd.2.2 (j' + 1) (by omega) (by omega) q hq).2.1
        rw [hqlast] at hnot
        exact hnot (mem_insert_of_mem hyR)
    have hbridge : ∀ y₁ ∈ retInt G R θ a₀ x u (m' + 1), ∀ y₂ ∈ F, G.Adj y₁ y₂ → y₁ = p ∧ y₂ = v := by
      intro y₁ hy₁ y₂ hy₂ hadj12
      simp only [hFdef, fwdSet, mem_biUnion, mem_range, mem_image] at hy₂
      obtain ⟨j, hj, q, hq, hqlast⟩ := hy₂
      cases j with
      | zero =>
        obtain ⟨hh, _, _, hlen, h1⟩ := (mem_fwdPaths_iff G).1 hq
        have hy2eq : y₂ = v := by
          rcases q with _ | ⟨a, _ | ⟨b, rest⟩⟩
          · simp at hlen
          · simp at hlen
          · simp at hh h1 hlen; subst hh; subst h1; simpa [hlen] using hqlast.symm
        exact ⟨hRetAdj y₁ hy₁ (by rw [← htdef, ← hvdef, ← hy2eq]; exact hadj12.symm), hy2eq⟩
      | succ j' =>
        exfalso
        have hno := (hfwd.2.2 (j' + 1) (by omega) (by omega) q hq).2.2 y₁ (mem_insert_of_mem hy₁)
        exact hno (hqlast.symm ▸ hadj12.symm)
    have hglue := isTree_glue G hRetTree hF_tree.1 hdisj hp_ret hadj_m hbridge
    have hutake_ip : u.take t ∈ ipath G (retInt G R θ a₀ x u (m' + 1)) x := by
      obtain ⟨hh, hnd, hch, _, _⟩ := (mem_rtPre_iff G).1 hu
      rw [mem_ipath_iff]
      refine ⟨by rw [List.head?_take, if_neg (by omega)]; exact hh, hnd.take, hch.take _, ?_⟩
      intro y hy
      rw [List.mem_iff_getElem] at hy
      obtain ⟨idx, hidx, rfl⟩ := hy
      rw [List.length_take] at hidx
      rw [List.getElem_take, ← vtx_eq_getElem (x := x) (by omega)]
      exact hRetVtx idx (by omega)
    have hutake_last : (u.take t).getLastD x = p := by
      have hne : u.take t ≠ [] := by
        intro h; have := congrArg List.length h
        rw [List.length_take_of_le (by omega), List.length_nil] at this; omega
      rw [getLastD_eq_getElem hne]
      have hlt : (u.take t).length = t := List.length_take_of_le (by omega)
      trans (u.take t)[t - 1]'(by omega)
      · congr 1; omega
      · rw [List.getElem_take, ← prd_eq_getElem ht_pos (by omega)]
    have hclass : ∀ γ ∈ ipath G (retInt G R θ a₀ x u (m' + 1) ∪ F) x,
        γ ∈ ipath G (retInt G R θ a₀ x u (m' + 1)) x ∨
        ∃ γ₂ ∈ ipath G F v, γ = u.take t ++ γ₂ := by
      intro γ hγ
      rcases hglue.2 γ hγ with h1 | ⟨γ₁, γ₂, hγeq, h1, hl1, h2⟩
      · exact Or.inl h1
      · right
        have hγ1_eq : γ₁ = u.take t := hRetTree.2.2 γ₁ h1 (u.take t) hutake_ip (hl1.trans hutake_last.symm)
        exact ⟨γ₂, h2, hγ1_eq ▸ hγeq⟩
    refine ⟨hglue.1, hdisj, ?_, hclass⟩
    intro γ hγ
    rcases hclass γ hγ with h1 | ⟨γ₂, h2, rfl⟩
    · exact hRetLen γ h1
    · rw [List.length_append, List.length_take_of_le (by omega)]
      have := hF_len γ₂ h2; omega

/-- Unified tree induction on `retInt G R θ a₀ x u m` for every `m ≤ nBat R θ` under `okBef`. -/
private lemma retInt_tree_ind {d : ℕ} {c0 : ℝ} {K R : ℕ} (hc0 : 0 < c0) (hR : 1 ≤ R)
    {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R)
    {O : Finset V} {W : V → ℝ} {a₀ x : V} (hadj0 : G.Adj a₀ x)
    {M : ℕ} {u : List V} (hu : u ∈ rtPre G a₀ x M) :
    ∀ m ≤ nBat R θ, batEnd R θ m ≤ M → okBef G d c0 W O R θ a₀ x u m →
      RetInv G R θ a₀ x u m := by
  intro m
  induction m with
  | zero => intro _ _ _ h; exact absurd h (Nat.lt_irrefl 0)
  | succ m ih =>
    intro hm1 hM1 hok _
    have hmlt : m < nBat R θ := by omega
    have hbm := batAt_bounds hc0 hR hθ hmlt
    have hsucc : batEnd R θ (m + 1) = (batAt R θ m).start + (batAt R θ m).len :=
      batEnd_succ hc0 hR hθ hmlt
    have hlt_eq : batEnd R θ m = (batAt R θ m).start := batEnd_lt R θ hmlt
    have hMm : batEnd R θ m ≤ M := by omega
    have hokm : okBef G d c0 W O R θ a₀ x u m := fun k' hk' => hok k' (by omega)
    have hchkm := (hok m (Nat.lt_succ_self m)).2.2
    have hRetm : RetInv G R θ a₀ x u m := ih (by omega) hMm hokm
    set tm := (batAt R θ m).start with htm
    set lm := (batAt R θ m).len with hlm
    set Tm := (batAt R θ m).dep with hTm
    set pm := prd a₀ u tm with hpm
    set vm := vtx x u tm with hvm
    set p_end := prd a₀ u (tm + lm) with hpend_def
    set v_end := vtx x u (tm + lm) with hvend_def
    set Fm := fwdSet G pm vm Tm with hFm
    set Dm := fwdSet G p_end v_end (Tm - lm) with hDm
    set Retm := retInt G R θ a₀ x u m with hRetm_def
    have hglue := glue_retInt_fwdSet G hc0 hR hθ hadj0 (by omega : m ≤ nBat R θ) hMm
      (by omega : 1 ≤ Tm) hbm.2.2.2 hu hRetm (by simpa [hlt_eq, tm, pm, vm, Retm] using hchkm)
    have hBm_eq : bInt G R θ a₀ x u m = Retm ∪ Fm := rfl
    have hBm_tree : IsTree G (bInt G R θ a₀ x u m) x := by
      rw [hBm_eq]; simpa [Retm, Fm, hlt_eq] using hglue.1
    have hBm_len : ∀ γ ∈ ipath G (bInt G R θ a₀ x u m) x, γ.length ≤ tm + 3 * R := by
      intro γ hγ; rw [← hlt_eq]; exact hglue.2.2.1 γ (by simpa [hBm_eq, Retm, Fm, hlt_eq] using hγ)
    have hpm_inc : pm ∈ insert a₀ Retm := by
      cases m with
      | zero =>
        have hs0 : tm = 0 := by rw [← hlt_eq]; exact batEnd_zero hc0 hR hθ
        simp [hpm, hs0, prd]
      | succ m' =>
        have hpos_tm : 0 < tm := by
          have h0lt : 0 < nBat R θ := by omega
          have hlen1 := (batAt_bounds hc0 hR hθ h0lt).1
          have h1 : batEnd R θ 1 ≤ batEnd R θ (m' + 1) := batEnd_mono hc0 hR hθ (by omega) (by omega)
          rw [batEnd_succ hc0 hR hθ h0lt, hlt_eq] at h1; omega
        have hulen : u.length = M + 1 := ((mem_rtPre_iff G).1 hu).2.2.2.1
        have hpm_vtx : pm = vtx x u (tm - 1) := by
          rw [hpm, prd_eq_getElem hpos_tm (by omega), vtx_eq_getElem (by omega)]
        exact mem_insert_of_mem (hpm_vtx ▸ (hRetm (Nat.succ_pos m')).2.2.1 (tm - 1) (by omega))
    set α := pm :: (u.drop tm).take (lm + 1) with hα_def
    have hα : α ∈ SCLarge.fwdPaths G pm vm lm := spine_mem_fwdPaths G hadj0 hu (by omega)
    have hulen : u.length = M + 1 := ((mem_rtPre_iff G).1 hu).2.2.2.1
    have hpend_eq : p_end = α[lm]'(by have := ((mem_fwdPaths_iff G).1 hα).2.2.2.1; omega) := by
      have hpos : 0 < tm + lm := by omega
      rw [hpend_def, prd_eq_getElem hpos (by omega)]
      have hlpos : 1 ≤ lm := hbm.1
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
      rw [hlast, hrlast] at hnot
      exact hnot (mem_insert_of_mem hyR)
    have hRetm1_eq : retInt G R θ a₀ x u (m + 1) = bInt G R θ a₀ x u m \ Dm := by
      have hstep : retInt G R θ a₀ x u (m + 1) = Retm ∪ (Fm \ Dm) := by
        unfold retInt
        rw [Finset.range_add_one, Finset.biUnion_insert, Finset.union_comm]; rfl
      rw [hstep, bInt]
      ext y; simp only [mem_union, mem_sdiff]
      constructor
      · rintro (hyR | ⟨hyF, hyD⟩)
        · exact ⟨Or.inl hyR, fun h => Finset.disjoint_left.1 hDm_disj_Retm h hyR⟩
        · exact ⟨Or.inr hyF, hyD⟩
      · rintro ⟨hyR | hyF, hyD⟩
        · exact Or.inl hyR
        · exact Or.inr ⟨hyF, hyD⟩
    have hadj_m : G.Adj pm vm := rtPre_adj_prd_vtx G hadj0 hu (by omega)
    have hFm_tree := isTree_fwdSet G hadj_m (by omega) hbm.2.2.2 hchkm.2.1
    have hx_not_Dm : x ∉ Dm := by
      cases m with
      | zero =>
        have hs0 : tm = 0 := by rw [← hlt_eq]; exact batEnd_zero hc0 hR hθ
        have hv0 : vm = x := by rw [hvm, hs0]; exact vtx_zero_eq ((mem_rtPre_iff G).1 hu).1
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
        have hxR : x ∈ Retm := (hRetm (Nat.succ_pos m')).1.1
        exact fun hxD => Finset.disjoint_left.1 hDm_disj_Retm hxD hxR
    have hRetm1_tree : IsTree G (retInt G R θ a₀ x u (m + 1)) x := by
      rw [hRetm1_eq]
      refine isTree_prune G hBm_tree Finset.sdiff_subset (mem_sdiff.2 ⟨hBm_tree.1, hx_not_Dm⟩) ?_
      intro γ hγ hlast_mem w hw
      have hsub_Bm := ((mem_ipath_iff G).1 hγ).2.2.2 w hw
      refine mem_sdiff.2 ⟨hsub_Bm, fun hwD => ?_⟩
      have hlast_notD : γ.getLastD x ∉ Dm := (mem_sdiff.1 hlast_mem).2
      have hcl := hglue.2.2.2 γ (by simpa [hBm_eq, Retm, Fm, hlt_eq] using hγ)
      rcases hcl with h1 | ⟨γ₂, hγ2, hγeq⟩
      · exact Finset.disjoint_left.1 hDm_disj_Retm hwD (((mem_ipath_iff G).1 h1).2.2.2 w hw)
      · have hγ2' : γ₂ ∈ ipath G Fm vm := by simpa [Fm, vm, pm, hlt_eq] using hγ2
        have hw2 : w ∈ γ₂ := by
          rw [hγeq] at hw
          rcases List.mem_append.1 hw with hw1 | hw2
          · exfalso
            rw [List.mem_iff_getElem] at hw1
            obtain ⟨idx, hidx, rfl⟩ := hw1
            rw [List.length_take] at hidx
            rw [List.getElem_take, ← vtx_eq_getElem (x := x) (by omega)] at hwD
            have hmpos : 0 < m := by
              cases m with
              | zero => rw [batEnd_zero hc0 hR hθ] at hidx; omega
              | succ m' => exact Nat.succ_pos m'
            exact Finset.disjoint_left.1 hDm_disj_Retm hwD
              ((hRetm hmpos).2.2.1 idx (by omega))
          · exact hw2
        obtain ⟨j₂, hj2T, hq2⟩ := hFm_tree.2 γ₂ hγ2'
        have hγ2_ne : γ₂ ≠ [] := Walks.ne_nil_of_head ((mem_ipath_iff G).1 hγ2').1
        have hlast_eq : (pm :: γ₂).getLastD pm = γ.getLastD x := by
          have hne_γ : γ ≠ [] := Walks.ne_nil_of_head ((mem_ipath_iff G).1 hγ).1
          rw [Walks.getLastD_eq_iff (List.cons_ne_nil _ _), List.getLast?_cons_of_ne_nil hγ2_ne,
            ← List.getLast?_append_of_ne_nil (u.take (batEnd R θ m)) hγ2_ne, ← hγeq,
            ← Walks.getLastD_eq_iff hne_γ]
        rw [List.mem_iff_getElem] at hw2
        obtain ⟨idx, hidx, rfl⟩ := hw2
        have hq2len : (pm :: γ₂).length = j₂ + 2 := ((mem_fwdPaths_iff G).1 hq2).2.2.2.1
        have hpre_q : (pm :: γ₂).take (idx + 2) ∈ SCLarge.fwdPaths G pm vm idx :=
          fwdPaths_take G hq2 (by simp at hq2len; omega)
        have hpre_last : ((pm :: γ₂).take (idx + 2)).getLastD pm = γ₂[idx]'hidx := by
          have hnet : (pm :: γ₂).take (idx + 2) ≠ [] := by simp
          rw [getLastD_eq_getElem hnet]
          have hlt : ((pm :: γ₂).take (idx + 2)).length = idx + 2 := by
            rw [List.length_take]; simp; omega
          trans ((pm :: γ₂).take (idx + 2))[idx + 1]'(by omega)
          · congr 1; omega
          · rw [List.getElem_take]; rfl
        have hα_pre_w : α <+: (pm :: γ₂).take (idx + 2) :=
          (mem_dropSub_iff G hchkm hpm_inc hbm.1 (by omega) hbm.2.2.2 hα
            hpend_eq hvend_eq (by simp at hq2len; omega) hpre_q).1 (hpre_last.symm ▸ hwD)
        have hα_pre_end : α <+: pm :: γ₂ := hα_pre_w.trans (List.take_prefix _ _)
        have hend_D : (pm :: γ₂).getLastD pm ∈ Dm :=
          (mem_dropSub_iff G hchkm hpm_inc hbm.1 (by omega) hbm.2.2.2 hα
            hpend_eq hvend_eq hj2T hq2).2 hα_pre_end
        exact hlast_notD (hlast_eq ▸ hend_D)
    have hRetm1_len : ∀ γ ∈ ipath G (retInt G R θ a₀ x u (m + 1)) x,
        γ.length ≤ batEnd R θ (m + 1) + 3 * R := by
      intro γ hγ
      have h1 := (mem_ipath_iff G).1 hγ
      have hγB : γ ∈ ipath G (bInt G R θ a₀ x u m) x :=
        (mem_ipath_iff G).2 ⟨h1.1, h1.2.1, h1.2.2.1, fun w hw => by
          have := h1.2.2.2 w hw; rw [hRetm1_eq] at this; exact (mem_sdiff.1 this).1⟩
      have := hBm_len γ hγB; omega
    have hRetm1_vtx : ∀ s < batEnd R θ (m + 1), vtx x u s ∈ retInt G R θ a₀ x u (m + 1) := by
      intro s hs
      rw [hsucc] at hs
      by_cases hsm : s < tm
      · have hmpos : 0 < m := by
          cases m with
          | zero => rw [← hlt_eq, batEnd_zero hc0 hR hθ] at hsm; omega
          | succ m' => exact Nat.succ_pos m'
        have hmem := (hRetm hmpos).2.2.1 s (by omega)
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
          have hlt : (α.take (s - tm + 2)).length = s - tm + 2 := by
            rw [List.length_take, hαlen]; omega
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
        rw [hRetm1_eq]
        exact mem_sdiff.2 ⟨mem_union_right _ hmemF, hnotD⟩
    have hv_end_in_Dm : v_end ∈ Dm := by
      have hαlast : α.getLastD pm = v_end := by
        have hαne := Walks.ne_nil_of_head ((mem_fwdPaths_iff G).1 hα).1
        have hαlen := ((mem_fwdPaths_iff G).1 hα).2.2.2.1
        rw [getLastD_eq_getElem hαne, hvend_eq]; congr 1; omega
      rw [← hαlast]
      exact (mem_dropSub_iff G hchkm hpm_inc hbm.1 (by omega) hbm.2.2.2 hα
        hpend_eq hvend_eq (by omega) hα).2 (List.prefix_refl α)
    have hRetm1_not_vend : vtx x u (batEnd R θ (m + 1)) ∉ retInt G R θ a₀ x u (m + 1) := by
      rw [hsucc, hRetm1_eq, mem_sdiff]
      exact fun h => h.2 hv_end_in_Dm
    have hRetm1_adj : ∀ y ∈ retInt G R θ a₀ x u (m + 1),
        G.Adj (vtx x u (batEnd R θ (m + 1))) y → y = prd a₀ u (batEnd R θ (m + 1)) := by
      intro y hy hadj_y
      rw [hsucc] at hadj_y ⊢
      rw [hRetm1_eq, mem_sdiff, bInt, mem_union] at hy
      have hαlast : α.getLastD pm = v_end := by
        have hαne := Walks.ne_nil_of_head ((mem_fwdPaths_iff G).1 hα).1
        have hαlen := ((mem_fwdPaths_iff G).1 hα).2.2.2.1
        rw [getLastD_eq_getElem hαne, hvend_eq]; congr 1; omega
      rcases hy.1 with hyR | hyF
      · exfalso
        have hno := (hchkm.2.2 lm hbm.1 (by omega) α hα).2.2 y (mem_insert_of_mem hyR)
        exact hno (hαlast.symm ▸ hadj_y)
      · simp only [fwdSet, mem_biUnion, mem_range, mem_image] at hyF
        obtain ⟨jy, hjyT, qy, hqy, hqylast⟩ := hyF
        rcases fwdSet_adj_classify G hbm.2.2.2 hchkm.2.1 (by omega) hjyT hα hqy
          (by rw [hαlast, hqylast]; exact hadj_y) with hcase | hcase
        · exfalso
          have hyD : y ∈ Dm := by
            rw [← hqylast, mem_dropSub_iff G hchkm hpm_inc hbm.1 (by omega) hbm.2.2.2 hα
              hpend_eq hvend_eq hjyT hqy]
            exact ⟨[qy.getLastD pm], hcase.symm⟩
          exact hy.2 hyD
        · have hqylen := ((mem_fwdPaths_iff G).1 hqy).2.2.2.1
          have hαlen := ((mem_fwdPaths_iff G).1 hα).2.2.2.1
          have hlen_c := congrArg List.length hcase
          simp [hqylen, hαlen] at hlen_c
          have hqyne := Walks.ne_nil_of_head ((mem_fwdPaths_iff G).1 hqy).1
          have hqy_eq : qy = α.take (lm + 1) := by
            have := congrArg List.dropLast hcase
            rw [List.dropLast_concat, List.dropLast_eq_take, hαlen] at this
            exact this.symm
          rw [← hqylast, getLastD_eq_getElem hqyne, ← hpend_def, hpend_eq]
          trans qy[lm]'(by omega)
          · congr 1; omega
          · simp only [hqy_eq, List.getElem_take]
    exact ⟨hRetm1_tree, hRetm1_len, hRetm1_vtx, hRetm1_not_vend, hRetm1_adj⟩

/-- Batch tree properties for a live batch `k < nBat R θ`: `bInt` is a tree rooted at `x`,
contains `u`, every path from `x` in `bInt` has length `≤ st + 3R`, and every non-`x` vertex
in `bInt` avoids `O`. -/
private lemma bInt_props {d : ℕ} {c0 : ℝ} {K R : ℕ} (hc0 : 0 < c0) (hR : 1 ≤ R)
    {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R)
    {O : Finset V} {W : V → ℝ} {a₀ x : V} (hadj0 : G.Adj a₀ x)
    {k : ℕ} (hk : k < nBat R θ) {u : List V} (hu : u ∈ rtPre G a₀ x (batAt R θ k).start)
    (hlive : liveAt G d c0 W O R θ a₀ x u k) :
    IsTree G (bInt G R θ a₀ x u k) x ∧
    u ∈ ipath G (bInt G R θ a₀ x u k) x ∧
    (∀ γ ∈ ipath G (bInt G R θ a₀ x u k) x, γ.length ≤ (batAt R θ k).start + 3 * R) ∧
    (∀ y ∈ bInt G R θ a₀ x u k, y ≠ x → y ∉ O) := by
  have hlt_eq : batEnd R θ k = (batAt R θ k).start := batEnd_lt R θ hk
  have hbk := batAt_bounds hc0 hR hθ hk
  have hok : okBef G d c0 W O R θ a₀ x u k := fun k' hk' => hlive k' (le_of_lt hk')
  have hRet := retInt_tree_ind G hc0 hR hθ hadj0 hu k (le_of_lt hk) hlt_eq.le hok
  have hchkk := (hlive k le_rfl).2.2
  have hglue := glue_retInt_fwdSet G hc0 hR hθ hadj0 (le_of_lt hk) hlt_eq.le
    (by omega) hbk.2.2.2 hu hRet (hlt_eq.symm ▸ hchkk)
  have hbInt_tree : IsTree G (bInt G R θ a₀ x u k) x := by
    unfold bInt; simpa [hlt_eq] using hglue.1
  have hbInt_len : ∀ γ ∈ ipath G (bInt G R θ a₀ x u k) x, γ.length ≤ (batAt R θ k).start + 3 * R := by
    intro γ hγ; rw [← hlt_eq]; exact hglue.2.2.1 γ (by unfold bInt at hγ; simpa [hlt_eq] using hγ)
  have hu_ip : u ∈ ipath G (bInt G R θ a₀ x u k) x := by
    obtain ⟨hh, hnd, hch, hlen, _⟩ := (mem_rtPre_iff G).1 hu
    rw [mem_ipath_iff]
    refine ⟨hh, hnd, hch, fun y hy => ?_⟩
    rw [List.mem_iff_getElem] at hy
    obtain ⟨idx, hidx, rfl⟩ := hy
    rw [← vtx_eq_getElem (x := x) hidx]
    by_cases hlast : idx = (batAt R θ k).start
    · rw [hlast]; unfold bInt; apply mem_union_right
      simp only [fwdSet, mem_biUnion, mem_range, mem_image]
      exact ⟨0, by omega, [prd a₀ u (batAt R θ k).start, vtx x u (batAt R θ k).start],
        fwdPaths_zero G (rtPre_adj_prd_vtx G hadj0 hu le_rfl), rfl⟩
    · have hidx_lt : idx < batEnd R θ k := by omega
      have hkpos : 0 < k := by
        cases k with
        | zero => rw [batEnd_zero hc0 hR hθ] at hidx_lt; omega
        | succ k' => exact Nat.succ_pos k'
      unfold bInt; exact mem_union_left _ ((hRet hkpos).2.2.1 idx hidx_lt)
  have havoid : ∀ y ∈ bInt G R θ a₀ x u k, y ≠ x → y ∉ O := by
    intro y hy hyx
    have hsome : ∃ k' ≤ k, y ∈ fwdSet G (prd a₀ u (batAt R θ k').start)
        (vtx x u (batAt R θ k').start) (batAt R θ k').dep := by
      unfold bInt at hy
      rcases mem_union.1 hy with hyR | hyF
      · unfold retInt at hyR
        rw [Finset.mem_biUnion] at hyR
        obtain ⟨k', hk', hy'⟩ := hyR
        rw [Finset.mem_range] at hk'
        exact ⟨k', by omega, (mem_sdiff.1 hy').1⟩
      · exact ⟨k, le_rfl, hyF⟩
    obtain ⟨k', hk'k, hyF⟩ := hsome
    have hk'n : k' < nBat R θ := by omega
    have hbk' := batAt_bounds hc0 hR hθ hk'n
    have hchk' := hlive k' hk'k
    simp only [fwdSet, mem_biUnion, mem_range, mem_image] at hyF
    obtain ⟨j, hjD, q, hq, hqlast⟩ := hyF
    cases j with
    | zero =>
      obtain ⟨hh, _, _, hlen, h1⟩ := (mem_fwdPaths_iff G).1 hq
      have hy_eq : y = vtx x u (batAt R θ k').start := by
        rcases q with _ | ⟨a, _ | ⟨b, rest⟩⟩
        · simp at hlen
        · simp at hlen
        · simp at hh h1 hlen; subst hh; subst h1; simpa [hlen] using hqlast.symm
      rw [hy_eq] at hyx ⊢
      have hst_le : (batAt R θ k').start ≤ (batAt R θ k).start := by
        rw [← batEnd_lt R θ hk'n, ← batEnd_lt R θ hk]
        exact batEnd_mono hc0 hR hθ hk'k (le_of_lt hk)
      have hulen : u.length = (batAt R θ k).start + 1 := ((mem_rtPre_iff G).1 hu).2.2.2.1
      have hst_pos : 1 ≤ (batAt R θ k').start := by
        by_contra h0
        have hs0 : (batAt R θ k').start = 0 := by omega
        rw [hs0, vtx_zero_eq ((mem_rtPre_iff G).1 hu).1] at hyx
        exact hyx rfl
      have hy_mem_tail : vtx x u (batAt R θ k').start ∈
          (u.take ((batAt R θ k').start + 1)).tail := by
        rw [vtx_eq_getElem (by omega)]
        rw [List.mem_iff_getElem]
        refine ⟨(batAt R θ k').start - 1, ?_, ?_⟩
        · rw [List.length_tail, List.length_take]; omega
        · rw [List.getElem_tail, List.getElem_take]; congr 1; omega
      exact hchk'.1 _ hy_mem_tail
    | succ j' =>
      have hnot := (hchk'.2.2.2.2 (j' + 1) (by omega) (by omega) q hq).1
      rwa [hqlast] at hnot
  exact ⟨hbInt_tree, hu_ip, hbInt_len, havoid⟩

/-- Final-ball properties under `okBef (nBat R θ)` and `chkFin`: every `γ_in ∈ ipath G finInt r_f`
glues cleanly to `u ++ γ_in.tail ∈ ipath G (u.toFinset ∪ finInt) x` with length `≤ totLen θ + R`
and tail avoiding `O`; conversely every `γ ∈ ipath G (u.toFinset ∪ finInt) x` ending in `finInt`
has a unique `γ_in ∈ ipath G finInt r_f` with `u ++ γ_in.tail = γ`. -/
private lemma finInt_props {d : ℕ} {c0 : ℝ} {K R : ℕ} (hc0 : 0 < c0) (hR : 1 ≤ R)
    {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R)
    {O : Finset V} {W : V → ℝ} {a₀ x : V} (hadj0 : G.Adj a₀ x)
    {u : List V} (hu : u ∈ rtPre G a₀ x (totLen θ))
    (hok : okBef G d c0 W O R θ a₀ x u (nBat R θ))
    (hfin : chkFin G d c0 W O R θ a₀ x u) :
    let F := finInt G R θ a₀ x u
    let rf := vtx x u (totLen θ)
    (∀ γ_in ∈ ipath G F rf,
      u ++ γ_in.tail ∈ ipath G (u.toFinset ∪ F) x ∧
      (u ++ γ_in.tail).getLastD x = γ_in.getLastD rf ∧
      γ_in.length ≤ R ∧
      (∀ y ∈ (u ++ γ_in.tail).tail, y ∉ O)) ∧
    (∀ γ ∈ ipath G (u.toFinset ∪ F) x, γ.getLastD x ∈ F →
      ∃ γ_in ∈ ipath G F rf, u ++ γ_in.tail = γ) := by
  dsimp only
  set t := totLen θ with htdef
  set F := finInt G R θ a₀ x u with hFdef
  set rf := vtx x u t with hrfdef
  set pf := prd a₀ u t with hpfdef
  have hbe : batEnd R θ (nBat R θ) = t := batEnd_nBat R θ
  have hRet := retInt_tree_ind G hc0 hR hθ hadj0 hu (nBat R θ) le_rfl hbe.le hok
  have hglue := glue_retInt_fwdSet G hc0 hR hθ hadj0 le_rfl hbe.le
    hR (by omega : R ≤ 3 * R) hu hRet (by simpa [hbe] using hfin.2.2)
  have hF_tree := isTree_fwdSet G (rtPre_adj_prd_vtx G hadj0 hu le_rfl) hR (by omega) hfin.2.2.2.1
  have hulen : u.length = t + 1 := ((mem_rtPre_iff G).1 hu).2.2.2.1
  have hrf_eq : u.getLastD x = rf := by
    rw [getLastD_eq_getElem_of_length x hulen, hrfdef, vtx_eq_getElem (by omega)]
  have hu_take_app : ∀ γ₂ : List V, γ₂.head? = some rf → u.take t ++ γ₂ = u ++ γ₂.tail := by
    intro γ₂ hhd
    cases γ₂ with
    | nil => simp at hhd
    | cons b rest =>
      simp only [List.head?_cons, Option.some.injEq] at hhd
      subst hhd
      have hu_eq : u = u.take t ++ [rf] := by
        have h1 := List.take_succ_eq_append_getElem (l := u) (i := t) (by omega)
        rw [List.take_of_length_le (by omega : u.length ≤ t + 1)] at h1
        exact h1.trans (by rw [hrfdef, vtx_eq_getElem (by omega)])
      conv_rhs => rw [hu_eq]
      simp
  have hdisj_u_F : ∀ y ∈ u.take t, y ∉ F := by
    intro y hy hyF
    rw [List.mem_iff_getElem] at hy
    obtain ⟨idx, hidx, rfl⟩ := hy
    rw [List.length_take] at hidx
    have hidx_t : idx < t := by omega
    have hnb_pos : 0 < nBat R θ := by
      cases hnb : nBat R θ with
      | zero =>
        rw [← hbe, hnb, batEnd_zero hc0 hR hθ] at hidx_t; omega
      | succ _ => exact Nat.succ_pos _
    rw [List.getElem_take, ← vtx_eq_getElem (x := x) (by omega)] at hyF
    have hyR := (hRet hnb_pos).2.2.1 idx (by omega)
    exact Finset.disjoint_left.1 hglue.2.1 hyR (by simpa [F, hFdef, finInt, hbe] using hyF)
  have hu_sub_U : u.toFinset ∪ F ⊆ retInt G R θ a₀ x u (nBat R θ) ∪ F := by
    intro y hy
    rcases mem_union.1 hy with hyu | hyF
    · rw [List.mem_toFinset, List.mem_iff_getElem] at hyu
      obtain ⟨idx, hidx, rfl⟩ := hyu
      rw [← vtx_eq_getElem (x := x) hidx]
      by_cases hlt : idx < t
      · have hnb_pos : 0 < nBat R θ := by
          cases hnb : nBat R θ with
          | zero => rw [← hbe, hnb, batEnd_zero hc0 hR hθ] at hlt; omega
          | succ _ => exact Nat.succ_pos _
        exact mem_union_left _ ((hRet hnb_pos).2.2.1 idx (by omega))
      · have heq : idx = t := by omega
        rw [heq]; exact mem_union_right _ hF_tree.1.1
    · exact mem_union_right _ hyF
  constructor
  · intro γ_in hγ_in
    obtain ⟨hh2, hnd2, hch2, hsub2⟩ := (mem_ipath_iff G).1 hγ_in
    obtain ⟨j, hjR, hq⟩ := hF_tree.2 γ_in hγ_in
    have hqlen : (pf :: γ_in).length = j + 2 := ((mem_fwdPaths_iff G).1 hq).2.2.2.1
    have hγlen : γ_in.length ≤ R := by simp at hqlen; omega
    obtain ⟨hhu, hndu, hchu, _, _⟩ := (mem_rtPre_iff G).1 hu
    have hune : u ≠ [] := Walks.ne_nil_of_head hhu
    have hγne : γ_in ≠ [] := Walks.ne_nil_of_head hh2
    have hγeq : γ_in = rf :: γ_in.tail := by
      cases γ_in with
      | nil => exact absurd rfl hγne
      | cons b rest => simp at hh2; subst hh2; rfl
    have hmem_ip : u ++ γ_in.tail ∈ ipath G (u.toFinset ∪ F) x := by
      rw [← hu_take_app γ_in hh2, mem_ipath_iff]
      refine ⟨?_, ?_, ?_, ?_⟩
      · by_cases ht0 : t = 0
        · have hu_eq : u = [x] := by
            rcases u with _ | ⟨a, _ | ⟨_, _⟩⟩ <;> simp [ht0] at hhu hulen
            subst hhu; rfl
          have hrfx : rf = x := by rw [hrfdef, ht0, hu_eq]; rfl
          simpa [ht0, hrfx] using hh2
        · have htne : u.take t ≠ [] := by
            intro h; have := congrArg List.length h
            rw [List.length_take, List.length_nil] at this; omega
          rw [List.head?_append_of_ne_nil _ htne, List.head?_take, if_neg ht0]; exact hhu
      · rw [List.nodup_append]
        exact ⟨hndu.take, hnd2, fun a ha b hb he => hdisj_u_F a ha (he ▸ hsub2 b hb)⟩
      · rw [List.isChain_append]
        refine ⟨hchu.take t, hch2, fun a ha b hb => ?_⟩
        have htne : u.take t ≠ [] := by
          intro h; rw [h] at ha; simp at ha
        have htpos : 0 < t := by
          by_contra h0
          exact htne (by simp [show t = 0 by omega])
        have ha' : a = pf := by
          have hlen_t : (u.take t).length = t := List.length_take_of_le (by omega)
          have hlast : (u.take t).getLastD x = a := (Walks.getLastD_eq_iff htne).2 ha
          rw [← hlast, getLastD_eq_getElem htne]
          trans (u.take t)[t - 1]'(by omega)
          · congr 1; omega
          · rw [List.getElem_take, ← prd_eq_getElem (by omega) (by omega)]
        have hb' : b = rf := by rw [hh2] at hb; exact Option.some.inj hb.symm
        rw [ha', hb']; exact rtPre_adj_prd_vtx G hadj0 hu le_rfl
      · intro w hw
        rcases List.mem_append.1 hw with hw1 | hw2
        · exact mem_union_left _ (List.mem_toFinset.2 (List.mem_of_mem_take hw1))
        · exact mem_union_right _ (hsub2 w hw2)
    have hlast_eq : (u ++ γ_in.tail).getLastD x = γ_in.getLastD rf := by
      rw [← hu_take_app γ_in hh2]
      have hne1 : u.take t ++ γ_in ≠ [] := by simp [hγne]
      rw [Walks.getLastD_eq_iff hne1, List.getLast?_append_of_ne_nil _ hγne,
        ← Walks.getLastD_eq_iff hγne]
    have htail_out : ∀ y ∈ (u ++ γ_in.tail).tail, y ∉ O := by
      intro y hy
      have hu_tail : (u ++ γ_in.tail).tail = u.tail ++ γ_in.tail := by
        cases u with
        | nil => exact absurd rfl hune
        | cons a rest => rfl
      rw [hu_tail] at hy
      rcases List.mem_append.1 hy with hy1 | hy2
      · have hpre := hfin.1
        unfold chkPre at hpre
        rw [List.take_of_length_le (by omega)] at hpre
        exact hpre y hy1
      · rw [List.mem_iff_getElem] at hy2
        obtain ⟨idx, hidx, rfl⟩ := hy2
        have hidx_lt : idx + 1 < γ_in.length := by rw [List.length_tail] at hidx; omega
        have htake_q : (pf :: γ_in).take (idx + 3) ∈ SCLarge.fwdPaths G pf rf (idx + 1) :=
          fwdPaths_take G hq (by simp at hqlen; omega)
        have htake_last : ((pf :: γ_in).take (idx + 3)).getLastD pf = γ_in.tail[idx]'hidx := by
          have hnet : (pf :: γ_in).take (idx + 3) ≠ [] := by simp
          rw [getLastD_eq_getElem hnet]
          have hlt : ((pf :: γ_in).take (idx + 3)).length = idx + 3 := by
            rw [List.length_take]; simp; omega
          trans ((pf :: γ_in).take (idx + 3))[idx + 2]'(by omega)
          · congr 1; omega
          · rw [List.getElem_take, List.getElem_cons_succ, List.getElem_tail]
        have hnot := (hfin.2.2.2.2 (idx + 1) (by omega) (by simp at hqlen; omega) _ htake_q).1
        rwa [htake_last] at hnot
    exact ⟨hmem_ip, hlast_eq, hγlen, htail_out⟩
  · intro γ hγ hlastF
    have h1 := (mem_ipath_iff G).1 hγ
    have hγU : γ ∈ ipath G (retInt G R θ a₀ x u (nBat R θ) ∪ F) x :=
      (mem_ipath_iff G).2 ⟨h1.1, h1.2.1, h1.2.2.1, fun w hw => hu_sub_U (h1.2.2.2 w hw)⟩
    have hcl := hglue.2.2.2 γ (by simpa [F, hFdef, finInt, hbe] using hγU)
    rcases hcl with hret_γ | ⟨γ₂, hγ2, hγeq⟩
    · exfalso
      have hne := Walks.ne_nil_of_head h1.1
      have hlastR : γ.getLastD x ∈ retInt G R θ a₀ x u (nBat R θ) :=
        ((mem_ipath_iff G).1 hret_γ).2.2.2 _
          (List.mem_of_getLast? ((Walks.getLastD_eq_iff hne).1 rfl))
      exact Finset.disjoint_left.1 hglue.2.1 hlastR (by simpa [F, hFdef, finInt, hbe] using hlastF)
    · have hγ2' : γ₂ ∈ ipath G F rf := by simpa [F, hFdef, finInt, rf, hrfdef, hbe] using hγ2
      have hhd2 : γ₂.head? = some rf := ((mem_ipath_iff G).1 hγ2').1
      refine ⟨γ₂, hγ2', ?_⟩
      rw [← hu_take_app γ₂ hhd2, hγeq, hbe]

end tree_geom

/-! ## Section 5: `commonPrefixLen`, `jointCancel`, and the `redPath` tree bijection -/

section redPathSec

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Reduced simple path of a prefix `u` and an interior path `γ_in` after cancelling
`jointCancel u γ_in` immediate reversals at their joint. -/
private def redPath (u γ_in : List V) : List V :=
  let j := jointCancel u γ_in
  u.take (u.length - 1 - j) ++ γ_in.drop j

private lemma commonPrefixLen_le_left : ∀ l₁ l₂ : List V, commonPrefixLen l₁ l₂ ≤ l₁.length
  | [], _ => by simp [commonPrefixLen]
  | _ :: _, [] => by simp [commonPrefixLen]
  | a :: xs, b :: ys => by
    simp only [commonPrefixLen, List.length_cons]
    split_ifs
    · have := commonPrefixLen_le_left xs ys; omega
    · omega

private lemma commonPrefixLen_le_right : ∀ l₁ l₂ : List V, commonPrefixLen l₁ l₂ ≤ l₂.length
  | [], _ => by simp [commonPrefixLen]
  | _ :: _, [] => by simp [commonPrefixLen]
  | a :: xs, b :: ys => by
    simp only [commonPrefixLen, List.length_cons]
    split_ifs
    · have := commonPrefixLen_le_right xs ys; omega
    · omega

private lemma commonPrefixLen_pos_of_head {l₁ l₂ : List V} {r : V}
    (h1 : l₁.head? = some r) (h2 : l₂.head? = some r) : 1 ≤ commonPrefixLen l₁ l₂ := by
  cases l₁ with
  | nil => simp at h1
  | cons a xs =>
    cases l₂ with
    | nil => simp at h2
    | cons b ys =>
      simp only [List.head?_cons, Option.some.injEq] at h1 h2
      subst h1; subst h2
      simp [commonPrefixLen]

private lemma commonPrefixLen_getElem_eq : ∀ (l₁ l₂ : List V) (t : ℕ)
    (ht : t < commonPrefixLen l₁ l₂),
    l₁[t]'(lt_of_lt_of_le ht (commonPrefixLen_le_left l₁ l₂)) =
      l₂[t]'(lt_of_lt_of_le ht (commonPrefixLen_le_right l₁ l₂))
  | [], _, t, ht => by simp [commonPrefixLen] at ht
  | _ :: _, [], t, ht => by simp [commonPrefixLen] at ht
  | a :: xs, b :: ys, t, ht => by
    simp only [commonPrefixLen] at ht
    split_ifs at ht with hab
    · cases t with
      | zero => exact hab
      | succ t' => exact commonPrefixLen_getElem_eq xs ys t' (by omega)
    · omega

private lemma commonPrefixLen_getElem_ne : ∀ (l₁ l₂ : List V)
    (h1 : commonPrefixLen l₁ l₂ < l₁.length) (h2 : commonPrefixLen l₁ l₂ < l₂.length),
    l₁[commonPrefixLen l₁ l₂]'h1 ≠ l₂[commonPrefixLen l₁ l₂]'h2
  | [], _, h1, _ => by simp at h1
  | _ :: _, [], _, h2 => by simp at h2
  | a :: xs, b :: ys, h1, h2 => by
    by_cases hab : a = b
    · subst hab
      have hc : commonPrefixLen (a :: xs) (a :: ys) = commonPrefixLen xs ys + 1 := by
        simp [commonPrefixLen]; omega
      simp only [hc] at h1 h2 ⊢
      have h1' : commonPrefixLen xs ys < xs.length := by simp at h1; omega
      have h2' : commonPrefixLen xs ys < ys.length := by simp at h2; omega
      simpa [List.getElem_cons_succ] using commonPrefixLen_getElem_ne xs ys h1' h2'
    · have hc : commonPrefixLen (a :: xs) (b :: ys) = 0 := by simp [commonPrefixLen, hab]
      simp only [hc]
      exact hab

private lemma reverse_getElem_eq {l : List V} {t : ℕ} (ht : t < l.length) :
    l.reverse[t]'(by simpa using ht) = l[l.length - 1 - t]'(by omega) := by
  exact List.getElem_reverse (by simpa using ht)

/-- In a tree `IsTree G I x`, joining `u ∈ ipath G I x` (ending at `r`) and `γ_in ∈ ipath G I r`
via `redPath u γ_in` gives a simple path in `ipath G I x` with the same endpoint, exact length
identity, prefix identity, and unique recovery of `γ_in` from `(u, redPath u γ_in, j)`. -/
private lemma redPath_props {I : Finset V} {x : V} (hT : IsTree G I x)
    {u : List V} (hu : u ∈ ipath G I x)
    {γ_in : List V} (hγ : γ_in ∈ ipath G I (u.getLastD x)) :
    let st := u.length - 1
    let j := jointCancel u γ_in
    j ≤ st ∧ j ≤ γ_in.length - 1 ∧
    redPath u γ_in ∈ ipath G I x ∧
    (redPath u γ_in).getLastD x = γ_in.getLastD (u.getLastD x) ∧
    (redPath u γ_in).length + 2 * j = (u ++ γ_in.tail).length ∧
    (redPath u γ_in).take (st - j + 1) = u.take (st - j + 1) ∧
    γ_in = u.reverse.take (j + 1) ++ (redPath u γ_in).drop (st - j + 1) := by
  obtain ⟨hhu, hndu, hchu, hsubu⟩ := (mem_ipath_iff G).1 hu
  obtain ⟨hhγ, hndγ, hchγ, hsubγ⟩ := (mem_ipath_iff G).1 hγ
  have hune : u ≠ [] := Walks.ne_nil_of_head hhu
  have hγne : γ_in ≠ [] := Walks.ne_nil_of_head hhγ
  have hulpos : 1 ≤ u.length := List.length_pos_of_ne_nil hune
  have hγlpos : 1 ≤ γ_in.length := List.length_pos_of_ne_nil hγne
  set r := u.getLastD x with hrdef
  set st := u.length - 1 with hstdef
  have hulen : u.length = st + 1 := by omega
  have hrev_head : u.reverse.head? = some r := by
    rw [List.head?_reverse, ← Walks.getLastD_eq_iff hune]
  set c := commonPrefixLen u.reverse γ_in with hcdef
  set j := jointCancel u γ_in with hjdef
  have hc1 : 1 ≤ c := commonPrefixLen_pos_of_head hrev_head hhγ
  have hcle_u : c ≤ u.length := by simpa using commonPrefixLen_le_left u.reverse γ_in
  have hcle_γ : c ≤ γ_in.length := commonPrefixLen_le_right u.reverse γ_in
  have hj_eq : j = c - 1 := rfl
  have hj_le_st : j ≤ st := by omega
  have hj_le_γ : j ≤ γ_in.length - 1 := by omega
  have hmatch : ∀ (t : ℕ) (ht : t ≤ j), u[st - t]'(by omega) = γ_in[t]'(by omega) := by
    intro t ht
    have h1 := commonPrefixLen_getElem_eq u.reverse γ_in t (by rw [← hcdef]; omega)
    rw [reverse_getElem_eq (by omega)] at h1
    exact h1
  -- No later intersection between `u.take (st - j)` and `γ_in.drop j`
  have hno_hit : ∀ a (ha : a < st - j), ∀ b (hb1 : j ≤ b) (hb2 : b < γ_in.length),
      u[a]'(by omega) ≠ γ_in[b]'hb2 := by
    by_contra hbad
    push Not at hbad
    -- Find minimal `b ≥ j` such that `∃ a < st - j, u[a] = γ_in[b]`
    have hex_b : ∃ b, ∃ _ : j ≤ b, ∃ _ : b < γ_in.length,
        ∃ a, ∃ _ : a < st - j, u[a]'(by omega) = γ_in[b]'(by omega) := by
      obtain ⟨a, ha, b, hb1, hb2, heq⟩ := hbad
      exact ⟨b, hb1, hb2, a, ha, heq⟩
    classical
    set b := Nat.find hex_b with hbdef
    obtain ⟨hbj, hb_lt, a, ha_lt, hab_eq⟩ := Nat.find_spec hex_b
    rw [← hbdef] at hbj hb_lt
    simp only [← hbdef] at hab_eq
    have hbj_lt : j < b := by
      by_contra hle
      have hbeq : b = j := by omega
      have hab' : u[a]'(by omega) = γ_in[j]'(by omega) :=
        hab_eq.trans (congrArg (fun k : {k // k < γ_in.length} => γ_in[k.1]'k.2)
          (Subtype.ext (a1 := ⟨b, hb_lt⟩) (a2 := ⟨j, by omega⟩) hbeq))
      rw [← hmatch j le_rfl] at hab'
      have := (List.Nodup.getElem_inj_iff hndu).1 hab'
      omega
    have hmin : ∀ (b' : ℕ) (hb'1 : j < b') (hb'2 : b' < b) (a' : ℕ) (ha' : a' < st - j),
        u[a']'(by omega) ≠ γ_in[b']'(by omega) := by
      intro b' hb'1 hb'2 a' ha' heq
      exact Nat.find_min hex_b (hbdef ▸ hb'2) ⟨by omega, by omega, a', ha', heq⟩
    -- Build two distinct paths in `ipath G I x` ending at `u[st - j] = γ_in[j]`
    set W1 := u.take (st - j + 1) with hW1
    set seg := ((γ_in.take (b + 1)).drop j).reverse with hseg
    set W2 := u.take a ++ seg with hW2
    have hseglen : seg.length = b - j + 1 := by
      simp [hseg, List.length_drop, List.length_take]; omega
    have hseg_ne : seg ≠ [] := by intro h; rw [h] at hseglen; simp at hseglen
    have hW1_ip : W1 ∈ ipath G I x := by
      rw [mem_ipath_iff]
      exact ⟨by rw [hW1, List.head?_take, if_neg (by omega)]; exact hhu,
        hndu.take, hchu.take _, fun w hw => hsubu w (List.mem_of_mem_take hw)⟩
    have hW1_last : W1.getLastD x = u[st - j]'(by omega) := by
      have hne1 : W1 ≠ [] := by
        intro h; have := congrArg List.length h
        rw [hW1, List.length_take_of_le (by omega), List.length_nil] at this; omega
      rw [getLastD_eq_getElem hne1]
      have hlt : W1.length = st - j + 1 := by simp [hW1]; omega
      trans W1[st - j]'(by omega); · congr 1; omega
      · simp [hW1]
    have hseg_get : ∀ i (hi : i < b - j + 1),
        seg[i]'(by omega) = γ_in[b - i]'(by omega) := by
      intro i hi
      simp only [hseg]
      rw [List.getElem_reverse (by simp [List.length_drop, List.length_take]; omega)]
      rw [List.getElem_drop, List.getElem_take]
      congr 1; simp [List.length_drop, List.length_take]; omega
    have hseg_head : seg.head? = some (u[a]'(by omega)) := by
      rw [List.head?_eq_some_head hseg_ne, List.head_eq_getElem, hseg_get 0 (by omega)]
      simp only [Nat.sub_zero, hab_eq]
    have hseg_last : seg.getLast? = some (u[st - j]'(by omega)) := by
      rw [List.getLast?_eq_some_getLast hseg_ne, List.getLast_eq_getElem]
      congr 1
      trans seg[b - j]'(by omega)
      · congr 1; omega
      · rw [hseg_get (b - j) (by omega)]
        simp only [show b - (b - j) = j by omega, hmatch j le_rfl]
    have hW2_ip : W2 ∈ ipath G I x := by
      rw [mem_ipath_iff]
      refine ⟨?_, ?_, ?_, ?_⟩
      · by_cases ha0 : a = 0
        · subst ha0
          have hu0 : u[0]'(by omega) = x := by
            cases u with
            | nil => exact absurd rfl hune
            | cons v vs => simp at hhu; exact hhu
          simpa [hW2, hu0] using hseg_head
        · have hne_a : u.take a ≠ [] := by
            intro h; have := congrArg List.length h
            rw [List.length_take, List.length_nil] at this; omega
          rw [hW2, List.head?_append_of_ne_nil _ hne_a, List.head?_take, if_neg ha0]; exact hhu
      · rw [hW2, List.nodup_append]
        refine ⟨hndu.take, List.nodup_reverse.2 hndγ.take.drop, fun w hw1 w' hw2 heq => ?_⟩
        subst heq
        rw [List.mem_iff_getElem] at hw1 hw2
        obtain ⟨i1, hi1, hw1_eq⟩ := hw1
        obtain ⟨i2, hi2, hw2_eq⟩ := hw2
        rw [List.length_take] at hi1
        rw [List.getElem_take] at hw1_eq
        rw [hseg_get i2 (by omega)] at hw2_eq
        have heq_idx : u[i1]'(by omega) = γ_in[b - i2]'(by omega) := hw1_eq.trans hw2_eq.symm
        by_cases hi20 : i2 = 0
        · subst hi20; simp only [Nat.sub_zero] at heq_idx
          rw [← hab_eq] at heq_idx
          have := (List.Nodup.getElem_inj_iff hndu).1 heq_idx; omega
        · by_cases hi2last : i2 = b - j
          · subst hi2last
            simp only [show b - (b - j) = j by omega] at heq_idx
            rw [← hmatch j le_rfl] at heq_idx
            have := (List.Nodup.getElem_inj_iff hndu).1 heq_idx; omega
          · exact hmin (b - i2) (by omega) (by omega) i1 (by omega) heq_idx
      · rw [hW2, List.isChain_append]
        refine ⟨hchu.take a, List.isChain_reverse.2 ((hchγ.take (b + 1)).drop j |>.imp fun _ _ h => h.symm),
          fun w hw1 w' hw2 => ?_⟩
        have hne_a : u.take a ≠ [] := by intro h; rw [h] at hw1; simp at hw1
        have ha_pos : 0 < a := by
          by_contra h0
          exact hne_a (by simp [show a = 0 by omega])
        have hw1' : w = u[a - 1]'(by omega) := by
          have hl : (u.take a).getLastD x = w := (Walks.getLastD_eq_iff hne_a).2 hw1
          rw [← hl, getLastD_eq_getElem hne_a]
          have hlt : (u.take a).length = a := List.length_take_of_le (by omega)
          trans (u.take a)[a - 1]'(by omega); · congr 1; omega
          · rw [List.getElem_take]
        have hw2' : w' = u[a]'(by omega) := by rw [hseg_head] at hw2; exact Option.some.inj hw2.symm
        rw [hw1', hw2']
        have := List.isChain_iff_getElem.1 hchu (a - 1) (by omega)
        simpa [Nat.sub_add_cancel ha_pos] using this
      · intro w hw
        rw [hW2] at hw
        rcases List.mem_append.1 hw with hw1 | hw2
        · exact hsubu w (List.mem_of_mem_take hw1)
        · exact hsubγ w (List.mem_of_mem_take (List.mem_of_mem_drop (List.mem_reverse.1 hw2)))
    have hW2_last : W2.getLastD x = u[st - j]'(by omega) := by
      have hne2 : W2 ≠ [] := by simp [hW2, hseg_ne]
      rw [Walks.getLastD_eq_iff hne2, hW2, List.getLast?_append_of_ne_nil _ hseg_ne, hseg_last]
    have hWeq : W1 = W2 := hT.2.2 W1 hW1_ip W2 hW2_ip (hW1_last.trans hW2_last.symm)
    have hW1_len : W1.length = st - j + 1 := by simp [hW1]; omega
    have hW2_len : W2.length = a + (b - j + 1) := by
      simp [hW2, List.length_take, hseglen]; omega
    have hlen_eq : W1.length = W2.length := congrArg List.length hWeq
    have hst_j_ge1 : 1 ≤ st - j := by omega
    have hidx_eq : W1[W1.length - 2]'(by omega) = W2[W2.length - 2]'(by omega) :=
      congrArg (fun l : {l : List V // 2 ≤ l.length} => l.1[l.1.length - 2]'(by omega))
        (Subtype.ext (a1 := ⟨W1, by omega⟩) (a2 := ⟨W2, by omega⟩) hWeq)
    have hL : W1[W1.length - 2]'(by omega) = u[st - j - 1]'(by omega) := by
      simp only [hW1, List.getElem_take]; congr 1
      rw [List.length_take_of_le (by omega)]; omega
    have hR : W2[W2.length - 2]'(by omega) = γ_in[j + 1]'(by omega) := by
      have hge : (u.take a).length ≤ W2.length - 2 := by
        rw [List.length_take_of_le (by omega)]; omega
      simp only [hW2]
      rw [List.getElem_append_right hge, hseg_get _ (by rw [List.length_take_of_le (by omega)]; omega)]
      congr 1; rw [List.length_take_of_le (by omega)]; omega
    have hcoll : u[st - j - 1]'(by omega) = γ_in[j + 1]'(by omega) := by rw [← hL, ← hR, hidx_eq]
    have hne_cp := commonPrefixLen_getElem_ne u.reverse γ_in
      (by simp; omega) (by omega)
    have hrev_c : u.reverse[c]'(by simp; omega) = u[st - j - 1]'(by omega) := by
      rw [reverse_getElem_eq (by omega)]; congr 1; omega
    have hγ_c : γ_in[c]'(by omega) = γ_in[j + 1]'(by omega) := by congr 1; omega
    exact hne_cp (by rw [hrev_c, hγ_c, hcoll])
  -- Now prove all properties of `redPath u γ_in`
  have hred_def : redPath u γ_in = u.take (st - j) ++ γ_in.drop j := rfl
  have hdrop_ne : γ_in.drop j ≠ [] := by
    intro h; have := congrArg List.length h; rw [List.length_drop, List.length_nil] at this; omega
  have hdrop_head : (γ_in.drop j).head? = some (u[st - j]'(by omega)) := by
    rw [List.head?_drop, List.getElem?_eq_getElem (by omega), hmatch j le_rfl]
  have hred_ip : redPath u γ_in ∈ ipath G I x := by
    rw [hred_def, mem_ipath_iff]
    refine ⟨?_, ?_, ?_, ?_⟩
    · by_cases h0 : st - j = 0
      · rw [h0]
        have hu0 : u[0]'(by omega) = x := by
          cases u with
          | nil => exact absurd rfl hune
          | cons v vs => simp at hhu; exact hhu
        simpa [h0, hu0] using hdrop_head
      · have hne1 : u.take (st - j) ≠ [] := by
          intro h; have := congrArg List.length h
          rw [List.length_take, List.length_nil] at this; omega
        rw [List.head?_append_of_ne_nil _ hne1, List.head?_take, if_neg h0]; exact hhu
    · rw [List.nodup_append]
      refine ⟨hndu.take, hndγ.drop, fun a ha b hb heq => ?_⟩
      subst heq
      rw [List.mem_iff_getElem] at ha hb
      obtain ⟨i1, hi1, ha_eq⟩ := ha
      obtain ⟨i2, hi2, hb_eq⟩ := hb
      rw [List.length_take] at hi1
      rw [List.length_drop] at hi2
      rw [List.getElem_take] at ha_eq
      rw [List.getElem_drop] at hb_eq
      exact hno_hit i1 (by omega) (j + i2) (by omega) (by omega) (ha_eq.trans hb_eq.symm)
    · rw [List.isChain_append]
      refine ⟨hchu.take _, hchγ.drop _, fun a ha b hb => ?_⟩
      have hne1 : u.take (st - j) ≠ [] := by intro h; rw [h] at ha; simp at ha
      have hpos : 0 < st - j := by
        by_contra h0
        exact hne1 (by simp [show st - j = 0 by omega])
      have ha' : a = u[st - j - 1]'(by omega) := by
        have hl : (u.take (st - j)).getLastD x = a := (Walks.getLastD_eq_iff hne1).2 ha
        rw [← hl, getLastD_eq_getElem hne1]
        have hlt : (u.take (st - j)).length = st - j := List.length_take_of_le (by omega)
        trans (u.take (st - j))[st - j - 1]'(by omega); · congr 1; omega
        · rw [List.getElem_take]
      have hb' : b = u[st - j]'(by omega) := by rw [hdrop_head] at hb; exact Option.some.inj hb.symm
      rw [ha', hb']
      have := List.isChain_iff_getElem.1 hchu (st - j - 1) (by omega)
      simpa [Nat.sub_add_cancel hpos] using this
    · intro w hw
      rcases List.mem_append.1 hw with hw1 | hw2
      · exact hsubu w (List.mem_of_mem_take hw1)
      · exact hsubγ w (List.mem_of_mem_drop hw2)
  have hred_last : (redPath u γ_in).getLastD x = γ_in.getLastD r := by
    have hne : redPath u γ_in ≠ [] := by rw [hred_def]; simp [hdrop_ne]
    rw [Walks.getLastD_eq_iff hne, hred_def, List.getLast?_append_of_ne_nil _ hdrop_ne,
      List.getLast?_drop, if_neg (by omega), ← Walks.getLastD_eq_iff hγne]
  have hred_len : (redPath u γ_in).length + 2 * j = (u ++ γ_in.tail).length := by
    rw [hred_def, List.length_append, List.length_take, List.length_drop,
      List.length_append, List.length_tail]
    omega
  have hred_take : (redPath u γ_in).take (st - j + 1) = u.take (st - j + 1) := by
    apply List.ext_getElem
    · rw [List.length_take, List.length_take, hred_def, List.length_append,
        List.length_take, List.length_drop]; omega
    · intro i hi1 hi2
      rw [List.length_take] at hi2
      rw [List.getElem_take, List.getElem_take]
      simp only [hred_def]
      by_cases hlt : i < st - j
      · rw [List.getElem_append_left (by rw [List.length_take]; omega), List.getElem_take]
      · have hieq : i = st - j := by omega
        subst hieq
        rw [List.getElem_append_right (by rw [List.length_take]; omega), List.getElem_drop]
        have hz : st - j - (u.take (st - j)).length = 0 := by rw [List.length_take]; omega
        simp only [hz, Nat.add_zero]
        exact (hmatch j le_rfl).symm
  have hrecover : γ_in = u.reverse.take (j + 1) ++ (redPath u γ_in).drop (st - j + 1) := by
    have h1 : γ_in.take (j + 1) = u.reverse.take (j + 1) := by
      apply List.ext_getElem
      · rw [List.length_take, List.length_take, List.length_reverse]; omega
      · intro i hi1 hi2
        rw [List.length_take] at hi1
        rw [List.getElem_take, List.getElem_take, reverse_getElem_eq (by omega)]
        exact (hmatch i (by omega)).symm
    have h2 : (redPath u γ_in).drop (st - j + 1) = γ_in.drop (j + 1) := by
      rw [hred_def, List.drop_append, List.length_take_of_le (by omega),
        List.drop_eq_nil_of_le (by rw [List.length_take_of_le (by omega)]; omega),
        List.nil_append, List.drop_drop]
      congr 1; omega
    rw [← h1, h2, List.take_append_drop]
  exact ⟨hj_le_st, hj_le_γ, hred_ip, hred_last, hred_len, hred_take, hrecover⟩

/-- Injectivity of `redPath u` on `ipath G I (u.getLastD x)` in a tree `IsTree G I x`. -/
private lemma redPath_inj {I : Finset V} {x : V} (hT : IsTree G I x)
    {u : List V} (hu : u ∈ ipath G I x)
    {γ₁ γ₂ : List V} (h1 : γ₁ ∈ ipath G I (u.getLastD x)) (h2 : γ₂ ∈ ipath G I (u.getLastD x))
    (heq : redPath u γ₁ = redPath u γ₂) : γ₁ = γ₂ := by
  obtain ⟨hhu, hndu, _, _⟩ := (mem_ipath_iff G).1 hu
  obtain ⟨hh1, hnd1, _, _⟩ := (mem_ipath_iff G).1 h1
  obtain ⟨hh2, hnd2, _, _⟩ := (mem_ipath_iff G).1 h2
  have hune : u ≠ [] := Walks.ne_nil_of_head hhu
  set st := u.length - 1
  have hulen : u.length = st + 1 := by have := List.length_pos_of_ne_nil hune; omega
  have hp1 := redPath_props G hT hu h1
  have hp2 := redPath_props G hT hu h2
  set j₁ := jointCancel u γ₁
  set j₂ := jointCancel u γ₂
  have hmem_of_lt : ∀ {γa γb : List V}, γa ∈ ipath G I (u.getLastD x) →
      γb ∈ ipath G I (u.getLastD x) → jointCancel u γa < jointCancel u γb →
      redPath u γa ≠ redPath u γb := by
    intro γa γb ha hb hlt hEq
    have hpa := redPath_props G hT hu ha
    have hpb := redPath_props G hT hu hb
    have hndb := ((mem_ipath_iff G).1 hb).2.1
    set ja := jointCancel u γa
    set jb := jointCancel u γb
    have hrev_head : u.reverse.head? = some (u.getLastD x) := by
      rw [List.head?_reverse, ← Walks.getLastD_eq_iff hune]
    have hcb : jb + 1 ≤ commonPrefixLen u.reverse γb := by
      have := commonPrefixLen_pos_of_head hrev_head ((mem_ipath_iff G).1 hb).1
      show jointCancel u γb + 1 ≤ _; unfold jointCancel; omega
    -- `u[st - ja]` is in `redPath u γa` (via `take (st - ja + 1)`)
    have hin_a : u[st - ja]'(by omega) ∈ redPath u γa := by
      have htk := hpa.2.2.2.2.2.1
      have : u[st - ja]'(by omega) ∈ u.take (st - ja + 1) := by
        rw [List.mem_iff_getElem]
        exact ⟨st - ja, by rw [List.length_take]; omega, by rw [List.getElem_take]⟩
      rw [← htk] at this; exact List.mem_of_mem_take this
    -- `u[st - ja]` is NOT in `redPath u γb = u.take (st - jb) ++ γb.drop jb`
    rw [hEq] at hin_a
    rcases List.mem_append.1 hin_a with hin1 | hin2
    · rw [List.mem_iff_getElem] at hin1
      obtain ⟨idx, hidx, hidx_eq⟩ := hin1
      rw [List.length_take] at hidx
      rw [List.getElem_take] at hidx_eq
      have := (List.Nodup.getElem_inj_iff hndu).1 hidx_eq; omega
    · rw [List.mem_iff_getElem] at hin2
      obtain ⟨idx, hidx, hidx_eq⟩ := hin2
      rw [List.length_drop] at hidx
      rw [List.getElem_drop] at hidx_eq
      have hmatch_b : u[st - ja]'(by omega) = γb[ja]'(by omega) := by
        have hm := commonPrefixLen_getElem_eq u.reverse γb ja (by omega)
        rw [reverse_getElem_eq (by omega)] at hm; exact hm
      rw [hmatch_b] at hidx_eq
      have := (List.Nodup.getElem_inj_iff hndb).1 hidx_eq; omega
  have hjeq : j₁ = j₂ := by
    rcases lt_trichotomy j₁ j₂ with hlt | he | hgt
    · exact absurd heq (hmem_of_lt h1 h2 hlt)
    · exact he
    · exact absurd heq.symm (hmem_of_lt h2 h1 hgt)
  rw [hp1.2.2.2.2.2.2, hp2.2.2.2.2.2.2, hjeq, heq]

/-- Surjectivity of `redPath u` onto `ipath G I x` in a tree `IsTree G I x`. -/
private lemma redPath_surj {I : Finset V} {x : V} (hT : IsTree G I x)
    {u : List V} (hu : u ∈ ipath G I x) {γ : List V} (hγ : γ ∈ ipath G I x) :
    ∃ γ_in ∈ ipath G I (u.getLastD x), redPath u γ_in = γ := by
  obtain ⟨hhu, hndu, hchu, hsubu⟩ := (mem_ipath_iff G).1 hu
  obtain ⟨hhγ, hndγ, hchγ, hsubγ⟩ := (mem_ipath_iff G).1 hγ
  have hune : u ≠ [] := Walks.ne_nil_of_head hhu
  have hγne : γ ≠ [] := Walks.ne_nil_of_head hhγ
  set c := commonPrefixLen u γ with hcdef
  have hc1 : 1 ≤ c := commonPrefixLen_pos_of_head hhu hhγ
  have hcle_u : c ≤ u.length := commonPrefixLen_le_left u γ
  have hcle_γ : c ≤ γ.length := commonPrefixLen_le_right u γ
  set A := (u.drop (c - 1)).reverse with hAdef
  set B := γ.drop c with hBdef
  set γ_in := A ++ B with hγin_def
  have hAne : A ≠ [] := by
    intro h; have := congrArg List.length h
    simp [hAdef, List.length_drop] at this; omega
  have hA_head : A.head? = some (u.getLastD x) := by
    rw [hAdef, List.head?_reverse, List.getLast?_drop, if_neg (by omega),
      ← Walks.getLastD_eq_iff hune]
  have hA_last : A.getLast? = some (u[c - 1]'(by omega)) := by
    rw [hAdef, List.getLast?_reverse, List.head?_drop, List.getElem?_eq_getElem (by omega)]
  have hdisj : ∀ a ∈ A, ∀ b ∈ B, a ≠ b := by
    intro a ha b hb heq; subst heq
    rw [hAdef, List.mem_reverse, List.mem_iff_getElem] at ha
    rw [hBdef, List.mem_iff_getElem] at hb
    obtain ⟨i1, hi1, ha_eq⟩ := ha
    obtain ⟨i2, hi2, hb_eq⟩ := hb
    rw [List.length_drop] at hi1 hi2
    rw [List.getElem_drop] at ha_eq hb_eq
    -- Two paths in `I` from `x` ending at `a`: `u.take (c - 1 + i1 + 1)` and `γ.take (c + i2 + 1)`
    have hp1 : u.take (c - 1 + i1 + 1) ∈ ipath G I x :=
      (mem_ipath_iff G).2 ⟨by rw [List.head?_take, if_neg (by omega)]; exact hhu,
        hndu.take, hchu.take _, fun w hw => hsubu w (List.mem_of_mem_take hw)⟩
    have hp2 : γ.take (c + i2 + 1) ∈ ipath G I x :=
      (mem_ipath_iff G).2 ⟨by rw [List.head?_take, if_neg (by omega)]; exact hhγ,
        hndγ.take, hchγ.take _, fun w hw => hsubγ w (List.mem_of_mem_take hw)⟩
    have hl1 : (u.take (c - 1 + i1 + 1)).getLastD x = a := by
      have hne1 : u.take (c - 1 + i1 + 1) ≠ [] := by
        intro h; have := congrArg List.length h
        rw [List.length_take, List.length_nil] at this; omega
      rw [getLastD_eq_getElem hne1]
      have hlt : (u.take (c - 1 + i1 + 1)).length = c - 1 + i1 + 1 := List.length_take_of_le (by omega)
      trans (u.take (c - 1 + i1 + 1))[c - 1 + i1]'(by omega); · congr 1; omega
      · rw [List.getElem_take]; exact ha_eq
    have hl2 : (γ.take (c + i2 + 1)).getLastD x = a := by
      have hne2 : γ.take (c + i2 + 1) ≠ [] := by
        intro h; have := congrArg List.length h
        rw [List.length_take, List.length_nil] at this; omega
      rw [getLastD_eq_getElem hne2]
      have hlt : (γ.take (c + i2 + 1)).length = c + i2 + 1 := List.length_take_of_le (by omega)
      trans (γ.take (c + i2 + 1))[c + i2]'(by omega); · congr 1; omega
      · rw [List.getElem_take]; exact hb_eq
    have hteq := hT.2.2 _ hp1 _ hp2 (hl1.trans hl2.symm)
    have hlen_t := congrArg List.length hteq
    rw [List.length_take_of_le (by omega), List.length_take_of_le (by omega)] at hlen_t
    have hc_lt_u : c < u.length := by omega
    have hc_lt_γ : c < γ.length := by omega
    have hcelem : (u.take (c - 1 + i1 + 1))[c]'(by rw [List.length_take]; omega) =
        (γ.take (c + i2 + 1))[c]'(by rw [List.length_take]; omega) :=
      congrArg (fun l : {l : List V // c < l.length} => l.1[c]'l.2)
        (Subtype.ext (a1 := ⟨u.take (c - 1 + i1 + 1), by rw [List.length_take]; omega⟩)
          (a2 := ⟨γ.take (c + i2 + 1), by rw [List.length_take]; omega⟩) hteq)
    rw [List.getElem_take, List.getElem_take] at hcelem
    exact commonPrefixLen_getElem_ne u γ hc_lt_u hc_lt_γ hcelem
  have hγin_ip : γ_in ∈ ipath G I (u.getLastD x) := by
    rw [hγin_def, mem_ipath_iff]
    refine ⟨by rw [List.head?_append_of_ne_nil _ hAne]; exact hA_head,
      List.nodup_append.2 ⟨List.nodup_reverse.2 hndu.drop, hndγ.drop, hdisj⟩, ?_, ?_⟩
    · rw [List.isChain_append]
      refine ⟨List.isChain_reverse.2 ((hchu.drop _).imp fun _ _ h => h.symm), hchγ.drop _,
        fun a ha b hb => ?_⟩
      rw [hA_last] at ha
      have ha' : a = u[c - 1]'(by omega) := Option.some.inj ha.symm
      have hc_lt_γ : c < γ.length := by
        by_contra hge
        have hBn : B = [] := List.drop_eq_nil_of_le (by omega)
        rw [hBn] at hb; simp at hb
      have hb' : b = γ[c]'hc_lt_γ := by
        rw [hBdef, List.head?_drop, List.getElem?_eq_getElem hc_lt_γ] at hb
        exact Option.some.inj hb.symm
      have hmatch_c : u[c - 1]'(by omega) = γ[c - 1]'(by omega) :=
        commonPrefixLen_getElem_eq u γ (c - 1) (by omega)
      rw [ha', hb', hmatch_c]
      have := List.isChain_iff_getElem.1 hchγ (c - 1) (by omega)
      simpa [Nat.sub_add_cancel hc1] using this
    · intro w hw
      rcases List.mem_append.1 hw with hw1 | hw2
      · exact hsubu w (List.mem_of_mem_drop (List.mem_reverse.1 hw1))
      · exact hsubγ w (List.mem_of_mem_drop hw2)
  have hγin_last : γ_in.getLastD (u.getLastD x) = γ.getLastD x := by
    have hne : γ_in ≠ [] := by rw [hγin_def]; simp [hAne]
    by_cases hBne : B = []
    · have hcγ : c = γ.length := by
        have := congrArg List.length hBne; rw [hBdef, List.length_drop, List.length_nil] at this; omega
      rw [Walks.getLastD_eq_iff hne, hγin_def, hBne, List.append_nil, hA_last,
        getLastD_eq_getElem hγne]
      congr 1
      have hmatch_c : u[c - 1]'(by omega) = γ[c - 1]'(by omega) :=
        commonPrefixLen_getElem_eq u γ (c - 1) (by omega)
      rw [hmatch_c]; congr 1; omega
    · rw [Walks.getLastD_eq_iff hne, hγin_def, List.getLast?_append_of_ne_nil _ hBne,
        hBdef, List.getLast?_drop, if_neg (by
          intro h; exact hBne (List.drop_eq_nil_of_le h)), ← Walks.getLastD_eq_iff hγne]
  have hp := redPath_props G hT hu hγin_ip
  refine ⟨γ_in, hγin_ip, hT.2.2 _ hp.2.2.1 _ hγ (hp.2.2.2.1.trans hγin_last)⟩

end redPathSec

/-! ## Section 6: Insertion count and reversal count helpers -/

section counting

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

private lemma sum_pl_len_eq_greenLen (d : ℕ) (x y : V) (l : ℕ) :
    ∑ γ ∈ (Walks.pl G x y).filter (fun γ => γ.length = l + 1), ((d : ℝ)⁻¹) ^ l =
      Walks.greenLen G d l x y := by
  have h := SCClkRows.NP.c8_path_list G (fun n => n = l) (fun n => ((d : ℝ)⁻¹) ^ n) x y
  unfold Walks.greenLen
  rw [h]
  have hflt : (Walks.pl G x y).filter (fun γ => γ.length - 1 = l) =
      (Walks.pl G x y).filter (fun γ => γ.length = l + 1) := by
    ext γ; simp only [Finset.mem_filter]
    refine and_congr_right fun hγ => ?_
    have hne := Walks.ne_nil_of_head (Walks.mem_pl.1 hγ).1
    have hpos : 1 ≤ γ.length := List.length_pos_of_ne_nil hne
    omega
  rw [hflt]
  exact (Finset.sum_congr rfl fun γ hγ => by
    rw [(Finset.mem_filter.1 hγ).2, Nat.add_sub_cancel]).symm

private lemma sum_pfrom_len_le {d : ℕ} (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1)
    (x : V) (l : ℕ) :
    ∑ γ ∈ (Walks.pfrom G x).filter (fun γ => γ.length = l + 1), ((d : ℝ)⁻¹) ^ l ≤
      ((d : ℝ) + 1) / d := by
  have h1 : ∑ γ ∈ (Walks.pfrom G x).filter (fun γ => γ.length = l + 1), ((d : ℝ)⁻¹) ^ l =
      ∑ y : V, Walks.greenLen G d l x y := by
    rw [Finset.sum_filter, Walks.sum_pfrom]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← Finset.sum_filter, sum_pl_len_eq_greenLen]
  rw [h1]
  exact SCClkRows.NP.c8_sum_greenLen_le G d hd hdeg l x

private lemma sum_pfrom_hit_at (d : ℕ) (x y : V) (l p : ℕ) (hp : p ≤ l) :
    ∑ γ ∈ (Walks.pfrom G x).filter (fun γ => γ.length = l + 1 ∧ γ[p]? = some y),
        ((d : ℝ)⁻¹) ^ l ≤
      Walks.greenLen G d p x y * ∑ z : V, Walks.greenLen G d (l - p) y z := by
  set S := (Walks.pfrom G x).filter (fun γ => γ.length = l + 1 ∧ γ[p]? = some y)
  set T1 := (Walks.pl G x y).filter (fun γ => γ.length = p + 1)
  set T2 := (Walks.pfrom G y).filter (fun γ => γ.length = (l - p) + 1)
  let φ : List V → List V × List V := fun γ => (γ.take (p + 1), γ.drop p)
  have hmap : ∀ γ ∈ S, φ γ ∈ T1 ×ˢ T2 := by
    intro γ hγ
    rw [Finset.mem_filter, Walks.mem_pfrom] at hγ
    obtain ⟨⟨hh, hnd, hch⟩, hlen, hget⟩ := hγ
    rw [Finset.mem_product]
    constructor
    · rw [Finset.mem_filter, Walks.mem_pl]
      refine ⟨⟨by rw [List.head?_take, if_neg (by omega)]; exact hh, ?_, hnd.take, hch.take _⟩,
        by rw [List.length_take]; omega⟩
      rw [List.getLast?_eq_getElem?, List.length_take_of_le (by omega), Nat.add_sub_cancel,
        List.getElem?_take_of_lt (by omega), hget]
    · rw [Finset.mem_filter, Walks.mem_pfrom]
      refine ⟨⟨by rw [List.head?_drop]; exact hget, hnd.drop, hch.drop _⟩,
        by rw [List.length_drop]; omega⟩
  have hinj : ∀ γ₁ ∈ S, ∀ γ₂ ∈ S, φ γ₁ = φ γ₂ → γ₁ = γ₂ := by
    intro γ₁ h1 γ₂ h2 heq
    have htake : γ₁.take (p + 1) = γ₂.take (p + 1) := congrArg Prod.fst heq
    have hdrop : γ₁.drop p = γ₂.drop p := congrArg Prod.snd heq
    have htp : γ₁.take p = γ₂.take p := by
      have := congrArg (List.take p) htake
      rwa [List.take_take, List.take_take, Nat.min_eq_left (Nat.le_succ p)] at this
    rw [← List.take_append_drop p γ₁, htp, hdrop, List.take_append_drop]
  have hle : ∑ γ ∈ S, ((d : ℝ)⁻¹) ^ l ≤
      ∑ q ∈ T1 ×ˢ T2, ((d : ℝ)⁻¹) ^ p * ((d : ℝ)⁻¹) ^ (l - p) := by
    refine Walks.sum_le_of_inj φ (fun _ _ => by positivity) hmap hinj (fun γ _ => ?_)
    rw [← pow_add, Nat.add_sub_of_le hp]
  refine hle.trans (le_of_eq ?_)
  rw [Finset.sum_product, ← Finset.sum_mul]
  have hT1 : ∑ _γ ∈ T1, ((d : ℝ)⁻¹) ^ p = Walks.greenLen G d p x y :=
    sum_pl_len_eq_greenLen G d x y p
  have hT2 : ∑ _γ ∈ T2, ((d : ℝ)⁻¹) ^ (l - p) = ∑ z : V, Walks.greenLen G d (l - p) y z := by
    rw [Finset.sum_filter, Walks.sum_pfrom]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [← Finset.sum_filter, sum_pl_len_eq_greenLen]
  rw [Finset.sum_mul]
  have e : ∑ a ∈ T1, ∑ _b ∈ T2, ((d : ℝ)⁻¹) ^ p * ((d : ℝ)⁻¹) ^ (l - p) =
      (∑ _a ∈ T1, ((d : ℝ)⁻¹) ^ p) * (∑ _b ∈ T2, ((d : ℝ)⁻¹) ^ (l - p)) := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm
  rw [e, hT1, hT2]

private lemma sum_rows_greenLen_le {d : ℕ} (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1)
    {ι : Type} [Fintype ι] {x : ι → V} {mult : ℕ}
    (hmult : ∀ z, (univ.filter (fun i => x i = z)).card ≤ mult) (l : ℕ) (y : V) :
    ∑ i : ι, Walks.greenLen G d l (x i) y ≤ (mult : ℝ) * (((d : ℝ) + 1) / d) := by
  calc ∑ i : ι, Walks.greenLen G d l (x i) y
      = ∑ z : V, ∑ i ∈ univ.filter (fun i => x i = z), Walks.greenLen G d l (x i) y := by
        rw [← Finset.sum_fiberwise_of_maps_to (t := (univ : Finset V)) (g := x)
          (fun _ _ => Finset.mem_univ _)]
    _ ≤ ∑ z : V, (mult : ℝ) * Walks.greenLen G d l z y := by
        refine Finset.sum_le_sum fun z _ => ?_
        have e : ∑ i ∈ univ.filter (fun i => x i = z), Walks.greenLen G d l (x i) y =
            ((univ.filter (fun i => x i = z)).card : ℝ) * Walks.greenLen G d l z y := by
          rw [Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.1 hi).2],
            Finset.sum_const, nsmul_eq_mul]
        rw [e]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hmult z)
          (SCPos0.greenLen_nonneg G d l z y)
    _ = (mult : ℝ) * ∑ z : V, Walks.greenLen G d l y z := by
        rw [← Finset.mul_sum]
        congr 1
        exact Finset.sum_congr rfl fun z _ => SCTransport.vb_greenLen_symm G d l z y
    _ ≤ (mult : ℝ) * (((d : ℝ) + 1) / d) :=
        mul_le_mul_of_nonneg_left (SCClkRows.NP.c8_sum_greenLen_le G d hd hdeg l y)
          (Nat.cast_nonneg _)

/-- Reversal count at a single fixed `(st, m, y)` for pairs `(u, γ_in)` where `y ∈ u ∨ y ∈ γ_in`. -/
private lemma rev_fixed_step_le {d : ℕ} (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1)
    {ι : Type} [Fintype ι] {x : ι → V} {mult : ℕ}
    (hmult : ∀ z, (univ.filter (fun i => x i = z)).card ≤ mult)
    (st m : ℕ) (y : V) :
    ∑ i : ι, ∑ u ∈ (Walks.pfrom G (x i)).filter (fun u => u.length = st + 1),
      ∑ γ_in ∈ (Walks.pfrom G (u.getLastD (x i))).filter (fun γ_in => γ_in.length = m + 1),
        (if y ∈ u ∨ y ∈ γ_in then ((d : ℝ)⁻¹) ^ (st + m) else 0) ≤
      (((st + 1) + (m + 1) : ℕ) : ℝ) * (mult : ℝ) * (((d : ℝ) + 1) / d) ^ 3 := by
  -- Split `y ∈ u ∨ y ∈ γ_in` into `y ∈ u` (summed over `p ≤ st`) plus `y ∈ γ_in` (summed over `q ≤ m`)
  have hsplit : ∀ (i : ι) (u : List V) (γ_in : List V), u.length = st + 1 → γ_in.length = m + 1 →
      (if y ∈ u ∨ y ∈ γ_in then ((d : ℝ)⁻¹) ^ (st + m) else 0) ≤
        (∑ p ∈ range (st + 1), if u[p]? = some y then ((d : ℝ)⁻¹) ^ (st + m) else 0) +
        (∑ q ∈ range (m + 1), if γ_in[q]? = some y then ((d : ℝ)⁻¹) ^ (st + m) else 0) := by
    intro i u γ_in hul hγl
    split_ifs with hor
    · rcases hor with hyu | hyγ
      · rw [List.mem_iff_getElem] at hyu
        obtain ⟨p, hp, hpeq⟩ := hyu
        have hp_mem : p ∈ range (st + 1) := Finset.mem_range.2 (by omega)
        have hget : u[p]? = some y := by rw [List.getElem?_eq_getElem hp, hpeq]
        have h1 : ((d : ℝ)⁻¹) ^ (st + m) ≤
            ∑ p' ∈ range (st + 1), if u[p']? = some y then ((d : ℝ)⁻¹) ^ (st + m) else 0 := by
          have := Finset.single_le_sum (f := fun p' => if u[p']? = some y then ((d : ℝ)⁻¹) ^ (st + m) else 0)
            (fun _ _ => by split_ifs <;> positivity) hp_mem
          simpa [hget] using this
        have h2 : 0 ≤ ∑ q ∈ range (m + 1), if γ_in[q]? = some y then ((d : ℝ)⁻¹) ^ (st + m) else 0 :=
          Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
        linarith
      · rw [List.mem_iff_getElem] at hyγ
        obtain ⟨q, hq, hqeq⟩ := hyγ
        have hq_mem : q ∈ range (m + 1) := Finset.mem_range.2 (by omega)
        have hget : γ_in[q]? = some y := by rw [List.getElem?_eq_getElem hq, hqeq]
        have h2 : ((d : ℝ)⁻¹) ^ (st + m) ≤
            ∑ q' ∈ range (m + 1), if γ_in[q']? = some y then ((d : ℝ)⁻¹) ^ (st + m) else 0 := by
          have := Finset.single_le_sum (f := fun q' => if γ_in[q']? = some y then ((d : ℝ)⁻¹) ^ (st + m) else 0)
            (fun _ _ => by split_ifs <;> positivity) hq_mem
          simpa [hget] using this
        have h1 : 0 ≤ ∑ p ∈ range (st + 1), if u[p]? = some y then ((d : ℝ)⁻¹) ^ (st + m) else 0 :=
          Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
        linarith
    · exact add_nonneg
        (Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity)
        (Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity)
  -- Case 1 bound for a single `p ∈ range (st + 1)`
  have hcase1 : ∀ p ∈ range (st + 1),
      ∑ i : ι, ∑ u ∈ (Walks.pfrom G (x i)).filter (fun u => u.length = st + 1),
        ∑ _γ_in ∈ (Walks.pfrom G (u.getLastD (x i))).filter (fun γ_in => γ_in.length = m + 1),
          (if u[p]? = some y then ((d : ℝ)⁻¹) ^ (st + m) else 0) ≤
        (mult : ℝ) * (((d : ℝ) + 1) / d) ^ 3 := by
    intro p hp
    have hple : p ≤ st := Nat.lt_succ_iff.1 (Finset.mem_range.1 hp)
    have hinner : ∀ i : ι,
        ∑ u ∈ (Walks.pfrom G (x i)).filter (fun u => u.length = st + 1),
          ∑ _γ_in ∈ (Walks.pfrom G (u.getLastD (x i))).filter (fun γ_in => γ_in.length = m + 1),
            (if u[p]? = some y then ((d : ℝ)⁻¹) ^ (st + m) else 0) ≤
        (((d : ℝ) + 1) / d) ^ 2 * Walks.greenLen G d p (x i) y := by
      intro i
      have h1 : ∑ u ∈ (Walks.pfrom G (x i)).filter (fun u => u.length = st + 1),
          ∑ _γ_in ∈ (Walks.pfrom G (u.getLastD (x i))).filter (fun γ_in => γ_in.length = m + 1),
            (if u[p]? = some y then ((d : ℝ)⁻¹) ^ (st + m) else 0) ≤
          (((d : ℝ) + 1) / d) *
            ∑ u ∈ (Walks.pfrom G (x i)).filter (fun u => u.length = st + 1 ∧ u[p]? = some y),
              ((d : ℝ)⁻¹) ^ st := by
        have hrhs : (((d : ℝ) + 1) / d) *
            ∑ u ∈ (Walks.pfrom G (x i)).filter (fun u => u.length = st + 1 ∧ u[p]? = some y),
              ((d : ℝ)⁻¹) ^ st =
            ∑ u ∈ (Walks.pfrom G (x i)).filter (fun u => u.length = st + 1),
              if u[p]? = some y then (((d : ℝ) + 1) / d) * ((d : ℝ)⁻¹) ^ st else 0 := by
          rw [← Finset.filter_filter, Finset.sum_filter, Finset.mul_sum]
          exact Finset.sum_congr rfl fun u _ => by split_ifs <;> ring
        rw [hrhs]
        refine Finset.sum_le_sum fun u _ => ?_
        split_ifs with hup
        · rw [pow_add]
          have e : ∑ _γ_in ∈ (Walks.pfrom G (u.getLastD (x i))).filter (fun γ_in => γ_in.length = m + 1),
              ((d : ℝ)⁻¹) ^ st * ((d : ℝ)⁻¹) ^ m =
              ((d : ℝ)⁻¹) ^ st *
                ∑ _γ_in ∈ (Walks.pfrom G (u.getLastD (x i))).filter (fun γ_in => γ_in.length = m + 1),
                  ((d : ℝ)⁻¹) ^ m := (Finset.mul_sum _ _ _).symm
          rw [e, mul_comm (((d : ℝ) + 1) / d)]
          exact mul_le_mul_of_nonneg_left (sum_pfrom_len_le G hd hdeg (u.getLastD (x i)) m) (by positivity)
        · simp
      have h2 := sum_pfrom_hit_at G d (x i) y st p hple
      have h3 : ∑ z : V, Walks.greenLen G d (st - p) y z ≤ ((d : ℝ) + 1) / d :=
        SCClkRows.NP.c8_sum_greenLen_le G d hd hdeg (st - p) y
      refine h1.trans ?_
      calc (((d : ℝ) + 1) / d) *
              ∑ u ∈ (Walks.pfrom G (x i)).filter (fun u => u.length = st + 1 ∧ u[p]? = some y),
                ((d : ℝ)⁻¹) ^ st
          ≤ (((d : ℝ) + 1) / d) *
              (Walks.greenLen G d p (x i) y * ∑ z : V, Walks.greenLen G d (st - p) y z) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ ≤ (((d : ℝ) + 1) / d) * (Walks.greenLen G d p (x i) y * (((d : ℝ) + 1) / d)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact mul_le_mul_of_nonneg_left h3 (SCPos0.greenLen_nonneg G d p (x i) y)
        _ = (((d : ℝ) + 1) / d) ^ 2 * Walks.greenLen G d p (x i) y := by ring
    refine (Finset.sum_le_sum fun i _ => hinner i).trans ?_
    calc ∑ i : ι, (((d : ℝ) + 1) / d) ^ 2 * Walks.greenLen G d p (x i) y
        = (((d : ℝ) + 1) / d) ^ 2 * ∑ i : ι, Walks.greenLen G d p (x i) y := (Finset.mul_sum _ _ _).symm
      _ ≤ (((d : ℝ) + 1) / d) ^ 2 * ((mult : ℝ) * (((d : ℝ) + 1) / d)) :=
          mul_le_mul_of_nonneg_left (sum_rows_greenLen_le G hd hdeg hmult p y) (by positivity)
      _ = (mult : ℝ) * (((d : ℝ) + 1) / d) ^ 3 := by ring
  -- Case 2 bound for a single `q ∈ range (m + 1)`
  have hcase2 : ∀ q ∈ range (m + 1),
      ∑ i : ι, ∑ u ∈ (Walks.pfrom G (x i)).filter (fun u => u.length = st + 1),
        ∑ γ_in ∈ (Walks.pfrom G (u.getLastD (x i))).filter (fun γ_in => γ_in.length = m + 1),
          (if γ_in[q]? = some y then ((d : ℝ)⁻¹) ^ (st + m) else 0) ≤
        (mult : ℝ) * (((d : ℝ) + 1) / d) ^ 3 := by
    intro q hq
    have hqle : q ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hq)
    have hrew : ∀ i : ι,
        ∑ u ∈ (Walks.pfrom G (x i)).filter (fun u => u.length = st + 1),
          ∑ γ_in ∈ (Walks.pfrom G (u.getLastD (x i))).filter (fun γ_in => γ_in.length = m + 1),
            (if γ_in[q]? = some y then ((d : ℝ)⁻¹) ^ (st + m) else 0) =
        ∑ rb : V, Walks.greenLen G d st (x i) rb *
          ∑ γ_in ∈ (Walks.pfrom G rb).filter (fun γ_in => γ_in.length = m + 1 ∧ γ_in[q]? = some y),
            ((d : ℝ)⁻¹) ^ m := by
      intro i
      rw [Finset.sum_filter, Walks.sum_pfrom]
      refine Finset.sum_congr rfl fun rb _ => ?_
      rw [← Finset.sum_filter]
      have hcongr : ∀ u ∈ (Walks.pl G (x i) rb).filter (fun u => u.length = st + 1),
          ∑ γ_in ∈ (Walks.pfrom G (u.getLastD (x i))).filter (fun γ_in => γ_in.length = m + 1),
            (if γ_in[q]? = some y then ((d : ℝ)⁻¹) ^ (st + m) else 0) =
          ((d : ℝ)⁻¹) ^ st *
            ∑ γ_in ∈ (Walks.pfrom G rb).filter (fun γ_in => γ_in.length = m + 1 ∧ γ_in[q]? = some y),
              ((d : ℝ)⁻¹) ^ m := by
        intro u hu
        have hupl := (Finset.mem_filter.1 hu).1
        have hupl' : u ∈ (Walks.pfrom G (x i)).filter (fun l => l.getLastD (x i) = rb) := by
          rwa [← Walks.pl_eq_filter]
        have hlast : u.getLastD (x i) = rb := (Finset.mem_filter.1 hupl').2
        have hrhs : ((d : ℝ)⁻¹) ^ st *
            ∑ γ_in ∈ (Walks.pfrom G rb).filter (fun γ_in => γ_in.length = m + 1 ∧ γ_in[q]? = some y),
              ((d : ℝ)⁻¹) ^ m =
            ∑ γ_in ∈ (Walks.pfrom G rb).filter (fun γ_in => γ_in.length = m + 1),
              if γ_in[q]? = some y then ((d : ℝ)⁻¹) ^ st * ((d : ℝ)⁻¹) ^ m else 0 := by
          rw [← Finset.filter_filter, Finset.sum_filter, Finset.mul_sum]
          exact Finset.sum_congr rfl fun γ_in _ => by split_ifs <;> ring
        rw [hlast, hrhs]
        refine Finset.sum_congr rfl fun γ_in _ => ?_
        split_ifs <;> simp [pow_add]
      rw [Finset.sum_congr rfl hcongr, ← Finset.sum_mul, sum_pl_len_eq_greenLen]
    simp_rw [hrew]
    rw [Finset.sum_comm]
    have hsum_q : ∑ rb : V, Walks.greenLen G d q rb y ≤ ((d : ℝ) + 1) / d := by
      have e : ∑ rb : V, Walks.greenLen G d q rb y = ∑ rb : V, Walks.greenLen G d q y rb :=
        Finset.sum_congr rfl fun rb _ => SCTransport.vb_greenLen_symm G d q rb y
      rw [e]; exact SCClkRows.NP.c8_sum_greenLen_le G d hd hdeg q y
    have hsum_mq : ∑ z : V, Walks.greenLen G d (m - q) y z ≤ ((d : ℝ) + 1) / d :=
      SCClkRows.NP.c8_sum_greenLen_le G d hd hdeg (m - q) y
    calc ∑ rb : V, ∑ i : ι, Walks.greenLen G d st (x i) rb *
            ∑ γ_in ∈ (Walks.pfrom G rb).filter (fun γ_in => γ_in.length = m + 1 ∧ γ_in[q]? = some y),
              ((d : ℝ)⁻¹) ^ m
        = ∑ rb : V, (∑ i : ι, Walks.greenLen G d st (x i) rb) *
            ∑ γ_in ∈ (Walks.pfrom G rb).filter (fun γ_in => γ_in.length = m + 1 ∧ γ_in[q]? = some y),
              ((d : ℝ)⁻¹) ^ m :=
          Finset.sum_congr rfl fun rb _ => (Finset.sum_mul _ _ _).symm
      _ ≤ ∑ rb : V, ((mult : ℝ) * (((d : ℝ) + 1) / d)) *
            (Walks.greenLen G d q rb y * (((d : ℝ) + 1) / d)) := by
          refine Finset.sum_le_sum fun rb _ => ?_
          have hA := sum_rows_greenLen_le G hd hdeg hmult st rb
          have hB : ∑ γ_in ∈ (Walks.pfrom G rb).filter (fun γ_in => γ_in.length = m + 1 ∧ γ_in[q]? = some y),
              ((d : ℝ)⁻¹) ^ m ≤ Walks.greenLen G d q rb y * (((d : ℝ) + 1) / d) :=
            (sum_pfrom_hit_at G d rb y m q hqle).trans
              (mul_le_mul_of_nonneg_left hsum_mq (SCPos0.greenLen_nonneg G d q rb y))
          exact mul_le_mul hA hB (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
      _ = (mult : ℝ) * (((d : ℝ) + 1) / d) ^ 2 * ∑ rb : V, Walks.greenLen G d q rb y := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun rb _ => by ring
      _ ≤ (mult : ℝ) * (((d : ℝ) + 1) / d) ^ 2 * (((d : ℝ) + 1) / d) :=
          mul_le_mul_of_nonneg_left hsum_q (by positivity)
      _ = (mult : ℝ) * (((d : ℝ) + 1) / d) ^ 3 := by ring
  -- Combine Case 1 and Case 2
  have htot : ∑ i : ι, ∑ u ∈ (Walks.pfrom G (x i)).filter (fun u => u.length = st + 1),
      ∑ γ_in ∈ (Walks.pfrom G (u.getLastD (x i))).filter (fun γ_in => γ_in.length = m + 1),
        (if y ∈ u ∨ y ∈ γ_in then ((d : ℝ)⁻¹) ^ (st + m) else 0) ≤
      (∑ p ∈ range (st + 1), ∑ i : ι, ∑ u ∈ (Walks.pfrom G (x i)).filter (fun u => u.length = st + 1),
        ∑ _γ_in ∈ (Walks.pfrom G (u.getLastD (x i))).filter (fun γ_in => γ_in.length = m + 1),
          (if u[p]? = some y then ((d : ℝ)⁻¹) ^ (st + m) else 0)) +
      (∑ q ∈ range (m + 1), ∑ i : ι, ∑ u ∈ (Walks.pfrom G (x i)).filter (fun u => u.length = st + 1),
        ∑ γ_in ∈ (Walks.pfrom G (u.getLastD (x i))).filter (fun γ_in => γ_in.length = m + 1),
          (if γ_in[q]? = some y then ((d : ℝ)⁻¹) ^ (st + m) else 0)) := by
    refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun u hu =>
      Finset.sum_le_sum fun γ_in hγ =>
        hsplit i u γ_in (Finset.mem_filter.1 hu).2 (Finset.mem_filter.1 hγ).2).trans (le_of_eq ?_)
    simp_rw [Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_comm
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_comm
  refine htot.trans ?_
  refine (add_le_add (Finset.sum_le_sum hcase1) (Finset.sum_le_sum hcase2)).trans (le_of_eq ?_)
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring

end counting

/-! ## Section 7: Packaging into occurrences and main theorem `N.coef_occ_proof` -/

section packaging

open Classical

private abbrev OccKey (V ι : Type) (K NB : ℕ) :=
  ι × RPar K NB × Option ℕ × List V × List V

private def batchKeys {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (c0 : ℝ) (K R0 : ℕ)
    (O : Finset V) (W : V → ℝ) {ι : Type} (a x : ι → V) (i : ι) :
    Finset (OccKey V ι K (nbMax c0)) :=
  if R0 ≤ Rsc G d c0 W (x i) then
    let R := Rsc G d c0 W (x i)
    (parSet c0 K R).biUnion fun θ =>
      (range (nBat R θ)).biUnion fun k =>
        ((rtPre G (a i) (x i) (batAt R θ k).start).filter
          (fun u => liveAt G d c0 W O R θ (a i) (x i) u k)).biUnion fun u =>
          (ipath G (bInt G R θ (a i) (x i) u k)
            (vtx (x i) u (batAt R θ k).start)).image
              fun γ_in => (i, θ, some k, u, γ_in)
  else ∅

private def finKeys {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (c0 : ℝ) (K R0 : ℕ)
    (O : Finset V) (W : V → ℝ) {ι : Type} (a x : ι → V) (i : ι) :
    Finset (OccKey V ι K (nbMax c0)) :=
  if R0 ≤ Rsc G d c0 W (x i) then
    let R := Rsc G d c0 W (x i)
    (parSet c0 K R).biUnion fun θ =>
      ((rtPre G (a i) (x i) (totLen θ)).filter
        (fun u => okBef G d c0 W O R θ (a i) (x i) u (nBat R θ) ∧
          chkFin G d c0 W O R θ (a i) (x i) u)).biUnion fun u =>
        (ipath G (finInt G R θ (a i) (x i) u)
          (vtx (x i) u (totLen θ))).image
            fun γ_in => (i, θ, none, u, γ_in)
  else ∅

private def occOmega {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (c0 : ℝ) (K R0 : ℕ)
    (O : Finset V) (W : V → ℝ) {ι : Type} [Fintype ι] [DecidableEq ι] (a x : ι → V) :
    Finset (OccKey V ι K (nbMax c0)) :=
  (univ : Finset ι).biUnion fun i =>
    batchKeys G d c0 K R0 O W a x i ∪ finKeys G d c0 K R0 O W a x i

private def mkOcc {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (sl : Walks.SlotLabel G d)
    (P : SCBatches.HBProv d) (lam : V → ℝ) (c0 : ℝ) (K : ℕ) (W : V → ℝ)
    {ι : Type} (a x : ι → V)
    (tlBat : ι → RPar K (nbMax c0) → ℕ → List V → List V → List (Tst V d))
    (tlFin : ι → RPar K (nbMax c0) → List V → List V → List (Tst V d)) :
    OccKey V ι K (nbMax c0) → Occ V d
  | (i, θ, some k, u, γ_in) =>
      let R := Rsc G d c0 W (x i)
      let st := (batAt R θ k).start
      let r_b := vtx (x i) u st
      let pr := ((parSet c0 K R).card : ℝ)⁻¹
      ⟨u ++ γ_in.tail, jointCancel u γ_in, redPath u γ_in, pr, tlBat i θ k u γ_in,
        fun σ => pr * (((d : ℝ)⁻¹) ^ st *
          fieldBat G d sl P lam R θ (a i) (x i) u k σ (γ_in.getLastD r_b))⟩
  | (i, θ, none, u, γ_in) =>
      let R := Rsc G d c0 W (x i)
      let st := totLen θ
      let r_f := vtx (x i) u st
      let pr := ((parSet c0 K R).card : ℝ)⁻¹
      ⟨u ++ γ_in.tail, 0, u ++ γ_in.tail, pr, tlFin i θ u γ_in,
        fun σ => pr * (((d : ℝ)⁻¹) ^ st *
          fieldFin G d sl P lam R θ (a i) (x i) u σ (γ_in.getLastD r_f))⟩

private lemma mem_batchKeys {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (c0 : ℝ) (K R0 : ℕ)
    (O : Finset V) (W : V → ℝ) {ι : Type} (a x : ι → V)
    (i : ι) (θ : RPar K (nbMax c0)) (k : ℕ) (u γ_in : List V) :
    (i, θ, some k, u, γ_in) ∈ batchKeys G d c0 K R0 O W a x i ↔
      R0 ≤ Rsc G d c0 W (x i) ∧ θ ∈ parSet c0 K (Rsc G d c0 W (x i)) ∧
      k < nBat (Rsc G d c0 W (x i)) θ ∧
      u ∈ rtPre G (a i) (x i) (batAt (Rsc G d c0 W (x i)) θ k).start ∧
      liveAt G d c0 W O (Rsc G d c0 W (x i)) θ (a i) (x i) u k ∧
      γ_in ∈ ipath G (bInt G (Rsc G d c0 W (x i)) θ (a i) (x i) u k)
        (vtx (x i) u (batAt (Rsc G d c0 W (x i)) θ k).start) := by
  unfold batchKeys
  by_cases hR : R0 ≤ Rsc G d c0 W (x i)
  · rw [if_pos hR]
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, Finset.mem_image,
      Prod.mk.injEq, Option.some.injEq, true_and]
    constructor
    · rintro ⟨θ', hθ', k', hk', u', ⟨hu', hlv'⟩, γ', hγ', rfl, rfl, rfl, rfl⟩
      exact ⟨hR, hθ', hk', hu', hlv', hγ'⟩
    · rintro ⟨_, hθ', hk', hu', hlv', hγ'⟩
      exact ⟨θ, hθ', k, hk', u, ⟨hu', hlv'⟩, γ_in, hγ', rfl, rfl, rfl, rfl⟩
  · rw [if_neg hR]; simp [hR]

private lemma mem_finKeys {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (c0 : ℝ) (K R0 : ℕ)
    (O : Finset V) (W : V → ℝ) {ι : Type} (a x : ι → V)
    (i : ι) (θ : RPar K (nbMax c0)) (u γ_in : List V) :
    (i, θ, none, u, γ_in) ∈ finKeys G d c0 K R0 O W a x i ↔
      R0 ≤ Rsc G d c0 W (x i) ∧ θ ∈ parSet c0 K (Rsc G d c0 W (x i)) ∧
      u ∈ rtPre G (a i) (x i) (totLen θ) ∧
      okBef G d c0 W O (Rsc G d c0 W (x i)) θ (a i) (x i) u (nBat (Rsc G d c0 W (x i)) θ) ∧
      chkFin G d c0 W O (Rsc G d c0 W (x i)) θ (a i) (x i) u ∧
      γ_in ∈ ipath G (finInt G (Rsc G d c0 W (x i)) θ (a i) (x i) u)
        (vtx (x i) u (totLen θ)) := by
  unfold finKeys
  by_cases hR : R0 ≤ Rsc G d c0 W (x i)
  · rw [if_pos hR]
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_image, Prod.mk.injEq, true_and]
    constructor
    · rintro ⟨θ', hθ', u', ⟨hu', hok', hcf'⟩, γ', hγ', rfl, rfl, rfl⟩
      exact ⟨hR, hθ', hu', hok', hcf', hγ'⟩
    · rintro ⟨_, hθ', hu', hok', hcf', hγ'⟩
      exact ⟨θ, hθ', u, ⟨hu', hok', hcf'⟩, γ_in, hγ', rfl, rfl, rfl⟩
  · rw [if_neg hR]; simp [hR]

private lemma batchKeys_fst {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (c0 : ℝ) (K R0 : ℕ)
    (O : Finset V) (W : V → ℝ) {ι : Type} (a x : ι → V) (i : ι)
    (p : OccKey V ι K (nbMax c0)) (hp : p ∈ batchKeys G d c0 K R0 O W a x i) :
    p.1 = i ∧ p.2.2.1.isSome = true := by
  unfold batchKeys at hp
  split_ifs at hp with hR
  · simp only [Finset.mem_biUnion, Finset.mem_image] at hp
    rcases hp with ⟨_, _, _, _, _, _, _, _, rfl⟩
    exact ⟨rfl, rfl⟩
  · simp at hp

private lemma finKeys_fst {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (c0 : ℝ) (K R0 : ℕ)
    (O : Finset V) (W : V → ℝ) {ι : Type} (a x : ι → V) (i : ι)
    (p : OccKey V ι K (nbMax c0)) (hp : p ∈ finKeys G d c0 K R0 O W a x i) :
    p.1 = i ∧ p.2.2.1 = none := by
  unfold finKeys at hp
  split_ifs at hp with hR
  · simp only [Finset.mem_biUnion, Finset.mem_image] at hp
    rcases hp with ⟨_, _, _, _, _, _, rfl⟩
    exact ⟨rfl, rfl⟩
  · simp at hp

private lemma mem_occOmega {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (c0 : ℝ) (K R0 : ℕ)
    (O : Finset V) (W : V → ℝ) {ι : Type} [Fintype ι] [DecidableEq ι] (a x : ι → V)
    (p : OccKey V ι K (nbMax c0)) :
    p ∈ occOmega G d c0 K R0 O W a x ↔
      p ∈ batchKeys G d c0 K R0 O W a x p.1 ∨ p ∈ finKeys G d c0 K R0 O W a x p.1 := by
  unfold occOmega
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union]
  constructor
  · rintro ⟨i, hi | hi⟩
    · have h1 := (batchKeys_fst G d c0 K R0 O W a x i p hi).1; subst h1; exact Or.inl hi
    · have h1 := (finKeys_fst G d c0 K R0 O W a x i p hi).1; subst h1; exact Or.inr hi
  · rintro (h | h) <;> exact ⟨p.1, by simp [h]⟩

private lemma sum_equiv_occOmega {α : Type*} [DecidableEq α] (Ω : Finset α)
    (Q : α → Prop) [DecidablePred Q] (f : α → ℝ) :
    (∑ o ∈ (univ : Finset (Fin Ω.card)).filter (fun o => Q (Ω.equivFin.symm o).1),
      f (Ω.equivFin.symm o).1) = ∑ p ∈ Ω.filter Q, f p := by
  let e : Fin Ω.card ≃ {p // p ∈ Ω} := Ω.equivFin.symm
  refine Finset.sum_nbij (fun o => (e o).1) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro o ho
    rw [Finset.mem_filter] at ho ⊢
    exact ⟨(e o).2, ho.2⟩
  · intro o₁ _ o₂ _ heq
    exact e.injective (Subtype.ext heq)
  · intro p hp
    rw [Finset.mem_coe, Finset.mem_filter] at hp
    refine ⟨e.symm ⟨p, hp.1⟩, ?_, by simp⟩
    rw [Finset.mem_coe, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, by simpa [e] using hp.2⟩

private lemma sum_batchKeys {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (c0 : ℝ) (K R0 : ℕ)
    (O : Finset V) (W : V → ℝ) {ι : Type} (a x : ι → V) (i : ι)
    (f : OccKey V ι K (nbMax c0) → ℝ) :
    ∑ p ∈ batchKeys G d c0 K R0 O W a x i, f p =
      if R0 ≤ Rsc G d c0 W (x i) then
        let R := Rsc G d c0 W (x i)
        ∑ θ ∈ parSet c0 K R, ∑ k ∈ range (nBat R θ),
          ∑ u ∈ (rtPre G (a i) (x i) (batAt R θ k).start).filter
              (fun u => liveAt G d c0 W O R θ (a i) (x i) u k),
            ∑ γ_in ∈ ipath G (bInt G R θ (a i) (x i) u k)
                (vtx (x i) u (batAt R θ k).start),
              f (i, θ, some k, u, γ_in)
      else 0 := by
  unfold batchKeys
  split_ifs with hR
  · rw [Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun θ _ => ?_
      rw [Finset.sum_biUnion]
      · refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_biUnion]
        · refine Finset.sum_congr rfl fun u _ => ?_
          rw [Finset.sum_image]
          intro a₁ _ a₂ _ h
          simp only [Prod.mk.injEq] at h
          exact h.2.2.2.2
        · intro u₁ _ u₂ _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]; intro p h1 h2
          rw [Finset.mem_image] at h1 h2
          rcases h1 with ⟨_, _, rfl⟩; rcases h2 with ⟨_, _, h⟩
          simp only [Prod.mk.injEq] at h
          exact hne h.2.2.2.1.symm
      · intro k₁ _ k₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]; intro p h1 h2
        simp only [Finset.mem_biUnion, Finset.mem_image] at h1 h2
        rcases h1 with ⟨_, _, _, _, rfl⟩; rcases h2 with ⟨_, _, _, _, h⟩
        simp only [Prod.mk.injEq, Option.some.injEq] at h
        exact hne h.2.2.1.symm
    · intro θ₁ _ θ₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]; intro p h1 h2
      simp only [Finset.mem_biUnion, Finset.mem_image] at h1 h2
      rcases h1 with ⟨_, _, _, _, _, _, rfl⟩; rcases h2 with ⟨_, _, _, _, _, _, h⟩
      simp only [Prod.mk.injEq] at h
      exact hne h.2.1.symm
  · simp

private lemma sum_finKeys {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (c0 : ℝ) (K R0 : ℕ)
    (O : Finset V) (W : V → ℝ) {ι : Type} (a x : ι → V) (i : ι)
    (f : OccKey V ι K (nbMax c0) → ℝ) :
    ∑ p ∈ finKeys G d c0 K R0 O W a x i, f p =
      if R0 ≤ Rsc G d c0 W (x i) then
        let R := Rsc G d c0 W (x i)
        ∑ θ ∈ parSet c0 K R,
          ∑ u ∈ (rtPre G (a i) (x i) (totLen θ)).filter
              (fun u => okBef G d c0 W O R θ (a i) (x i) u (nBat R θ) ∧
                chkFin G d c0 W O R θ (a i) (x i) u),
            ∑ γ_in ∈ ipath G (finInt G R θ (a i) (x i) u) (vtx (x i) u (totLen θ)),
              f (i, θ, none, u, γ_in)
      else 0 := by
  unfold finKeys
  split_ifs with hR
  · rw [Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun θ _ => ?_
      rw [Finset.sum_biUnion]
      · refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.sum_image]
        intro a₁ _ a₂ _ h
        simp only [Prod.mk.injEq] at h
        exact h.2.2.2.2
      · intro u₁ _ u₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]; intro p h1 h2
        rw [Finset.mem_image] at h1 h2
        rcases h1 with ⟨_, _, rfl⟩; rcases h2 with ⟨_, _, h⟩
        simp only [Prod.mk.injEq] at h
        exact hne h.2.2.2.1.symm
    · intro θ₁ _ θ₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]; intro p h1 h2
      simp only [Finset.mem_biUnion, Finset.mem_image] at h1 h2
      rcases h1 with ⟨_, _, _, _, rfl⟩; rcases h2 with ⟨_, _, _, _, h⟩
      simp only [Prod.mk.injEq] at h
      exact hne h.2.1.symm
  · simp

private lemma sum_occOmega {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (c0 : ℝ) (K R0 : ℕ)
    (O : Finset V) (W : V → ℝ) {ι : Type} [Fintype ι] [DecidableEq ι] (a x : ι → V)
    (f : OccKey V ι K (nbMax c0) → ℝ) :
    ∑ p ∈ occOmega G d c0 K R0 O W a x, f p =
      ∑ i : ι, ((∑ p ∈ batchKeys G d c0 K R0 O W a x i, f p) +
        (∑ p ∈ finKeys G d c0 K R0 O W a x i, f p)) := by
  unfold occOmega
  rw [Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun i _ => Finset.sum_union ?_
    rw [Finset.disjoint_left]
    intro p h1 h2
    have hb := (batchKeys_fst G d c0 K R0 O W a x i p h1).2
    have hf := (finKeys_fst G d c0 K R0 O W a x i p h2).2
    rw [hf] at hb; simp at hb
  · intro i₁ _ i₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro p h1 h2
    have e1 : p.1 = i₁ := by
      rcases Finset.mem_union.1 h1 with h | h
      · exact (batchKeys_fst G d c0 K R0 O W a x i₁ p h).1
      · exact (finKeys_fst G d c0 K R0 O W a x i₁ p h).1
    have e2 : p.1 = i₂ := by
      rcases Finset.mem_union.1 h2 with h | h
      · exact (batchKeys_fst G d c0 K R0 O W a x i₂ p h).1
      · exact (finKeys_fst G d c0 K R0 O W a x i₂ p h).1
    exact hne (e1.symm.trans e2)

private lemma key_batch_spec {d : ℕ} (hd : 2 ≤ d)
    {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v ≤ d + 1) (sl : Walks.SlotLabel G d) (P : SCBatches.HBProv d)
    (lam : V → ℝ) {c0 : ℝ} (hc0 : 0 < c0) (hc0_h : c0 ≤ 1 / 2)
    {K R0 : ℕ} (hR0_2 : 2 ≤ R0) (O : Finset V) {W : V → ℝ} (hW_nn : ∀ z, 0 ≤ W z)
    {ι : Type} {a x : ι → V} (hdart : ∀ i, G.Adj (a i) (x i))
    {Cs_c Cs c3 C3 Cbias ζ ε C_c C : ℝ} {Kt Cp_c Cp : ℕ}
    (hCs_ge_c : Cs_c ≤ Cs) (hCs_ge_B : ((3 * Bc c0 K + 3 : ℕ) : ℝ) * c0 + 1 ≤ Cs)
    (hC_nn : 0 ≤ C) (hC_ge_c : C_c ≤ C) (hCp_ge_c : Cp_c ≤ Cp)
    (tlBat : ι → RPar K (nbMax c0) → ℕ → List V → List V → List (Tst V d))
    (tlFin : ι → RPar K (nbMax c0) → List V → List V → List (Tst V d))
    (i : ι) (θ : RPar K (nbMax c0)) (k : ℕ) (u γ_in : List V)
    (hp : (i, θ, some k, u, γ_in) ∈ batchKeys G d c0 K R0 O W a x i)
    (htl : (∀ t ∈ tlBat i θ k u γ_in, TstOK G d lam c3 C3 Cbias Kt t ∧
        (t.sc : ℝ) ≤ Cs_c * ((SCCutsPre.rx G d W (x i) : ℝ) + 1) ∧
        ∃ y ∈ u ++ γ_in.tail, y = t.hd ∨ G.Adj y t.hd) ∧
      (∀ s : ℕ, ((((tlBat i θ k u γ_in).filter (fun t => t.sc = s)).length : ℕ) : ℝ) ≤
        C_c * (1 + (s : ℝ)) ^ Cp_c) ∧
      (∀ σ : V → Bool, 0 < SCProb.hcMu G lam σ →
        let R := Rsc G d c0 W (x i)
        let st := (batAt R θ k).start
        let r := vtx (x i) u st
        let n0 := st + (γ_in.length - 1)
        let j := jointCancel u γ_in
        |((d : ℝ)⁻¹) ^ st * fieldBat G d sl P lam R θ (a i) (x i) u k σ (γ_in.getLastD r)| ≤
          C_c * (d : ℝ) ^ (-(1 - ζ) * (n0 : ℝ)) ∧
        |((d : ℝ)⁻¹) ^ st * fieldBat G d sl P lam R θ (a i) (x i) u k σ (γ_in.getLastD r)| ≤
          C_c * (d : ℝ) ^ (-(n0 : ℝ) + ε * (j : ℝ)) *
            bfac ε (SCProb.hcMu G lam) (tlBat i θ k u γ_in) σ)) :
    let o := mkOcc G d sl P lam c0 K W a x tlBat tlFin (i, θ, some k, u, γ_in)
    o.rd ∈ Walks.pfrom G (x i) ∧ (∀ y ∈ o.rd.tail, y ∉ O) ∧
    o.rd.length + 2 * o.jj = o.wk.length ∧
    (o.wk.length : ℝ) ≤ Cs * ((SCCutsPre.rx G d W (x i) : ℝ) + 1) ∧ 0 ≤ o.pr ∧
    (∀ σ, 0 < SCProb.hcMu G lam σ →
      |o.e σ| ≤ o.pr * C * (d : ℝ) ^ (-(1 - ζ) * ((o.wk.length : ℝ) - 1)) ∧
      |o.e σ| ≤ o.pr * C * (d : ℝ) ^ (-((o.wk.length : ℝ) - 1) + ε * (o.jj : ℝ)) *
        bfac ε (SCProb.hcMu G lam) o.tl σ) ∧
    (∀ t ∈ o.tl, TstOK G d lam c3 C3 Cbias Kt t ∧
      (t.sc : ℝ) ≤ Cs * ((SCCutsPre.rx G d W (x i) : ℝ) + 1) ∧
      ∃ y ∈ u ++ γ_in.tail, y = t.hd ∨ G.Adj y t.hd) ∧
    (∀ s : ℕ, (((o.tl.filter (fun t => t.sc = s)).length : ℕ) : ℝ) ≤ C * (1 + (s : ℝ)) ^ Cp) ∧
    γ_in.length - 1 ≤ (2 * Bc c0 K + 3) * SCCutsPre.rx G d W (x i) := by
  dsimp only
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  obtain ⟨hR0i, hθ, hk, hu, hlv, hγin⟩ := (mem_batchKeys G d c0 K R0 O W a x i θ k u γ_in).1 hp
  set R := Rsc G d c0 W (x i) with hRdef
  set st := (batAt R θ k).start with hstdef
  have hR2 : 2 ≤ R := hR0_2.trans hR0i
  have hR1 : 1 ≤ R := by omega
  have hbp := bInt_props G hc0 hR1 hθ (hdart i) hk hu hlv
  have hulen : u.length = st + 1 := ((mem_rtPre_iff G).1 hu).2.2.2.1
  have hulast : u.getLastD (x i) = vtx (x i) u st := by
    rw [getLastD_eq_getElem_of_length (x i) hulen, vtx_eq_getElem (by omega)]
  have hrp := redPath_props G hbp.1 hbp.2.1 (hulast.symm ▸ hγin)
  have hred_ip : redPath u γ_in ∈ ipath G (bInt G R θ (a i) (x i) u k) (x i) := hrp.2.2.1
  have hred_pf : redPath u γ_in ∈ Walks.pfrom G (x i) := (Finset.mem_filter.1 hred_ip).1
  have hred_len_ub : (redPath u γ_in).length ≤ st + 3 * R := hbp.2.2.1 _ hred_ip
  have hst_le_tot : st ≤ totLen θ := by
    rw [hstdef, ← batEnd_lt R θ hk]; exact batEnd_le_totLen hc0 hR1 hθ (le_of_lt hk)
  have htot_le : totLen θ ≤ Bc c0 K * R := totLen_le_Bc hc0 hR1 hθ
  have hj_le_st : jointCancel u γ_in ≤ st := by have := hrp.1; omega
  have hγin_ne : γ_in ≠ [] := Walks.ne_nil_of_head ((mem_ipath_iff G).1 hγin).1
  have hγin_pos : 1 ≤ γ_in.length := List.length_pos_of_ne_nil hγin_ne
  have hred_len_eq : (redPath u γ_in).length + 2 * jointCancel u γ_in = (u ++ γ_in.tail).length :=
    hrp.2.2.2.2.1
  have hwk_len : (u ++ γ_in.tail).length = st + γ_in.length := by
    rw [List.length_append, List.length_tail, hulen]; omega
  have hγin_len_ub : γ_in.length ≤ 2 * st + 3 * R := by omega
  have hwk_len_ub : (u ++ γ_in.tail).length ≤ (3 * Bc c0 K + 3) * R := by nlinarith
  have hR_le_rx : (R : ℝ) ≤ c0 * (SCCutsPre.rx G d W (x i) : ℝ) :=
    Rsc_le_c0_mul_rx hd G hdeg hc0 hW_nn (x i) hR2
  have hR_le_rx_nat : R ≤ SCCutsPre.rx G d W (x i) :=
    Rsc_le_rx_of_le_half hd G hdeg hc0 hc0_h hW_nn (x i) hR2
  have hwk_cs : ((u ++ γ_in.tail).length : ℝ) ≤ Cs * ((SCCutsPre.rx G d W (x i) : ℝ) + 1) := by
    have h1 : ((u ++ γ_in.tail).length : ℝ) ≤ ((3 * Bc c0 K + 3 : ℕ) : ℝ) * (R : ℝ) := by
      exact_mod_cast hwk_len_ub
    have h2 : ((3 * Bc c0 K + 3 : ℕ) : ℝ) * (R : ℝ) ≤
        ((3 * Bc c0 K + 3 : ℕ) : ℝ) * (c0 * (SCCutsPre.rx G d W (x i) : ℝ)) :=
      mul_le_mul_of_nonneg_left hR_le_rx (Nat.cast_nonneg _)
    have hrx0 : (0 : ℝ) ≤ (SCCutsPre.rx G d W (x i) : ℝ) := Nat.cast_nonneg _
    nlinarith
  have havoid_tail : ∀ y ∈ (redPath u γ_in).tail, y ∉ O := by
    intro y hy
    have h1 := (mem_ipath_iff G).1 hred_ip
    have hne : redPath u γ_in ≠ [] := Walks.ne_nil_of_head h1.1
    have hne_x : y ≠ x i := by
      cases hrl : redPath u γ_in with
      | nil => exact absurd hrl hne
      | cons a rest =>
        rw [hrl] at h1 hy
        simp only [List.head?_cons, Option.some.injEq] at h1
        simp only [List.tail_cons] at hy
        intro hxy; subst hxy
        exact (List.nodup_cons.1 h1.2.1).1 (h1.1 ▸ hy)
    exact hbp.2.2.2 y (h1.2.2.2 y (List.mem_of_mem_tail hy)) hne_x
  have hpr_nn : 0 ≤ ((parSet c0 K R).card : ℝ)⁻¹ := inv_nonneg.2 (Nat.cast_nonneg _)
  have hwk_sub : ((u ++ γ_in.tail).length : ℝ) - 1 = ((st + (γ_in.length - 1) : ℕ) : ℝ) := by
    rw [hwk_len]; push_cast [hγin_pos]; ring
  refine ⟨hred_pf, havoid_tail, hred_len_eq, hwk_cs, hpr_nn, ?_, ?_, ?_, ?_⟩
  · intro σ hσ
    have hbd := htl.2.2 σ hσ
    dsimp only [mkOcc]
    rw [abs_mul, abs_of_nonneg hpr_nn, hwk_sub]
    constructor
    · refine (mul_le_mul_of_nonneg_left hbd.1 hpr_nn).trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hC_ge_c (Real.rpow_nonneg hd0.le _)) hpr_nn
    · have hbf_nn := bfac_nonneg ε (SCProb.hcMu G lam) (tlBat i θ k u γ_in) σ
      refine (mul_le_mul_of_nonneg_left hbd.2 hpr_nn).trans ?_
      have hL : ((parSet c0 K R).card : ℝ)⁻¹ *
            (C_c * (d : ℝ) ^ (-((st + (γ_in.length - 1) : ℕ) : ℝ) +
              ε * (jointCancel u γ_in : ℝ)) *
              bfac ε (SCProb.hcMu G lam) (tlBat i θ k u γ_in) σ) =
          (((parSet c0 K R).card : ℝ)⁻¹ * C_c) *
            ((d : ℝ) ^ (-((st + (γ_in.length - 1) : ℕ) : ℝ) +
              ε * (jointCancel u γ_in : ℝ)) *
              bfac ε (SCProb.hcMu G lam) (tlBat i θ k u γ_in) σ) := by ring
      have hR : (((parSet c0 K R).card : ℝ)⁻¹ * C) *
            ((d : ℝ) ^ (-((st + (γ_in.length - 1) : ℕ) : ℝ) +
              ε * (jointCancel u γ_in : ℝ)) *
              bfac ε (SCProb.hcMu G lam) (tlBat i θ k u γ_in) σ) =
          ((parSet c0 K R).card : ℝ)⁻¹ * C *
            (d : ℝ) ^ (-((st + (γ_in.length - 1) : ℕ) : ℝ) +
              ε * (jointCancel u γ_in : ℝ)) *
            bfac ε (SCProb.hcMu G lam) (tlBat i θ k u γ_in) σ := by ring
      rw [hL, ← hR]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hC_ge_c hpr_nn)
        (mul_nonneg (Real.rpow_nonneg hd0.le _) hbf_nn)
  · intro t ht
    have h1 := htl.1 t ht
    exact ⟨h1.1, h1.2.1.trans (mul_le_mul_of_nonneg_right hCs_ge_c (by positivity)), h1.2.2⟩
  · intro s
    have h1 := htl.2.1 s
    have h1s : (1 : ℝ) ≤ 1 + (s : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) s]
    exact h1.trans (mul_le_mul hC_ge_c (pow_le_pow_right₀ h1s hCp_ge_c) (by positivity) hC_nn)
  · have h1 : γ_in.length - 1 ≤ (2 * Bc c0 K + 3) * R :=
      (Nat.sub_le _ _).trans (by nlinarith)
    exact h1.trans (Nat.mul_le_mul_left _ hR_le_rx_nat)

private lemma key_fin_spec {d : ℕ} (hd : 2 ≤ d)
    {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v ≤ d + 1) (sl : Walks.SlotLabel G d) (P : SCBatches.HBProv d)
    (lam : V → ℝ) {c0 : ℝ} (hc0 : 0 < c0) (hc0_h : c0 ≤ 1 / 2)
    {K R0 : ℕ} (hR0_2 : 2 ≤ R0) (O : Finset V) {W : V → ℝ} (hW_nn : ∀ z, 0 ≤ W z)
    {ι : Type} {a x : ι → V} (hdart : ∀ i, G.Adj (a i) (x i))
    {Cs_c Cs c3 C3 Cbias ζ ε C_c C : ℝ} {Kt Cp_c Cp : ℕ}
    (hCs_ge_c : Cs_c ≤ Cs) (hCs_ge_B : ((3 * Bc c0 K + 3 : ℕ) : ℝ) * c0 + 1 ≤ Cs)
    (hC_nn : 0 ≤ C) (hC_ge_c : C_c ≤ C) (hCp_ge_c : Cp_c ≤ Cp)
    (tlBat : ι → RPar K (nbMax c0) → ℕ → List V → List V → List (Tst V d))
    (tlFin : ι → RPar K (nbMax c0) → List V → List V → List (Tst V d))
    (i : ι) (θ : RPar K (nbMax c0)) (u γ_in : List V)
    (hp : (i, θ, none, u, γ_in) ∈ finKeys G d c0 K R0 O W a x i)
    (htl : (∀ t ∈ tlFin i θ u γ_in, TstOK G d lam c3 C3 Cbias Kt t ∧
        (t.sc : ℝ) ≤ Cs_c * ((SCCutsPre.rx G d W (x i) : ℝ) + 1) ∧
        ∃ y ∈ u ++ γ_in.tail, y = t.hd ∨ G.Adj y t.hd) ∧
      (∀ s : ℕ, ((((tlFin i θ u γ_in).filter (fun t => t.sc = s)).length : ℕ) : ℝ) ≤
        C_c * (1 + (s : ℝ)) ^ Cp_c) ∧
      (∀ σ : V → Bool, 0 < SCProb.hcMu G lam σ →
        let R := Rsc G d c0 W (x i)
        let st := totLen θ
        let r := vtx (x i) u st
        let n0 := st + (γ_in.length - 1)
        |((d : ℝ)⁻¹) ^ st * fieldFin G d sl P lam R θ (a i) (x i) u σ (γ_in.getLastD r)| ≤
          C_c * (d : ℝ) ^ (-(1 - ζ) * (n0 : ℝ)) ∧
        |((d : ℝ)⁻¹) ^ st * fieldFin G d sl P lam R θ (a i) (x i) u σ (γ_in.getLastD r)| ≤
          C_c * (d : ℝ) ^ (-(n0 : ℝ)) *
            bfac ε (SCProb.hcMu G lam) (tlFin i θ u γ_in) σ)) :
    let o := mkOcc G d sl P lam c0 K W a x tlBat tlFin (i, θ, none, u, γ_in)
    o.rd ∈ Walks.pfrom G (x i) ∧ (∀ y ∈ o.rd.tail, y ∉ O) ∧
    o.rd.length + 2 * o.jj = o.wk.length ∧
    (o.wk.length : ℝ) ≤ Cs * ((SCCutsPre.rx G d W (x i) : ℝ) + 1) ∧ 0 ≤ o.pr ∧
    (∀ σ, 0 < SCProb.hcMu G lam σ →
      |o.e σ| ≤ o.pr * C * (d : ℝ) ^ (-(1 - ζ) * ((o.wk.length : ℝ) - 1)) ∧
      |o.e σ| ≤ o.pr * C * (d : ℝ) ^ (-((o.wk.length : ℝ) - 1) + ε * (o.jj : ℝ)) *
        bfac ε (SCProb.hcMu G lam) o.tl σ) ∧
    (∀ t ∈ o.tl, TstOK G d lam c3 C3 Cbias Kt t ∧
      (t.sc : ℝ) ≤ Cs * ((SCCutsPre.rx G d W (x i) : ℝ) + 1) ∧
      ∃ y ∈ u ++ γ_in.tail, y = t.hd ∨ G.Adj y t.hd) ∧
    (∀ s : ℕ, (((o.tl.filter (fun t => t.sc = s)).length : ℕ) : ℝ) ≤ C * (1 + (s : ℝ)) ^ Cp) ∧
    γ_in.length - 1 ≤ (2 * Bc c0 K + 3) * SCCutsPre.rx G d W (x i) := by
  dsimp only
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  obtain ⟨hR0i, hθ, hu, hok, hcf, hγin⟩ := (mem_finKeys G d c0 K R0 O W a x i θ u γ_in).1 hp
  set R := Rsc G d c0 W (x i) with hRdef
  set st := totLen θ with hstdef
  have hR2 : 2 ≤ R := hR0_2.trans hR0i
  have hR1 : 1 ≤ R := by omega
  have hfp := (finInt_props G hc0 hR1 hθ (hdart i) hu hok hcf).1 γ_in hγin
  have hulen : u.length = st + 1 := ((mem_rtPre_iff G).1 hu).2.2.2.1
  have hγin_ne : γ_in ≠ [] := Walks.ne_nil_of_head ((mem_ipath_iff G).1 hγin).1
  have hγin_pos : 1 ≤ γ_in.length := List.length_pos_of_ne_nil hγin_ne
  have htot_le : st ≤ Bc c0 K * R := totLen_le_Bc hc0 hR1 hθ
  have hwk_len : (u ++ γ_in.tail).length = st + γ_in.length := by
    rw [List.length_append, List.length_tail, hulen]; omega
  have hwk_len_ub : (u ++ γ_in.tail).length ≤ (3 * Bc c0 K + 3) * R := by
    have := hfp.2.2.1; nlinarith
  have hR_le_rx : (R : ℝ) ≤ c0 * (SCCutsPre.rx G d W (x i) : ℝ) :=
    Rsc_le_c0_mul_rx hd G hdeg hc0 hW_nn (x i) hR2
  have hR_le_rx_nat : R ≤ SCCutsPre.rx G d W (x i) :=
    Rsc_le_rx_of_le_half hd G hdeg hc0 hc0_h hW_nn (x i) hR2
  have hwk_cs : ((u ++ γ_in.tail).length : ℝ) ≤ Cs * ((SCCutsPre.rx G d W (x i) : ℝ) + 1) := by
    have h1 : ((u ++ γ_in.tail).length : ℝ) ≤ ((3 * Bc c0 K + 3 : ℕ) : ℝ) * (R : ℝ) := by
      exact_mod_cast hwk_len_ub
    have h2 : ((3 * Bc c0 K + 3 : ℕ) : ℝ) * (R : ℝ) ≤
        ((3 * Bc c0 K + 3 : ℕ) : ℝ) * (c0 * (SCCutsPre.rx G d W (x i) : ℝ)) :=
      mul_le_mul_of_nonneg_left hR_le_rx (Nat.cast_nonneg _)
    have hrx0 : (0 : ℝ) ≤ (SCCutsPre.rx G d W (x i) : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hpr_nn : 0 ≤ ((parSet c0 K R).card : ℝ)⁻¹ := inv_nonneg.2 (Nat.cast_nonneg _)
  have hwk_sub : ((u ++ γ_in.tail).length : ℝ) - 1 = ((st + (γ_in.length - 1) : ℕ) : ℝ) := by
    rw [hwk_len]; push_cast [hγin_pos]; ring
  refine ⟨(Finset.mem_filter.1 hfp.1).1, hfp.2.2.2, by simp [mkOcc], hwk_cs, hpr_nn,
    ?_, ?_, ?_, ?_⟩
  · intro σ hσ
    have hbd := htl.2.2 σ hσ
    dsimp only [mkOcc]
    rw [abs_mul, abs_of_nonneg hpr_nn, hwk_sub]
    simp only [Nat.cast_zero, mul_zero, add_zero]
    constructor
    · refine (mul_le_mul_of_nonneg_left hbd.1 hpr_nn).trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hC_ge_c (Real.rpow_nonneg hd0.le _)) hpr_nn
    · have hbf_nn := bfac_nonneg ε (SCProb.hcMu G lam) (tlFin i θ u γ_in) σ
      refine (mul_le_mul_of_nonneg_left hbd.2 hpr_nn).trans ?_
      have hL : ((parSet c0 K R).card : ℝ)⁻¹ *
            (C_c * (d : ℝ) ^ (-((st + (γ_in.length - 1) : ℕ) : ℝ)) *
              bfac ε (SCProb.hcMu G lam) (tlFin i θ u γ_in) σ) =
          (((parSet c0 K R).card : ℝ)⁻¹ * C_c) *
            ((d : ℝ) ^ (-((st + (γ_in.length - 1) : ℕ) : ℝ)) *
              bfac ε (SCProb.hcMu G lam) (tlFin i θ u γ_in) σ) := by ring
      have hR : (((parSet c0 K R).card : ℝ)⁻¹ * C) *
            ((d : ℝ) ^ (-((st + (γ_in.length - 1) : ℕ) : ℝ)) *
              bfac ε (SCProb.hcMu G lam) (tlFin i θ u γ_in) σ) =
          ((parSet c0 K R).card : ℝ)⁻¹ * C *
            (d : ℝ) ^ (-((st + (γ_in.length - 1) : ℕ) : ℝ)) *
            bfac ε (SCProb.hcMu G lam) (tlFin i θ u γ_in) σ := by ring
      rw [hL, ← hR]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hC_ge_c hpr_nn)
        (mul_nonneg (Real.rpow_nonneg hd0.le _) hbf_nn)
  · intro t ht
    have h1 := htl.1 t ht
    exact ⟨h1.1, h1.2.1.trans (mul_le_mul_of_nonneg_right hCs_ge_c (by positivity)), h1.2.2⟩
  · intro s
    have h1 := htl.2.1 s
    have h1s : (1 : ℝ) ≤ 1 + (s : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) s]
    exact h1.trans (mul_le_mul hC_ge_c (pow_le_pow_right₀ h1s hCp_ge_c) (by positivity) hC_nn)
  · have h1 : γ_in.length - 1 ≤ (2 * Bc c0 K + 3) * R :=
      (Nat.sub_le _ _).trans (hfp.2.2.1.trans (by nlinarith))
    exact h1.trans (Nat.mul_le_mul_left _ hR_le_rx_nat)

private lemma occ_decomp_le {d : ℕ} {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (sl : Walks.SlotLabel G d) (P : SCBatches.HBProv d)
    (lam : V → ℝ) {c0 : ℝ} (hc0 : 0 < c0) {K R0 : ℕ} (hR0_2 : 2 ≤ R0)
    (O : Finset V) (W : V → ℝ) {ι : Type} [Fintype ι] [DecidableEq ι]
    {a x : ι → V} (hdart : ∀ i, G.Adj (a i) (x i))
    (tlBat : ι → RPar K (nbMax c0) → ℕ → List V → List V → List (Tst V d))
    (tlFin : ι → RPar K (nbMax c0) → List V → List V → List (Tst V d))
    (σ : V → Bool) (i : ι) (γ : List V) (hγpf : γ ∈ Walks.pfrom G (x i)) :
    let Ω := occOmega G d c0 K R0 O W a x
    let e := Ω.equivFin.symm
    let oc := fun o => mkOcc G d sl P lam c0 K W a x tlBat tlFin (e o).1
    |rowCoef G d sl P lam c0 K R0 W O (a i) (x i) γ σ| ≤
      ∑ o ∈ (univ : Finset (Fin Ω.card)).filter (fun o => (e o).1.1 = i ∧ (oc o).rd = γ),
        |(oc o).e σ| := by
  dsimp only
  set Ω := occOmega G d c0 K R0 O W a x
  set occ := mkOcc G d sl P lam c0 K W a x tlBat tlFin
  rw [sum_equiv_occOmega Ω (fun p => p.1 = i ∧ (occ p).rd = γ) (fun p => |(occ p).e σ|)]
  rw [Finset.sum_filter, sum_occOmega]
  have hsingle_i : ∑ i' : ι, ((∑ p ∈ batchKeys G d c0 K R0 O W a x i',
        if p.1 = i ∧ (occ p).rd = γ then |(occ p).e σ| else 0) +
      (∑ p ∈ finKeys G d c0 K R0 O W a x i',
        if p.1 = i ∧ (occ p).rd = γ then |(occ p).e σ| else 0)) =
      (∑ p ∈ batchKeys G d c0 K R0 O W a x i, if (occ p).rd = γ then |(occ p).e σ| else 0) +
      (∑ p ∈ finKeys G d c0 K R0 O W a x i, if (occ p).rd = γ then |(occ p).e σ| else 0) := by
    rw [Finset.sum_eq_single i]
    · congr 1
      · exact Finset.sum_congr rfl fun p hp => by
          simp [(batchKeys_fst G d c0 K R0 O W a x i p hp).1]
      · exact Finset.sum_congr rfl fun p hp => by
          simp [(finKeys_fst G d c0 K R0 O W a x i p hp).1]
    · intro i' _ hne
      have h1 : (∑ p ∈ batchKeys G d c0 K R0 O W a x i',
          if p.1 = i ∧ (occ p).rd = γ then |(occ p).e σ| else 0) = 0 :=
        Finset.sum_eq_zero fun p hp =>
          if_neg fun h => hne ((batchKeys_fst G d c0 K R0 O W a x i' p hp).1.symm.trans h.1)
      have h2 : (∑ p ∈ finKeys G d c0 K R0 O W a x i',
          if p.1 = i ∧ (occ p).rd = γ then |(occ p).e σ| else 0) = 0 :=
        Finset.sum_eq_zero fun p hp =>
          if_neg fun h => hne ((finKeys_fst G d c0 K R0 O W a x i' p hp).1.symm.trans h.1)
      rw [h1, h2, add_zero]
    · intro h; exact absurd (Finset.mem_univ i) h
  rw [hsingle_i]
  unfold rowCoef
  by_cases hRlt : Rsc G d c0 W (x i) < R0
  · rw [if_pos hRlt, abs_zero]
    exact add_nonneg
      (Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity)
      (Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity)
  · rw [if_neg hRlt]
    have hR0i : R0 ≤ Rsc G d c0 W (x i) := le_of_not_gt hRlt
    set R := Rsc G d c0 W (x i) with hRdef
    have hR1 : 1 ≤ R := by omega
    set pr := ((parSet c0 K R).card : ℝ)⁻¹ with hprdef
    have hpr_nn : 0 ≤ pr := inv_nonneg.2 (Nat.cast_nonneg _)
    rw [sum_batchKeys, sum_finKeys, if_pos hR0i, if_pos hR0i]
    unfold avgPar rowCoefPar
    rw [abs_mul, abs_of_nonneg hpr_nn]
    refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hpr_nn).trans ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun θ hθ => ?_
    refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) hpr_nn).trans ?_
    rw [mul_add]
    refine add_le_add ?_ ?_
    · refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hpr_nn).trans ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k hk => ?_
      have hkn : k < nBat R θ := Finset.mem_range.1 hk
      refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hpr_nn).trans ?_
      rw [Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_le_sum fun u hu => ?_
      by_cases hlv : liveAt G d c0 W O R θ (a i) (x i) u k
      · rw [if_pos hlv, if_pos hlv]
        unfold liftG
        by_cases hγI : ∀ y ∈ γ, y ∈ bInt G R θ (a i) (x i) u k
        · rw [if_pos ⟨hγpf, hγI⟩]
          have hbp := bInt_props G hc0 hR1 hθ (hdart i) hkn hu hlv
          have hγip : γ ∈ ipath G (bInt G R θ (a i) (x i) u k) (x i) :=
            Finset.mem_filter.2 ⟨hγpf, hγI⟩
          have hulen : u.length = (batAt R θ k).start + 1 := ((mem_rtPre_iff G).1 hu).2.2.2.1
          have hulast : u.getLastD (x i) = vtx (x i) u (batAt R θ k).start := by
            rw [getLastD_eq_getElem_of_length (x i) hulen, vtx_eq_getElem (by omega)]
          obtain ⟨γ_in, hγ_in_mem, hred_eq⟩ := redPath_surj G hbp.1 hbp.2.1 hγip
          have hγ_in' : γ_in ∈ ipath G (bInt G R θ (a i) (x i) u k)
              (vtx (x i) u (batAt R θ k).start) := hulast ▸ hγ_in_mem
          have hrp := redPath_props G hbp.1 hbp.2.1 hγ_in_mem
          have hlast_eq : γ_in.getLastD (vtx (x i) u (batAt R θ k).start) = γ.getLastD (x i) := by
            rw [← hulast, ← hrp.2.2.2.1, hred_eq]
          have hle_single := Finset.single_le_sum
            (f := fun γ' => if (occ (i, θ, some k, u, γ')).rd = γ then
              |(occ (i, θ, some k, u, γ')).e σ| else 0)
            (fun _ _ => by split_ifs <;> positivity) hγ_in'
          have hterm : (if (occ (i, θ, some k, u, γ_in)).rd = γ then
              |(occ (i, θ, some k, u, γ_in)).e σ| else 0) =
              pr * |((d : ℝ)⁻¹) ^ (batAt R θ k).start *
                fieldBat G d sl P lam R θ (a i) (x i) u k σ (γ.getLastD (x i))| := by
            change (if redPath u γ_in = γ then
              |pr * (((d : ℝ)⁻¹) ^ (batAt R θ k).start *
                fieldBat G d sl P lam R θ (a i) (x i) u k σ
                  (γ_in.getLastD (vtx (x i) u (batAt R θ k).start)))| else 0) = _
            rw [if_pos hred_eq, hlast_eq, abs_mul, abs_of_nonneg hpr_nn]
          rw [← hterm]; exact hle_single
        · rw [if_neg (fun h => hγI h.2), mul_zero, abs_zero, mul_zero]
          exact Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
      · rw [if_neg hlv, if_neg hlv, mul_zero, abs_zero, mul_zero]
    · refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hpr_nn).trans ?_
      rw [Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_le_sum fun u hu => ?_
      by_cases hlive : okBef G d c0 W O R θ (a i) (x i) u (nBat R θ) ∧
          chkFin G d c0 W O R θ (a i) (x i) u
      · rw [if_pos hlive, if_pos hlive]
        unfold liftG
        by_cases hγI : ∀ y ∈ γ, y ∈ u.toFinset ∪ finInt G R θ (a i) (x i) u
        · rw [if_pos ⟨hγpf, hγI⟩]
          by_cases hlastF : γ.getLastD (x i) ∈ finInt G R θ (a i) (x i) u
          · have hγip : γ ∈ ipath G (u.toFinset ∪ finInt G R θ (a i) (x i) u) (x i) :=
              Finset.mem_filter.2 ⟨hγpf, hγI⟩
            have hfp := finInt_props G hc0 hR1 hθ (hdart i) hu hlive.1 hlive.2
            obtain ⟨γ_in, hγ_in_mem, hcat_eq⟩ := hfp.2 γ hγip hlastF
            have hlast_eq : γ_in.getLastD (vtx (x i) u (totLen θ)) = γ.getLastD (x i) := by
              rw [← (hfp.1 γ_in hγ_in_mem).2.1, hcat_eq]
            have hle_single := Finset.single_le_sum
              (f := fun γ' => if (occ (i, θ, none, u, γ')).rd = γ then
                |(occ (i, θ, none, u, γ')).e σ| else 0)
              (fun _ _ => by split_ifs <;> positivity) hγ_in_mem
            have hterm : (if (occ (i, θ, none, u, γ_in)).rd = γ then
                |(occ (i, θ, none, u, γ_in)).e σ| else 0) =
                pr * |((d : ℝ)⁻¹) ^ (totLen θ) *
                  fieldFin G d sl P lam R θ (a i) (x i) u σ (γ.getLastD (x i))| := by
              change (if u ++ γ_in.tail = γ then
                |pr * (((d : ℝ)⁻¹) ^ (totLen θ) *
                  fieldFin G d sl P lam R θ (a i) (x i) u σ
                    (γ_in.getLastD (vtx (x i) u (totLen θ))))| else 0) = _
              rw [if_pos hcat_eq, hlast_eq, abs_mul, abs_of_nonneg hpr_nn]
            rw [← hterm]; exact hle_single
          · rw [fieldFin_eq_zero_of_not_mem G sl P lam R θ (a i) (x i) u σ hlastF,
              mul_zero, abs_zero, mul_zero]
            exact Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
        · rw [if_neg (fun h => hγI h.2), mul_zero, abs_zero, mul_zero]
          exact Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
      · rw [if_neg hlive, if_neg hlive, mul_zero, abs_zero, mul_zero]

private lemma occ_insertion_le {d : ℕ} (hd : 2 ≤ d)
    {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v ≤ d + 1) (sl : Walks.SlotLabel G d) (P : SCBatches.HBProv d)
    (lam : V → ℝ) {c0 : ℝ} (hc0 : 0 < c0) (hc0_h : c0 ≤ 1 / 2)
    {K R0 : ℕ} (hR0_2 : 2 ≤ R0) (O : Finset V) (W : V → ℝ)
    {ι : Type} [Fintype ι] [DecidableEq ι] {a x : ι → V} (hdart : ∀ i, G.Adj (a i) (x i))
    {ε0 C : ℝ} (hε0h : ε0 ≤ 1 / 2) (hC_nn : 0 ≤ C)
    (hC_ge_ins : ((K * nbMax c0 : ℕ) : ℝ) * 4 + 1 ≤ C)
    (tlBat : ι → RPar K (nbMax c0) → ℕ → List V → List V → List (Tst V d))
    (tlFin : ι → RPar K (nbMax c0) → List V → List V → List (Tst V d))
    (i : ι) (γ : List V) :
    let Ω := occOmega G d c0 K R0 O W a x
    let e := Ω.equivFin.symm
    let oc := fun o => mkOcc G d sl P lam c0 K W a x tlBat tlFin (e o).1
    ∑ o ∈ (univ : Finset (Fin Ω.card)).filter (fun o => (e o).1.1 = i ∧ (oc o).rd = γ),
      (oc o).pr * (d : ℝ) ^ (-(((oc o).wk.length : ℝ) - 1) + ε0 * ((oc o).jj : ℝ)) ≤
      C * ((d : ℝ)⁻¹) ^ (γ.length - 1) := by
  dsimp only
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  set Ω := occOmega G d c0 K R0 O W a x
  set occ := mkOcc G d sl P lam c0 K W a x tlBat tlFin
  let wt : OccKey V ι K (nbMax c0) → ℝ := fun p =>
    (occ p).pr * (d : ℝ) ^ (-(((occ p).wk.length : ℝ) - 1) + ε0 * ((occ p).jj : ℝ))
  rw [sum_equiv_occOmega Ω (fun p => p.1 = i ∧ (occ p).rd = γ) wt]
  rw [Finset.sum_filter, sum_occOmega]
  have hsingle_i : ∑ i' : ι, ((∑ p ∈ batchKeys G d c0 K R0 O W a x i',
        if p.1 = i ∧ (occ p).rd = γ then wt p else 0) +
      (∑ p ∈ finKeys G d c0 K R0 O W a x i',
        if p.1 = i ∧ (occ p).rd = γ then wt p else 0)) =
      (∑ p ∈ batchKeys G d c0 K R0 O W a x i, if (occ p).rd = γ then wt p else 0) +
      (∑ p ∈ finKeys G d c0 K R0 O W a x i, if (occ p).rd = γ then wt p else 0) := by
    rw [Finset.sum_eq_single i]
    · congr 1
      · exact Finset.sum_congr rfl fun p hp => by
          simp [(batchKeys_fst G d c0 K R0 O W a x i p hp).1]
      · exact Finset.sum_congr rfl fun p hp => by
          simp [(finKeys_fst G d c0 K R0 O W a x i p hp).1]
    · intro i' _ hne
      have h1 : (∑ p ∈ batchKeys G d c0 K R0 O W a x i',
          if p.1 = i ∧ (occ p).rd = γ then wt p else 0) = 0 :=
        Finset.sum_eq_zero fun p hp =>
          if_neg fun h => hne ((batchKeys_fst G d c0 K R0 O W a x i' p hp).1.symm.trans h.1)
      have h2 : (∑ p ∈ finKeys G d c0 K R0 O W a x i',
          if p.1 = i ∧ (occ p).rd = γ then wt p else 0) = 0 :=
        Finset.sum_eq_zero fun p hp =>
          if_neg fun h => hne ((finKeys_fst G d c0 K R0 O W a x i' p hp).1.symm.trans h.1)
      rw [h1, h2, add_zero]
    · intro h; exact absurd (Finset.mem_univ i) h
  rw [hsingle_i]
  by_cases hγpf : γ ∈ Walks.pfrom G (x i)
  · by_cases hR0i : R0 ≤ Rsc G d c0 W (x i)
    · set R := Rsc G d c0 W (x i) with hRdef
      have hR1 : 1 ≤ R := by omega
      have hpar_ne : (parSet c0 K R).Nonempty := parSet_nonempty hc0 hc0_h hR1
      have hpar_pos : (0 : ℝ) < ((parSet c0 K R).card : ℝ) := by exact_mod_cast hpar_ne.card_pos
      set l := γ.length - 1 with hldef
      have hγne : γ ≠ [] := Walks.ne_nil_of_head (Walks.mem_pfrom.1 hγpf).1
      have hγpos : 1 ≤ γ.length := List.length_pos_of_ne_nil hγne
      have hγlen : γ.length = l + 1 := by omega
      rw [sum_batchKeys, sum_finKeys, if_pos hR0i, if_pos hR0i]
      have hθ_batch : ∀ θ ∈ parSet c0 K R,
          ∑ k ∈ range (nBat R θ),
            ∑ u ∈ (rtPre G (a i) (x i) (batAt R θ k).start).filter
                (fun u => liveAt G d c0 W O R θ (a i) (x i) u k),
              ∑ γ_in ∈ ipath G (bInt G R θ (a i) (x i) u k)
                  (vtx (x i) u (batAt R θ k).start),
                (if (occ (i, θ, some k, u, γ_in)).rd = γ then
                  (d : ℝ) ^ (-(((u ++ γ_in.tail).length : ℝ) - 1) + ε0 * (jointCancel u γ_in : ℝ))
                else 0) ≤
            ((K * nbMax c0 : ℕ) : ℝ) * 4 * ((d : ℝ)⁻¹) ^ l := by
        intro θ hθ
        have hnb : nBat R θ ≤ K * nbMax c0 := nBat_le hc0 hR1 hθ
        have hk_bound : ∀ k ∈ range (nBat R θ),
            ∑ u ∈ (rtPre G (a i) (x i) (batAt R θ k).start).filter
                (fun u => liveAt G d c0 W O R θ (a i) (x i) u k),
              ∑ γ_in ∈ ipath G (bInt G R θ (a i) (x i) u k)
                  (vtx (x i) u (batAt R θ k).start),
                (if (occ (i, θ, some k, u, γ_in)).rd = γ then
                  (d : ℝ) ^ (-(((u ++ γ_in.tail).length : ℝ) - 1) + ε0 * (jointCancel u γ_in : ℝ))
                else 0) ≤
              4 * ((d : ℝ)⁻¹) ^ l := by
          intro k hk
          have hkn : k < nBat R θ := Finset.mem_range.1 hk
          set st := (batAt R θ k).start with hstdef
          have hu_step : ∀ u ∈ (rtPre G (a i) (x i) st).filter
              (fun u => liveAt G d c0 W O R θ (a i) (x i) u k),
              ∑ γ_in ∈ ipath G (bInt G R θ (a i) (x i) u k) (vtx (x i) u st),
                (if (occ (i, θ, some k, u, γ_in)).rd = γ then
                  (d : ℝ) ^ (-(((u ++ γ_in.tail).length : ℝ) - 1) + ε0 * (jointCancel u γ_in : ℝ))
                else 0) ≤
              ∑ j ∈ range (st + 1),
                if u.take (st - j + 1) = γ.take (st - j + 1) then
                  ((d : ℝ)⁻¹) ^ l * (d : ℝ) ^ (-(2 - ε0) * (j : ℝ))
                else 0 := by
            intro u hu_flt
            obtain ⟨hu, hlv⟩ := Finset.mem_filter.1 hu_flt
            have hbp := bInt_props G hc0 hR1 hθ (hdart i) hkn hu hlv
            have hulen : u.length = st + 1 := ((mem_rtPre_iff G).1 hu).2.2.2.1
            have hulast : u.getLastD (x i) = vtx (x i) u st := by
              rw [getLastD_eq_getElem_of_length (x i) hulen, vtx_eq_getElem (by omega)]
            by_cases hex : ∃ γ_in ∈ ipath G (bInt G R θ (a i) (x i) u k) (vtx (x i) u st),
                redPath u γ_in = γ
            · obtain ⟨γ0, hγ0, hred0⟩ := hex
              have huniq : ∀ γ' ∈ ipath G (bInt G R θ (a i) (x i) u k) (vtx (x i) u st),
                  γ' ≠ γ0 → (if (occ (i, θ, some k, u, γ')).rd = γ then
                    (d : ℝ) ^ (-(((u ++ γ'.tail).length : ℝ) - 1) + ε0 * (jointCancel u γ' : ℝ))
                  else 0) = 0 := fun γ' hγ' hne => by
                change (if redPath u γ' = γ then _ else 0) = 0
                rw [if_neg]; intro hEq
                exact hne (redPath_inj G hbp.1 hbp.2.1 (hulast.symm ▸ hγ') (hulast.symm ▸ hγ0)
                  (hEq.trans hred0.symm))
              rw [Finset.sum_eq_single γ0 huniq (fun h => absurd hγ0 h)]
              change (if redPath u γ0 = γ then _ else 0) ≤ _
              rw [if_pos hred0]
              have hrp := redPath_props G hbp.1 hbp.2.1 (hulast.symm ▸ hγ0)
              set j := jointCancel u γ0 with hjdef
              have hj_le : j ≤ st := by simpa [hulen] using hrp.1
              have hj_mem : j ∈ range (st + 1) := Finset.mem_range.2 (by omega)
              have htk : u.take (st - j + 1) = γ.take (st - j + 1) := by
                have := hrp.2.2.2.2.2.1
                rw [hred0, hulen, Nat.add_sub_cancel] at this
                exact this.symm
              have hwk_eq : (u ++ γ0.tail).length = γ.length + 2 * j := by
                have := hrp.2.2.2.2.1; rw [hred0] at this; exact this.symm
              have hwt_eq : (d : ℝ) ^ (-(((u ++ γ0.tail).length : ℝ) - 1) + ε0 * (j : ℝ)) =
                  ((d : ℝ)⁻¹) ^ l * (d : ℝ) ^ (-(2 - ε0) * (j : ℝ)) := by
                rw [hwk_eq, hγlen]
                have hexp : -((((l + 1 + 2 * j : ℕ) : ℝ)) - 1) + ε0 * (j : ℝ) =
                    -(l : ℝ) + -(2 - ε0) * (j : ℝ) := by push_cast; ring
                rw [hexp, Real.rpow_add hd0, Real.rpow_neg hd0.le, Real.rpow_natCast, inv_pow]
              rw [hwt_eq]
              have hle := Finset.single_le_sum
                (f := fun j' => if u.take (st - j' + 1) = γ.take (st - j' + 1) then
                  ((d : ℝ)⁻¹) ^ l * (d : ℝ) ^ (-(2 - ε0) * (j' : ℝ)) else 0)
                (fun _ _ => by split_ifs <;> positivity) hj_mem
              simpa [htk] using hle
            · push Not at hex
              have hzero : ∑ γ_in ∈ ipath G (bInt G R θ (a i) (x i) u k) (vtx (x i) u st),
                  (if (occ (i, θ, some k, u, γ_in)).rd = γ then
                    (d : ℝ) ^ (-(((u ++ γ_in.tail).length : ℝ) - 1) + ε0 * (jointCancel u γ_in : ℝ))
                  else 0) = 0 :=
                Finset.sum_eq_zero fun γ_in hγ_in => if_neg (hex γ_in hγ_in)
              rw [hzero]
              exact Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
          refine (Finset.sum_le_sum hu_step).trans ?_
          calc (∑ u ∈ (rtPre G (a i) (x i) st).filter
                  (fun u => liveAt G d c0 W O R θ (a i) (x i) u k),
                ∑ j ∈ range (st + 1),
                  if u.take (st - j + 1) = γ.take (st - j + 1) then
                    ((d : ℝ)⁻¹) ^ l * (d : ℝ) ^ (-(2 - ε0) * (j : ℝ)) else 0)
              ≤ (∑ u ∈ rtPre G (a i) (x i) st, ∑ j ∈ range (st + 1),
                  if u.take (st - j + 1) = γ.take (st - j + 1) then
                    ((d : ℝ)⁻¹) ^ l * (d : ℝ) ^ (-(2 - ε0) * (j : ℝ)) else 0) :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                  (fun _ _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity)
            _ = ∑ j ∈ range (st + 1),
                  (((rtPre G (a i) (x i) st).filter
                    (fun u => u.take (st - j + 1) = γ.take (st - j + 1))).card : ℝ) *
                    (((d : ℝ)⁻¹) ^ l * (d : ℝ) ^ (-(2 - ε0) * (j : ℝ))) := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun j _ => ?_
                rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
            _ ≤ ∑ j ∈ range (st + 1),
                  ((d : ℝ) ^ j) * (((d : ℝ)⁻¹) ^ l * (d : ℝ) ^ (-(2 - ε0) * (j : ℝ))) := by
                refine Finset.sum_le_sum fun j hj => ?_
                have hcard := card_rtPre_take_eq_le G hdeg (hdart i) st j
                  (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)) (γ.take (st - j + 1))
                exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
            _ = ((d : ℝ)⁻¹) ^ l * ∑ j ∈ range (st + 1),
                  (d : ℝ) ^ j * (d : ℝ) ^ (-(2 - ε0) * (j : ℝ)) := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
            _ ≤ ((d : ℝ)⁻¹) ^ l * ∑ j ∈ range (st + 1), ((3 : ℝ) / 4) ^ j :=
                mul_le_mul_of_nonneg_left
                  (Finset.sum_le_sum fun j _ => rpow_cancel_le hd hε0h j) (by positivity)
            _ ≤ ((d : ℝ)⁻¹) ^ l * 4 :=
                mul_le_mul_of_nonneg_left (geom_sum_three_quarters (st + 1)) (by positivity)
            _ = 4 * ((d : ℝ)⁻¹) ^ l := by ring
        refine (Finset.sum_le_sum hk_bound).trans ?_
        calc ∑ _k ∈ range (nBat R θ), 4 * ((d : ℝ)⁻¹) ^ l
            = (nBat R θ : ℝ) * (4 * ((d : ℝ)⁻¹) ^ l) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          _ ≤ ((K * nbMax c0 : ℕ) : ℝ) * (4 * ((d : ℝ)⁻¹) ^ l) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hnb) (by positivity)
          _ = ((K * nbMax c0 : ℕ) : ℝ) * 4 * ((d : ℝ)⁻¹) ^ l := by ring
      have hθ_fin : ∀ θ ∈ parSet c0 K R,
          ∑ u ∈ (rtPre G (a i) (x i) (totLen θ)).filter
              (fun u => okBef G d c0 W O R θ (a i) (x i) u (nBat R θ) ∧
                chkFin G d c0 W O R θ (a i) (x i) u),
            ∑ γ_in ∈ ipath G (finInt G R θ (a i) (x i) u) (vtx (x i) u (totLen θ)),
              (if (occ (i, θ, none, u, γ_in)).rd = γ then
                (d : ℝ) ^ (-(((u ++ γ_in.tail).length : ℝ) - 1) + ε0 * ((0 : ℕ) : ℝ))
              else 0) ≤
            ((d : ℝ)⁻¹) ^ l := by
        intro θ hθ
        set st := totLen θ with hstdef
        set u0 := γ.take (st + 1) with hu0def
        have hu_zero : ∀ u ∈ (rtPre G (a i) (x i) st).filter
            (fun u => okBef G d c0 W O R θ (a i) (x i) u (nBat R θ) ∧
              chkFin G d c0 W O R θ (a i) (x i) u), u ≠ u0 →
            ∑ γ_in ∈ ipath G (finInt G R θ (a i) (x i) u) (vtx (x i) u st),
              (if (occ (i, θ, none, u, γ_in)).rd = γ then
                (d : ℝ) ^ (-(((u ++ γ_in.tail).length : ℝ) - 1) + ε0 * ((0 : ℕ) : ℝ))
              else 0) = 0 := by
          intro u hu_flt hne
          have hulen : u.length = st + 1 :=
            ((mem_rtPre_iff G).1 (Finset.mem_filter.1 hu_flt).1).2.2.2.1
          refine Finset.sum_eq_zero fun γ_in _ => ?_
          change (if u ++ γ_in.tail = γ then _ else 0) = 0
          rw [if_neg]; intro hcat
          apply hne
          rw [hu0def, ← hcat, List.take_left' hulen]
        by_cases hu0_mem : u0 ∈ (rtPre G (a i) (x i) st).filter
            (fun u => okBef G d c0 W O R θ (a i) (x i) u (nBat R θ) ∧
              chkFin G d c0 W O R θ (a i) (x i) u)
        · rw [Finset.sum_eq_single u0 hu_zero (fun h => absurd hu0_mem h)]
          set γ0 := vtx (x i) u0 st :: γ.drop (st + 1) with hγ0def
          have hγ_zero : ∀ γ_in ∈ ipath G (finInt G R θ (a i) (x i) u0) (vtx (x i) u0 st),
              γ_in ≠ γ0 →
              (if (occ (i, θ, none, u0, γ_in)).rd = γ then
                (d : ℝ) ^ (-(((u0 ++ γ_in.tail).length : ℝ) - 1) + ε0 * ((0 : ℕ) : ℝ))
              else 0) = 0 := by
            intro γ_in hγ_in hne
            change (if u0 ++ γ_in.tail = γ then _ else 0) = 0
            rw [if_neg]; intro hcat
            have hhh := ((mem_ipath_iff G).1 hγ_in).1
            have hulen : u0.length = st + 1 :=
              ((mem_rtPre_iff G).1 (Finset.mem_filter.1 hu0_mem).1).2.2.2.1
            have htail : γ_in.tail = γ.drop (st + 1) := by
              rw [← hcat, List.drop_left' hulen]
            apply hne
            cases γ_in with
            | nil => simp at hhh
            | cons b rest =>
              simp only [List.head?_cons, Option.some.injEq] at hhh
              simp only [List.tail_cons] at htail
              rw [hγ0def, hhh, htail]
          by_cases hγ0_mem : γ0 ∈ ipath G (finInt G R θ (a i) (x i) u0) (vtx (x i) u0 st)
          · rw [Finset.sum_eq_single γ0 hγ_zero (fun h => absurd hγ0_mem h)]
            change (if u0 ++ γ0.tail = γ then _ else 0) ≤ _
            split_ifs with hcat
            · rw [hcat, hγlen]
              simp only [Nat.cast_zero, mul_zero, add_zero]
              have e : -(((l + 1 : ℕ) : ℝ) - 1) = -(l : ℝ) := by push_cast; ring
              rw [e, Real.rpow_neg hd0.le, Real.rpow_natCast, inv_pow]
            · positivity
          · rw [Finset.sum_eq_zero fun γ_in hγ_in =>
              hγ_zero γ_in hγ_in (fun h => hγ0_mem (h ▸ hγ_in))]
            positivity
        · rw [Finset.sum_eq_zero fun u hu => hu_zero u hu (fun h => hu0_mem (h ▸ hu))]
          positivity
      have hpull_b : ∑ θ ∈ parSet c0 K R, ∑ k ∈ range (nBat R θ),
          ∑ u ∈ (rtPre G (a i) (x i) (batAt R θ k).start).filter
              (fun u => liveAt G d c0 W O R θ (a i) (x i) u k),
            ∑ γ_in ∈ ipath G (bInt G R θ (a i) (x i) u k)
                (vtx (x i) u (batAt R θ k).start),
              (if (occ (i, θ, some k, u, γ_in)).rd = γ then wt (i, θ, some k, u, γ_in) else 0) =
          ((parSet c0 K R).card : ℝ)⁻¹ * ∑ θ ∈ parSet c0 K R, ∑ k ∈ range (nBat R θ),
            ∑ u ∈ (rtPre G (a i) (x i) (batAt R θ k).start).filter
                (fun u => liveAt G d c0 W O R θ (a i) (x i) u k),
              ∑ γ_in ∈ ipath G (bInt G R θ (a i) (x i) u k)
                  (vtx (x i) u (batAt R θ k).start),
                (if (occ (i, θ, some k, u, γ_in)).rd = γ then
                  (d : ℝ) ^ (-(((u ++ γ_in.tail).length : ℝ) - 1) + ε0 * (jointCancel u γ_in : ℝ))
                else 0) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun θ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun γ_in _ => ?_
        split_ifs <;> simp [wt, occ, mkOcc, hRdef]
      have hpull_f : ∑ θ ∈ parSet c0 K R,
          ∑ u ∈ (rtPre G (a i) (x i) (totLen θ)).filter
              (fun u => okBef G d c0 W O R θ (a i) (x i) u (nBat R θ) ∧
                chkFin G d c0 W O R θ (a i) (x i) u),
            ∑ γ_in ∈ ipath G (finInt G R θ (a i) (x i) u) (vtx (x i) u (totLen θ)),
              (if (occ (i, θ, none, u, γ_in)).rd = γ then wt (i, θ, none, u, γ_in) else 0) =
          ((parSet c0 K R).card : ℝ)⁻¹ * ∑ θ ∈ parSet c0 K R,
            ∑ u ∈ (rtPre G (a i) (x i) (totLen θ)).filter
                (fun u => okBef G d c0 W O R θ (a i) (x i) u (nBat R θ) ∧
                  chkFin G d c0 W O R θ (a i) (x i) u),
              ∑ γ_in ∈ ipath G (finInt G R θ (a i) (x i) u) (vtx (x i) u (totLen θ)),
                (if (occ (i, θ, none, u, γ_in)).rd = γ then
                  (d : ℝ) ^ (-(((u ++ γ_in.tail).length : ℝ) - 1) + ε0 * ((0 : ℕ) : ℝ))
                else 0) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun θ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun γ_in _ => ?_
        split_ifs <;> simp [wt, occ, mkOcc, hRdef]
      rw [hpull_b, hpull_f, ← mul_add, ← Finset.sum_add_distrib]
      have hsum_le : ((parSet c0 K R).card : ℝ)⁻¹ * ∑ θ ∈ parSet c0 K R,
          ((∑ k ∈ range (nBat R θ),
              ∑ u ∈ (rtPre G (a i) (x i) (batAt R θ k).start).filter
                  (fun u => liveAt G d c0 W O R θ (a i) (x i) u k),
                ∑ γ_in ∈ ipath G (bInt G R θ (a i) (x i) u k)
                    (vtx (x i) u (batAt R θ k).start),
                  (if (occ (i, θ, some k, u, γ_in)).rd = γ then
                    (d : ℝ) ^ (-(((u ++ γ_in.tail).length : ℝ) - 1) +
                      ε0 * (jointCancel u γ_in : ℝ))
                  else 0)) +
            (∑ u ∈ (rtPre G (a i) (x i) (totLen θ)).filter
                (fun u => okBef G d c0 W O R θ (a i) (x i) u (nBat R θ) ∧
                  chkFin G d c0 W O R θ (a i) (x i) u),
              ∑ γ_in ∈ ipath G (finInt G R θ (a i) (x i) u) (vtx (x i) u (totLen θ)),
                (if (occ (i, θ, none, u, γ_in)).rd = γ then
                  (d : ℝ) ^ (-(((u ++ γ_in.tail).length : ℝ) - 1) + ε0 * ((0 : ℕ) : ℝ))
                else 0))) ≤
          ((parSet c0 K R).card : ℝ)⁻¹ *
            ∑ _θ ∈ parSet c0 K R, ((((K * nbMax c0 : ℕ) : ℝ) * 4 + 1) * ((d : ℝ)⁻¹) ^ l) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun θ hθ => ?_) (inv_nonneg.2 hpar_pos.le)
        have h1 := hθ_batch θ hθ
        have h2 := hθ_fin θ hθ
        linarith
      refine hsum_le.trans ?_
      rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hpar_pos.ne', one_mul]
      exact mul_le_mul_of_nonneg_right hC_ge_ins (by positivity)
    · rw [sum_batchKeys, sum_finKeys, if_neg hR0i, if_neg hR0i, add_zero]
      exact mul_nonneg hC_nn (by positivity)
  · have hb0 : (∑ p ∈ batchKeys G d c0 K R0 O W a x i,
        if (occ p).rd = γ then wt p else 0) = 0 :=
      Finset.sum_eq_zero fun p hp => by
        rcases p with ⟨i', θ, opt, u, γ_in⟩
        have h1 := batchKeys_fst G d c0 K R0 O W a x i _ hp
        have hi' : i' = i := h1.1; subst i'
        cases opt with
        | none => simp at h1
        | some k =>
          obtain ⟨hR0i, hθ, hk, hu, hlv, hγin⟩ :=
            (mem_batchKeys G d c0 K R0 O W a x i θ k u γ_in).1 hp
          have hbp := bInt_props G hc0 (by omega) hθ (hdart i) hk hu hlv
          have hulen : u.length = (batAt (Rsc G d c0 W (x i)) θ k).start + 1 :=
            ((mem_rtPre_iff G).1 hu).2.2.2.1
          have hulast : u.getLastD (x i) = vtx (x i) u (batAt (Rsc G d c0 W (x i)) θ k).start := by
            rw [getLastD_eq_getElem_of_length (x i) hulen, vtx_eq_getElem (by omega)]
          have hpf : (occ (i, θ, some k, u, γ_in)).rd ∈ Walks.pfrom G (x i) :=
            (Finset.mem_filter.1 (redPath_props G hbp.1 hbp.2.1 (hulast.symm ▸ hγin)).2.2.1).1
          rw [if_neg]
          intro heq
          exact hγpf (heq ▸ hpf)
    have hf0 : (∑ p ∈ finKeys G d c0 K R0 O W a x i,
        if (occ p).rd = γ then wt p else 0) = 0 :=
      Finset.sum_eq_zero fun p hp => by
        rcases p with ⟨i', θ, opt, u, γ_in⟩
        have h1 := finKeys_fst G d c0 K R0 O W a x i _ hp
        have hi' : i' = i := h1.1; subst i'
        cases opt with
        | some _ => simp at h1
        | none =>
          obtain ⟨hR0i, hθ, hu, hok, hcf, hγin⟩ :=
            (mem_finKeys G d c0 K R0 O W a x i θ u γ_in).1 hp
          have hfp := (finInt_props G hc0 (by omega) hθ (hdart i) hu hok hcf).1 γ_in hγin
          have hpf : (occ (i, θ, none, u, γ_in)).rd ∈ Walks.pfrom G (x i) :=
            (Finset.mem_filter.1 hfp.1).1
          rw [if_neg]
          intro heq
          exact hγpf (heq ▸ hpf)
    rw [hb0, hf0, add_zero]
    exact mul_nonneg hC_nn (by positivity)

private lemma occ_rev_fixed_R {d : ℕ} (hd : 2 ≤ d)
    {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v ≤ d + 1) (sl : Walks.SlotLabel G d) (P : SCBatches.HBProv d)
    (lam : V → ℝ) {c0 : ℝ} (hc0 : 0 < c0) (hc0_h : c0 ≤ 1 / 2)
    {K R0 mult : ℕ} (hR0_2 : 2 ≤ R0) (O : Finset V) (W : V → ℝ)
    {ι : Type} [Fintype ι] [DecidableEq ι] {a x : ι → V}
    (hmult : ∀ z, (univ.filter (fun i => x i = z)).card ≤ mult)
    (tlBat : ι → RPar K (nbMax c0) → ℕ → List V → List V → List (Tst V d))
    (tlFin : ι → RPar K (nbMax c0) → List V → List V → List (Tst V d))
    (hlocB : ∀ i θ k u γ_in, (i, θ, some k, u, γ_in) ∈ batchKeys G d c0 K R0 O W a x i →
      (∀ t ∈ tlBat i θ k u γ_in, ∃ y ∈ u ++ γ_in.tail, y = t.hd ∨ G.Adj y t.hd) ∧
      γ_in.length - 1 ≤ (2 * Bc c0 K + 3) * SCCutsPre.rx G d W (x i))
    (hlocF : ∀ i θ u γ_in, (i, θ, none, u, γ_in) ∈ finKeys G d c0 K R0 O W a x i →
      (∀ t ∈ tlFin i θ u γ_in, ∃ y ∈ u ++ γ_in.tail, y = t.hd ∨ G.Adj y t.hd) ∧
      γ_in.length - 1 ≤ (2 * Bc c0 K + 3) * SCCutsPre.rx G d W (x i))
    (v : V) (s r R : ℕ) (hR0_le : R0 ≤ R) (hR_le_r : R ≤ r) :
    let Ω := occOmega G d c0 K R0 O W a x
    let occ := mkOcc G d sl P lam c0 K W a x tlBat tlFin
    let Qrev : OccKey V ι K (nbMax c0) → Prop := fun p =>
      SCCutsPre.rx G d W (x p.1) = r ∧ ∃ t ∈ (occ p).tl, t.sc = s ∧ t.hd = v
    ∑ p ∈ (Ω.filter Qrev).filter (fun p => Rsc G d c0 W (x p.1) = R),
      (occ p).pr * ((d : ℝ)⁻¹) ^ ((occ p).wk.length - 1) ≤
      ((K * nbMax c0 + 1 : ℕ) : ℝ) * ((d + 2 : ℕ) : ℝ) *
        ((2 * Bc c0 K + 3 + 1 : ℕ) : ℝ) * ((3 * Bc c0 K + 3 + 2 : ℕ) : ℝ) *
        (mult : ℝ) * (((d : ℝ) + 1) / d) ^ 3 * (1 + (r : ℝ)) ^ 2 := by
  dsimp only
  have hd1 : 1 ≤ d := by omega
  have hR1 : 1 ≤ R := by omega
  have hpar_ne : (parSet c0 K R).Nonempty := parSet_nonempty hc0 hc0_h hR1
  have hpar_pos : (0 : ℝ) < ((parSet c0 K R).card : ℝ) := by exact_mod_cast hpar_ne.card_pos
  set Ω := occOmega G d c0 K R0 O W a x
  set occ := mkOcc G d sl P lam c0 K W a x tlBat tlFin
  let Qrev : OccKey V ι K (nbMax c0) → Prop := fun p =>
    SCCutsPre.rx G d W (x p.1) = r ∧ ∃ t ∈ (occ p).tl, t.sc = s ∧ t.hd = v
  set Nv : Finset V := insert v (G.neighborFinset v) with hNvdef
  have hNv_card : (Nv.card : ℝ) ≤ ((d + 2 : ℕ) : ℝ) := by
    have h1 : Nv.card ≤ (G.neighborFinset v).card + 1 := Finset.card_insert_le _ _
    rw [SimpleGraph.card_neighborFinset_eq_degree] at h1
    have h2 := hdeg v
    exact_mod_cast (show Nv.card ≤ d + 2 by omega)
  set Blen : ℕ := 3 * Bc c0 K + 3 with hBlen_def
  set Mstep : ℕ := 2 * Bc c0 K + 3 with hMstep_def
  set Mmax : ℕ := Mstep * r with hMmax_def
  set C_rev : ℝ := ((K * nbMax c0 + 1 : ℕ) : ℝ) * ((d + 2 : ℕ) : ℝ) *
    ((Mstep + 1 : ℕ) : ℝ) * ((Blen + 2 : ℕ) : ℝ) * (mult : ℝ) * (((d : ℝ) + 1) / d) ^ 3
    with hCrev_def
  -- Expand into batch and final sums, swapping `θ` outside `i`
  have hrew_R : ∑ p ∈ (Ω.filter Qrev).filter (fun p => Rsc G d c0 W (x p.1) = R),
        (occ p).pr * ((d : ℝ)⁻¹) ^ ((occ p).wk.length - 1) ≤
      ((parSet c0 K R).card : ℝ)⁻¹ * ∑ θ ∈ parSet c0 K R,
        ((∑ k ∈ range (nBat R θ),
          ∑ i : ι, ∑ u ∈ (Walks.pfrom G (x i)).filter (fun u => u.length = (batAt R θ k).start + 1),
            ∑ m ∈ range (Mmax + 1),
              ∑ γ_in ∈ (Walks.pfrom G (u.getLastD (x i))).filter (fun γ_in => γ_in.length = m + 1),
                if ∃ y ∈ Nv, y ∈ u ∨ y ∈ γ_in then
                  ((d : ℝ)⁻¹) ^ ((batAt R θ k).start + m) else 0) +
        (∑ i : ι, ∑ u ∈ (Walks.pfrom G (x i)).filter (fun u => u.length = totLen θ + 1),
          ∑ m ∈ range (Mmax + 1),
            ∑ γ_in ∈ (Walks.pfrom G (u.getLastD (x i))).filter (fun γ_in => γ_in.length = m + 1),
              if ∃ y ∈ Nv, y ∈ u ∨ y ∈ γ_in then
                ((d : ℝ)⁻¹) ^ (totLen θ + m) else 0)) := by
    have hflt_swap : (Ω.filter Qrev).filter (fun p => Rsc G d c0 W (x p.1) = R) =
        (Ω.filter (fun p => Rsc G d c0 W (x p.1) = R)).filter Qrev := by
      ext p; simp only [Finset.mem_filter]; tauto
    rw [hflt_swap, Finset.sum_filter, Finset.sum_filter, sum_occOmega, Finset.sum_add_distrib]
    have hB_part : ∑ i : ι, ∑ p ∈ batchKeys G d c0 K R0 O W a x i,
        (if Rsc G d c0 W (x p.1) = R then
          if Qrev p then (occ p).pr * ((d : ℝ)⁻¹) ^ ((occ p).wk.length - 1) else 0
        else 0) ≤
        ((parSet c0 K R).card : ℝ)⁻¹ * ∑ θ ∈ parSet c0 K R, ∑ k ∈ range (nBat R θ),
          ∑ i : ι, ∑ u ∈ (Walks.pfrom G (x i)).filter (fun u => u.length = (batAt R θ k).start + 1),
            ∑ m ∈ range (Mmax + 1),
              ∑ γ_in ∈ (Walks.pfrom G (u.getLastD (x i))).filter (fun γ_in => γ_in.length = m + 1),
                if ∃ y ∈ Nv, y ∈ u ∨ y ∈ γ_in then
                  ((d : ℝ)⁻¹) ^ ((batAt R θ k).start + m) else 0 := by
      have hstep_i : ∀ i : ι,
          ∑ p ∈ batchKeys G d c0 K R0 O W a x i,
            (if Rsc G d c0 W (x p.1) = R then
              if Qrev p then (occ p).pr * ((d : ℝ)⁻¹) ^ ((occ p).wk.length - 1) else 0
            else 0) ≤
          ((parSet c0 K R).card : ℝ)⁻¹ * ∑ θ ∈ parSet c0 K R, ∑ k ∈ range (nBat R θ),
            ∑ u ∈ (Walks.pfrom G (x i)).filter (fun u => u.length = (batAt R θ k).start + 1),
              ∑ m ∈ range (Mmax + 1),
                ∑ γ_in ∈ (Walks.pfrom G (u.getLastD (x i))).filter (fun γ_in => γ_in.length = m + 1),
                  if ∃ y ∈ Nv, y ∈ u ∨ y ∈ γ_in then
                    ((d : ℝ)⁻¹) ^ ((batAt R θ k).start + m) else 0 := by
        intro i
        by_cases hRi : Rsc G d c0 W (x i) = R
        · rw [sum_batchKeys, if_pos (hRi.symm ▸ hR0_le)]
          simp only [hRi, eq_self, ↓reduceIte]
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun θ hθ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun k hk => ?_
          set st := (batAt R θ k).start
          have hsub_u : (rtPre G (a i) (x i) st).filter
              (fun u => liveAt G d c0 W O R θ (a i) (x i) u k) ⊆
              (Walks.pfrom G (x i)).filter (fun u => u.length = st + 1) := by
            intro u hu
            have hu' := (Finset.mem_filter.1 hu).1
            unfold rtPre at hu'
            rw [Finset.mem_filter] at hu' ⊢
            exact ⟨hu'.1, hu'.2.1⟩
          rw [Finset.mul_sum]
          refine (Finset.sum_le_sum fun u hu_flt => ?_).trans
            (Finset.sum_le_sum_of_subset_of_nonneg hsub_u fun _ _ _ =>
              mul_nonneg (by positivity)
                (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity))
          have hulen : u.length = st + 1 := ((mem_rtPre_iff G).1 (Finset.mem_filter.1 hu_flt).1).2.2.2.1
          have hulast : vtx (x i) u st = u.getLastD (x i) := by
            rw [getLastD_eq_getElem_of_length (x i) hulen, vtx_eq_getElem (by omega)]
          have hinner_u : ∑ γ_in ∈ ipath G (bInt G R θ (a i) (x i) u k) (vtx (x i) u st),
              (if Qrev (i, θ, some k, u, γ_in) then
                (occ (i, θ, some k, u, γ_in)).pr *
                  ((d : ℝ)⁻¹) ^ ((occ (i, θ, some k, u, γ_in)).wk.length - 1)
              else 0) ≤
              ∑ γ_in ∈ (Walks.pfrom G (u.getLastD (x i))).filter
                  (fun γ_in => γ_in.length - 1 ≤ Mmax),
                ((parSet c0 K R).card : ℝ)⁻¹ *
                  (if ∃ y ∈ Nv, y ∈ u ∨ y ∈ γ_in then
                    ((d : ℝ)⁻¹) ^ (st + (γ_in.length - 1)) else 0) := by
            rw [Finset.sum_filter]
            have hsub_γ : ipath G (bInt G R θ (a i) (x i) u k) (vtx (x i) u st) ⊆
                Walks.pfrom G (u.getLastD (x i)) := by
              rw [← hulast]; exact Finset.filter_subset _ _
            refine (Finset.sum_le_sum fun γ_in hγ_in => ?_).trans
              (Finset.sum_le_sum_of_subset_of_nonneg hsub_γ
                (fun _ _ _ => by split_ifs <;> positivity))
            by_cases hQ : Qrev (i, θ, some k, u, γ_in)
            · rw [if_pos hQ]
              have hp_mem : (i, θ, some k, u, γ_in) ∈ batchKeys G d c0 K R0 O W a x i := by
                rw [mem_batchKeys, hRi]
                have huf := Finset.mem_filter.1 hu_flt
                exact ⟨hR0_le, hθ, Finset.mem_range.1 hk, huf.1, huf.2, hγ_in⟩
              have hloc := hlocB i θ k u γ_in hp_mem
              have hrx : SCCutsPre.rx G d W (x i) = r := hQ.1
              have hm_le : γ_in.length - 1 ≤ Mmax := by rw [hMmax_def, ← hrx]; exact hloc.2
              obtain ⟨t, ht, _, hthd⟩ := hQ.2
              obtain ⟨y, hy_wk, hy_adj⟩ := hloc.1 t ht
              have hy_Nv : y ∈ Nv := by
                rw [hNvdef, Finset.mem_insert, SimpleGraph.mem_neighborFinset]
                rcases hy_adj with rfl | hadj
                · exact Or.inl hthd
                · exact Or.inr (hthd ▸ hadj.symm)
              have hy_or : y ∈ u ∨ y ∈ γ_in := by
                rcases List.mem_append.1 hy_wk with h1 | h2
                · exact Or.inl h1
                · exact Or.inr (List.mem_of_mem_tail h2)
              have hwk_e : (occ (i, θ, some k, u, γ_in)).wk.length - 1 = st + (γ_in.length - 1) := by
                change (u ++ γ_in.tail).length - 1 = _
                rw [List.length_append, List.length_tail, hulen]; omega
              have hpr_e : (occ (i, θ, some k, u, γ_in)).pr = ((parSet c0 K R).card : ℝ)⁻¹ := by
                change ((parSet c0 K (Rsc G d c0 W (x i))).card : ℝ)⁻¹ = _; rw [hRi]
              rw [if_pos hm_le, if_pos ⟨y, hy_Nv, hy_or⟩, hwk_e, hpr_e]
            · rw [if_neg hQ]; split_ifs <;> positivity
          refine hinner_u.trans (le_of_eq ?_)
          rw [← Finset.mul_sum]; congr 1
          rw [← Finset.sum_fiberwise_of_maps_to (t := range (Mmax + 1))
            (g := fun γ_in : List V => γ_in.length - 1)
            (fun γ_in hγ_in => Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.mem_filter.1 hγ_in).2))]
          refine Finset.sum_congr rfl fun m hm => ?_
          have hflt_m : ((Walks.pfrom G (u.getLastD (x i))).filter
              (fun γ_in => γ_in.length - 1 ≤ Mmax)).filter
              (fun γ_in => γ_in.length - 1 = m) =
              (Walks.pfrom G (u.getLastD (x i))).filter (fun γ_in => γ_in.length = m + 1) := by
            ext γ_in; simp only [Finset.mem_filter]
            have hmle : m ≤ Mmax := Nat.lt_succ_iff.1 (Finset.mem_range.1 hm)
            constructor
            · rintro ⟨⟨hpf, _⟩, hlen⟩
              have hpos := List.length_pos_of_ne_nil (Walks.ne_nil_of_head (Walks.mem_pfrom.1 hpf).1)
              exact ⟨hpf, by omega⟩
            · rintro ⟨hpf, hlen⟩; exact ⟨⟨hpf, by omega⟩, by omega⟩
          rw [hflt_m]
          exact Finset.sum_congr rfl fun γ_in hγ_in => by
            rw [(Finset.mem_filter.1 hγ_in).2, Nat.add_sub_cancel]
        · have hzero : ∑ p ∈ batchKeys G d c0 K R0 O W a x i,
              (if Rsc G d c0 W (x p.1) = R then
                if Qrev p then (occ p).pr * ((d : ℝ)⁻¹) ^ ((occ p).wk.length - 1) else 0
              else 0) = 0 :=
            Finset.sum_eq_zero fun p hp =>
              if_neg (by rw [(batchKeys_fst G d c0 K R0 O W a x i p hp).1]; exact hRi)
          rw [hzero]
          exact mul_nonneg (by positivity)
            (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
              Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
                Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity)
      refine (Finset.sum_le_sum fun i _ => hstep_i i).trans (le_of_eq ?_)
      rw [← Finset.mul_sum]; congr 1
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun θ _ => Finset.sum_comm
    have hF_part : ∑ i : ι, ∑ p ∈ finKeys G d c0 K R0 O W a x i,
        (if Rsc G d c0 W (x p.1) = R then
          if Qrev p then (occ p).pr * ((d : ℝ)⁻¹) ^ ((occ p).wk.length - 1) else 0
        else 0) ≤
        ((parSet c0 K R).card : ℝ)⁻¹ * ∑ θ ∈ parSet c0 K R,
          ∑ i : ι, ∑ u ∈ (Walks.pfrom G (x i)).filter (fun u => u.length = totLen θ + 1),
            ∑ m ∈ range (Mmax + 1),
              ∑ γ_in ∈ (Walks.pfrom G (u.getLastD (x i))).filter (fun γ_in => γ_in.length = m + 1),
                if ∃ y ∈ Nv, y ∈ u ∨ y ∈ γ_in then
                  ((d : ℝ)⁻¹) ^ (totLen θ + m) else 0 := by
      have hstep_i : ∀ i : ι,
          ∑ p ∈ finKeys G d c0 K R0 O W a x i,
            (if Rsc G d c0 W (x p.1) = R then
              if Qrev p then (occ p).pr * ((d : ℝ)⁻¹) ^ ((occ p).wk.length - 1) else 0
            else 0) ≤
          ((parSet c0 K R).card : ℝ)⁻¹ * ∑ θ ∈ parSet c0 K R,
            ∑ u ∈ (Walks.pfrom G (x i)).filter (fun u => u.length = totLen θ + 1),
              ∑ m ∈ range (Mmax + 1),
                ∑ γ_in ∈ (Walks.pfrom G (u.getLastD (x i))).filter (fun γ_in => γ_in.length = m + 1),
                  if ∃ y ∈ Nv, y ∈ u ∨ y ∈ γ_in then
                    ((d : ℝ)⁻¹) ^ (totLen θ + m) else 0 := by
        intro i
        by_cases hRi : Rsc G d c0 W (x i) = R
        · rw [sum_finKeys, if_pos (hRi.symm ▸ hR0_le)]
          simp only [hRi, eq_self, ↓reduceIte]
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun θ hθ => ?_
          set st := totLen θ
          have hsub_u : (rtPre G (a i) (x i) st).filter
              (fun u => okBef G d c0 W O R θ (a i) (x i) u (nBat R θ) ∧
                chkFin G d c0 W O R θ (a i) (x i) u) ⊆
              (Walks.pfrom G (x i)).filter (fun u => u.length = st + 1) := by
            intro u hu
            have hu' := (Finset.mem_filter.1 hu).1
            unfold rtPre at hu'
            rw [Finset.mem_filter] at hu' ⊢
            exact ⟨hu'.1, hu'.2.1⟩
          rw [Finset.mul_sum]
          refine (Finset.sum_le_sum fun u hu_flt => ?_).trans
            (Finset.sum_le_sum_of_subset_of_nonneg hsub_u fun _ _ _ =>
              mul_nonneg (by positivity)
                (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity))
          have hulen : u.length = st + 1 := ((mem_rtPre_iff G).1 (Finset.mem_filter.1 hu_flt).1).2.2.2.1
          have hulast : vtx (x i) u st = u.getLastD (x i) := by
            rw [getLastD_eq_getElem_of_length (x i) hulen, vtx_eq_getElem (by omega)]
          have hinner_u : ∑ γ_in ∈ ipath G (finInt G R θ (a i) (x i) u) (vtx (x i) u st),
              (if Qrev (i, θ, none, u, γ_in) then
                (occ (i, θ, none, u, γ_in)).pr *
                  ((d : ℝ)⁻¹) ^ ((occ (i, θ, none, u, γ_in)).wk.length - 1)
              else 0) ≤
              ∑ γ_in ∈ (Walks.pfrom G (u.getLastD (x i))).filter
                  (fun γ_in => γ_in.length - 1 ≤ Mmax),
                ((parSet c0 K R).card : ℝ)⁻¹ *
                  (if ∃ y ∈ Nv, y ∈ u ∨ y ∈ γ_in then
                    ((d : ℝ)⁻¹) ^ (st + (γ_in.length - 1)) else 0) := by
            rw [Finset.sum_filter]
            have hsub_γ : ipath G (finInt G R θ (a i) (x i) u) (vtx (x i) u st) ⊆
                Walks.pfrom G (u.getLastD (x i)) := by
              rw [← hulast]; exact Finset.filter_subset _ _
            refine (Finset.sum_le_sum fun γ_in hγ_in => ?_).trans
              (Finset.sum_le_sum_of_subset_of_nonneg hsub_γ
                (fun _ _ _ => by split_ifs <;> positivity))
            by_cases hQ : Qrev (i, θ, none, u, γ_in)
            · rw [if_pos hQ]
              have hp_mem : (i, θ, none, u, γ_in) ∈ finKeys G d c0 K R0 O W a x i := by
                rw [mem_finKeys, hRi]
                have huf := Finset.mem_filter.1 hu_flt
                exact ⟨hR0_le, hθ, huf.1, huf.2.1, huf.2.2, hγ_in⟩
              have hloc := hlocF i θ u γ_in hp_mem
              have hrx : SCCutsPre.rx G d W (x i) = r := hQ.1
              have hm_le : γ_in.length - 1 ≤ Mmax := by rw [hMmax_def, ← hrx]; exact hloc.2
              obtain ⟨t, ht, _, hthd⟩ := hQ.2
              obtain ⟨y, hy_wk, hy_adj⟩ := hloc.1 t ht
              have hy_Nv : y ∈ Nv := by
                rw [hNvdef, Finset.mem_insert, SimpleGraph.mem_neighborFinset]
                rcases hy_adj with rfl | hadj
                · exact Or.inl hthd
                · exact Or.inr (hthd ▸ hadj.symm)
              have hy_or : y ∈ u ∨ y ∈ γ_in := by
                rcases List.mem_append.1 hy_wk with h1 | h2
                · exact Or.inl h1
                · exact Or.inr (List.mem_of_mem_tail h2)
              have hwk_e : (occ (i, θ, none, u, γ_in)).wk.length - 1 = st + (γ_in.length - 1) := by
                change (u ++ γ_in.tail).length - 1 = _
                rw [List.length_append, List.length_tail, hulen]; omega
              have hpr_e : (occ (i, θ, none, u, γ_in)).pr = ((parSet c0 K R).card : ℝ)⁻¹ := by
                change ((parSet c0 K (Rsc G d c0 W (x i))).card : ℝ)⁻¹ = _; rw [hRi]
              rw [if_pos hm_le, if_pos ⟨y, hy_Nv, hy_or⟩, hwk_e, hpr_e]
            · rw [if_neg hQ]; split_ifs <;> positivity
          refine hinner_u.trans (le_of_eq ?_)
          rw [← Finset.mul_sum]; congr 1
          rw [← Finset.sum_fiberwise_of_maps_to (t := range (Mmax + 1))
            (g := fun γ_in : List V => γ_in.length - 1)
            (fun γ_in hγ_in => Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.mem_filter.1 hγ_in).2))]
          refine Finset.sum_congr rfl fun m hm => ?_
          have hflt_m : ((Walks.pfrom G (u.getLastD (x i))).filter
              (fun γ_in => γ_in.length - 1 ≤ Mmax)).filter
              (fun γ_in => γ_in.length - 1 = m) =
              (Walks.pfrom G (u.getLastD (x i))).filter (fun γ_in => γ_in.length = m + 1) := by
            ext γ_in; simp only [Finset.mem_filter]
            have hmle : m ≤ Mmax := Nat.lt_succ_iff.1 (Finset.mem_range.1 hm)
            constructor
            · rintro ⟨⟨hpf, _⟩, hlen⟩
              have hpos := List.length_pos_of_ne_nil (Walks.ne_nil_of_head (Walks.mem_pfrom.1 hpf).1)
              exact ⟨hpf, by omega⟩
            · rintro ⟨hpf, hlen⟩; exact ⟨⟨hpf, by omega⟩, by omega⟩
          rw [hflt_m]
          exact Finset.sum_congr rfl fun γ_in hγ_in => by
            rw [(Finset.mem_filter.1 hγ_in).2, Nat.add_sub_cancel]
        · have hzero : ∑ p ∈ finKeys G d c0 K R0 O W a x i,
              (if Rsc G d c0 W (x p.1) = R then
                if Qrev p then (occ p).pr * ((d : ℝ)⁻¹) ^ ((occ p).wk.length - 1) else 0
              else 0) = 0 :=
            Finset.sum_eq_zero fun p hp =>
              if_neg (by rw [(finKeys_fst G d c0 K R0 O W a x i p hp).1]; exact hRi)
          rw [hzero]
          exact mul_nonneg (by positivity)
            (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
              Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity)
      refine (Finset.sum_le_sum fun i _ => hstep_i i).trans (le_of_eq ?_)
      rw [← Finset.mul_sum]; congr 1
      exact Finset.sum_comm
    exact (add_le_add hB_part hF_part).trans (le_of_eq (by rw [← mul_add, ← Finset.sum_add_distrib]))
  refine hrew_R.trans ?_
  -- Bound each fixed `st ≤ Bc c0 K * r`
  have hst_bound : ∀ st : ℕ, st ≤ Bc c0 K * r →
      ∑ i : ι, ∑ u ∈ (Walks.pfrom G (x i)).filter (fun u => u.length = st + 1),
        ∑ m ∈ range (Mmax + 1),
          ∑ γ_in ∈ (Walks.pfrom G (u.getLastD (x i))).filter (fun γ_in => γ_in.length = m + 1),
            (if ∃ y ∈ Nv, y ∈ u ∨ y ∈ γ_in then ((d : ℝ)⁻¹) ^ (st + m) else 0) ≤
      ((d + 2 : ℕ) : ℝ) * ((Mstep + 1 : ℕ) : ℝ) * ((Blen + 2 : ℕ) : ℝ) *
        (mult : ℝ) * (((d : ℝ) + 1) / d) ^ 3 * (1 + (r : ℝ)) ^ 2 := by
    intro st hst_le
    have hstep_y : ∑ i : ι, ∑ u ∈ (Walks.pfrom G (x i)).filter (fun u => u.length = st + 1),
        ∑ m ∈ range (Mmax + 1),
          ∑ γ_in ∈ (Walks.pfrom G (u.getLastD (x i))).filter (fun γ_in => γ_in.length = m + 1),
            (if ∃ y ∈ Nv, y ∈ u ∨ y ∈ γ_in then ((d : ℝ)⁻¹) ^ (st + m) else 0) ≤
        ∑ y ∈ Nv, ∑ m ∈ range (Mmax + 1),
          ∑ i : ι, ∑ u ∈ (Walks.pfrom G (x i)).filter (fun u => u.length = st + 1),
            ∑ γ_in ∈ (Walks.pfrom G (u.getLastD (x i))).filter (fun γ_in => γ_in.length = m + 1),
              (if y ∈ u ∨ y ∈ γ_in then ((d : ℝ)⁻¹) ^ (st + m) else 0) := by
      have hpt : ∀ (i : ι) (u : List V) (m : ℕ) (γ_in : List V),
          (if ∃ y ∈ Nv, y ∈ u ∨ y ∈ γ_in then ((d : ℝ)⁻¹) ^ (st + m) else 0) ≤
          ∑ y ∈ Nv, if y ∈ u ∨ y ∈ γ_in then ((d : ℝ)⁻¹) ^ (st + m) else 0 := by
        intro i u m γ_in
        split_ifs with hex
        · obtain ⟨y, hyNv, hy⟩ := hex
          have h := Finset.single_le_sum
            (f := fun y' => if y' ∈ u ∨ y' ∈ γ_in then ((d : ℝ)⁻¹) ^ (st + m) else 0)
            (fun _ _ => by split_ifs <;> positivity) hyNv
          simpa [hy] using h
        · exact Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
      refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun u _ =>
        Finset.sum_le_sum fun m _ => Finset.sum_le_sum fun γ_in _ =>
          hpt i u m γ_in).trans (le_of_eq ?_)
      have e1 : ∀ (i : ι) (u : List V) (m : ℕ),
          ∑ γ_in ∈ (Walks.pfrom G (u.getLastD (x i))).filter (fun γ_in => γ_in.length = m + 1),
            ∑ y ∈ Nv, (if y ∈ u ∨ y ∈ γ_in then ((d : ℝ)⁻¹) ^ (st + m) else 0) =
          ∑ y ∈ Nv,
            ∑ γ_in ∈ (Walks.pfrom G (u.getLastD (x i))).filter (fun γ_in => γ_in.length = m + 1),
              (if y ∈ u ∨ y ∈ γ_in then ((d : ℝ)⁻¹) ^ (st + m) else 0) :=
        fun _ _ _ => Finset.sum_comm
      simp_rw [e1]
      have e2 : ∀ (i : ι) (u : List V),
          ∑ m ∈ range (Mmax + 1), ∑ y ∈ Nv,
            ∑ γ_in ∈ (Walks.pfrom G (u.getLastD (x i))).filter (fun γ_in => γ_in.length = m + 1),
              (if y ∈ u ∨ y ∈ γ_in then ((d : ℝ)⁻¹) ^ (st + m) else 0) =
          ∑ y ∈ Nv, ∑ m ∈ range (Mmax + 1),
            ∑ γ_in ∈ (Walks.pfrom G (u.getLastD (x i))).filter (fun γ_in => γ_in.length = m + 1),
              (if y ∈ u ∨ y ∈ γ_in then ((d : ℝ)⁻¹) ^ (st + m) else 0) :=
        fun _ _ => Finset.sum_comm
      simp_rw [e2]
      have e3 : ∀ (i : ι),
          ∑ u ∈ (Walks.pfrom G (x i)).filter (fun u => u.length = st + 1),
            ∑ y ∈ Nv, ∑ m ∈ range (Mmax + 1),
              ∑ γ_in ∈ (Walks.pfrom G (u.getLastD (x i))).filter (fun γ_in => γ_in.length = m + 1),
                (if y ∈ u ∨ y ∈ γ_in then ((d : ℝ)⁻¹) ^ (st + m) else 0) =
          ∑ y ∈ Nv, ∑ m ∈ range (Mmax + 1),
            ∑ u ∈ (Walks.pfrom G (x i)).filter (fun u => u.length = st + 1),
              ∑ γ_in ∈ (Walks.pfrom G (u.getLastD (x i))).filter (fun γ_in => γ_in.length = m + 1),
                (if y ∈ u ∨ y ∈ γ_in then ((d : ℝ)⁻¹) ^ (st + m) else 0) := fun i => by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun y _ => Finset.sum_comm
      simp_rw [e3]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun y _ => Finset.sum_comm
    refine hstep_y.trans ?_
    have hMmax_r : ((Mmax + 1 : ℕ) : ℝ) ≤ ((Mstep + 1 : ℕ) : ℝ) * (1 + (r : ℝ)) := by
      have hnat : Mmax + 1 ≤ (Mstep + 1) * (1 + r) := by rw [hMmax_def]; nlinarith
      have := (Nat.cast_le (α := ℝ)).2 hnat; push_cast at this ⊢; linarith
    have hstep2 : ∑ y ∈ Nv, ∑ m ∈ range (Mmax + 1),
        ∑ i : ι, ∑ u ∈ (Walks.pfrom G (x i)).filter (fun u => u.length = st + 1),
          ∑ γ_in ∈ (Walks.pfrom G (u.getLastD (x i))).filter (fun γ_in => γ_in.length = m + 1),
            (if y ∈ u ∨ y ∈ γ_in then ((d : ℝ)⁻¹) ^ (st + m) else 0) ≤
        ∑ _y ∈ Nv, ∑ _m ∈ range (Mmax + 1),
          (((Blen + 2 : ℕ) : ℝ) * (1 + (r : ℝ))) * (mult : ℝ) * (((d : ℝ) + 1) / d) ^ 3 := by
      refine Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun m hm => ?_
      refine (rev_fixed_step_le G hd1 hdeg hmult st m y).trans ?_
      have hmle : m ≤ Mmax := Nat.lt_succ_iff.1 (Finset.mem_range.1 hm)
      have hsum_le : ((st + 1) + (m + 1) : ℕ) ≤ (Blen + 2) * (1 + r) := by
        rw [hBlen_def, hMmax_def, hMstep_def] at *; nlinarith
      have hcast : (((st + 1) + (m + 1) : ℕ) : ℝ) ≤ ((Blen + 2 : ℕ) : ℝ) * (1 + (r : ℝ)) := by
        have := (Nat.cast_le (α := ℝ)).2 hsum_le; push_cast at this ⊢; linarith
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hcast (Nat.cast_nonneg _)) (by positivity)
    refine hstep2.trans ?_
    calc ∑ _y ∈ Nv, ∑ _m ∈ range (Mmax + 1),
            (((Blen + 2 : ℕ) : ℝ) * (1 + (r : ℝ))) * (mult : ℝ) * (((d : ℝ) + 1) / d) ^ 3
        = (Nv.card : ℝ) * ((Mmax + 1 : ℕ) : ℝ) *
            ((((Blen + 2 : ℕ) : ℝ) * (1 + (r : ℝ))) * (mult : ℝ) * (((d : ℝ) + 1) / d) ^ 3) := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
      _ ≤ ((d + 2 : ℕ) : ℝ) * (((Mstep + 1 : ℕ) : ℝ) * (1 + (r : ℝ))) *
            ((((Blen + 2 : ℕ) : ℝ) * (1 + (r : ℝ))) * (mult : ℝ) * (((d : ℝ) + 1) / d) ^ 3) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact mul_le_mul hNv_card hMmax_r (Nat.cast_nonneg _) (by positivity)
      _ = ((d + 2 : ℕ) : ℝ) * ((Mstep + 1 : ℕ) : ℝ) * ((Blen + 2 : ℕ) : ℝ) *
            (mult : ℝ) * (((d : ℝ) + 1) / d) ^ 3 * (1 + (r : ℝ)) ^ 2 := by ring
  have hθ_sum_le : ((parSet c0 K R).card : ℝ)⁻¹ * ∑ θ ∈ parSet c0 K R,
        ((∑ k ∈ range (nBat R θ),
          ∑ i : ι, ∑ u ∈ (Walks.pfrom G (x i)).filter (fun u => u.length = (batAt R θ k).start + 1),
            ∑ m ∈ range (Mmax + 1),
              ∑ γ_in ∈ (Walks.pfrom G (u.getLastD (x i))).filter (fun γ_in => γ_in.length = m + 1),
                if ∃ y ∈ Nv, y ∈ u ∨ y ∈ γ_in then
                  ((d : ℝ)⁻¹) ^ ((batAt R θ k).start + m) else 0) +
        (∑ i : ι, ∑ u ∈ (Walks.pfrom G (x i)).filter (fun u => u.length = totLen θ + 1),
          ∑ m ∈ range (Mmax + 1),
            ∑ γ_in ∈ (Walks.pfrom G (u.getLastD (x i))).filter (fun γ_in => γ_in.length = m + 1),
              if ∃ y ∈ Nv, y ∈ u ∨ y ∈ γ_in then
                ((d : ℝ)⁻¹) ^ (totLen θ + m) else 0)) ≤
      ((parSet c0 K R).card : ℝ)⁻¹ * ∑ _θ ∈ parSet c0 K R, (C_rev * (1 + (r : ℝ)) ^ 2) := by
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun θ hθ => ?_) (by positivity)
    have htot : totLen θ ≤ Bc c0 K * r :=
      (totLen_le_Bc hc0 hR1 hθ).trans (Nat.mul_le_mul_left _ hR_le_r)
    have hnb : nBat R θ ≤ K * nbMax c0 := nBat_le hc0 hR1 hθ
    have h1 : ∑ k ∈ range (nBat R θ),
        ∑ i : ι, ∑ u ∈ (Walks.pfrom G (x i)).filter (fun u => u.length = (batAt R θ k).start + 1),
          ∑ m ∈ range (Mmax + 1),
            ∑ γ_in ∈ (Walks.pfrom G (u.getLastD (x i))).filter (fun γ_in => γ_in.length = m + 1),
              (if ∃ y ∈ Nv, y ∈ u ∨ y ∈ γ_in then ((d : ℝ)⁻¹) ^ ((batAt R θ k).start + m) else 0) ≤
        (nBat R θ : ℝ) * (((d + 2 : ℕ) : ℝ) * ((Mstep + 1 : ℕ) : ℝ) * ((Blen + 2 : ℕ) : ℝ) *
          (mult : ℝ) * (((d : ℝ) + 1) / d) ^ 3 * (1 + (r : ℝ)) ^ 2) := by
      refine (Finset.sum_le_sum fun k hk => hst_bound _ ?_).trans (le_of_eq ?_)
      · have hkn := Finset.mem_range.1 hk
        have hle : (batAt R θ k).start ≤ totLen θ := by
          rw [← batEnd_lt R θ hkn]; exact batEnd_le_totLen hc0 hR1 hθ (le_of_lt hkn)
        exact hle.trans htot
      · rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have h2 := hst_bound (totLen θ) htot
    have hnb_cast : (nBat R θ : ℝ) + 1 ≤ ((K * nbMax c0 + 1 : ℕ) : ℝ) := by
      have : nBat R θ + 1 ≤ K * nbMax c0 + 1 := by omega
      exact_mod_cast this
    have hbase_nn : 0 ≤ ((d + 2 : ℕ) : ℝ) * ((Mstep + 1 : ℕ) : ℝ) * ((Blen + 2 : ℕ) : ℝ) *
        (mult : ℝ) * (((d : ℝ) + 1) / d) ^ 3 * (1 + (r : ℝ)) ^ 2 := by positivity
    have h12 : (∑ k ∈ range (nBat R θ),
        ∑ i : ι, ∑ u ∈ (Walks.pfrom G (x i)).filter (fun u => u.length = (batAt R θ k).start + 1),
          ∑ m ∈ range (Mmax + 1),
            ∑ γ_in ∈ (Walks.pfrom G (u.getLastD (x i))).filter (fun γ_in => γ_in.length = m + 1),
              (if ∃ y ∈ Nv, y ∈ u ∨ y ∈ γ_in then ((d : ℝ)⁻¹) ^ ((batAt R θ k).start + m) else 0)) +
        (∑ i : ι, ∑ u ∈ (Walks.pfrom G (x i)).filter (fun u => u.length = totLen θ + 1),
          ∑ m ∈ range (Mmax + 1),
            ∑ γ_in ∈ (Walks.pfrom G (u.getLastD (x i))).filter (fun γ_in => γ_in.length = m + 1),
              (if ∃ y ∈ Nv, y ∈ u ∨ y ∈ γ_in then ((d : ℝ)⁻¹) ^ (totLen θ + m) else 0)) ≤
        ((nBat R θ : ℝ) + 1) * (((d + 2 : ℕ) : ℝ) * ((Mstep + 1 : ℕ) : ℝ) *
          ((Blen + 2 : ℕ) : ℝ) * (mult : ℝ) * (((d : ℝ) + 1) / d) ^ 3 * (1 + (r : ℝ)) ^ 2) := by
      linarith
    refine h12.trans ?_
    refine (mul_le_mul_of_nonneg_right hnb_cast hbase_nn).trans (le_of_eq ?_)
    rw [hCrev_def]; ring
  refine hθ_sum_le.trans (le_of_eq ?_)
  rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hpar_pos.ne', one_mul]

private lemma occ_reversal_le {d : ℕ} (hd : 2 ≤ d)
    {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v ≤ d + 1) (sl : Walks.SlotLabel G d) (P : SCBatches.HBProv d)
    (lam : V → ℝ) {c0 : ℝ} (hc0 : 0 < c0) (hc0_h : c0 ≤ 1 / 2)
    {K R0 mult : ℕ} (hR0_2 : 2 ≤ R0) (O : Finset V) {W : V → ℝ} (hW_nn : ∀ z, 0 ≤ W z)
    {ι : Type} [Fintype ι] [DecidableEq ι] {a x : ι → V}
    (hmult : ∀ z, (univ.filter (fun i => x i = z)).card ≤ mult)
    {Cs ε0 C : ℝ} {Cp : ℕ} (hε0 : 0 < ε0) (hC_nn : 0 ≤ C) (hCp3 : 3 ≤ Cp)
    (hC_ge_rev : ((K * nbMax c0 + 1 : ℕ) : ℝ) * ((d + 2 : ℕ) : ℝ) *
      ((2 * Bc c0 K + 3 + 1 : ℕ) : ℝ) * ((3 * Bc c0 K + 3 + 2 : ℕ) : ℝ) *
      (mult : ℝ) * (((d : ℝ) + 1) / d) ^ 3 ≤ C)
    (tlBat : ι → RPar K (nbMax c0) → ℕ → List V → List V → List (Tst V d))
    (tlFin : ι → RPar K (nbMax c0) → List V → List V → List (Tst V d))
    (hspecB : ∀ i θ k u γ_in, (i, θ, some k, u, γ_in) ∈ batchKeys G d c0 K R0 O W a x i →
      let o := mkOcc G d sl P lam c0 K W a x tlBat tlFin (i, θ, some k, u, γ_in)
      o.rd ∈ Walks.pfrom G (x i) ∧ o.rd.length + 2 * o.jj = o.wk.length ∧
      (o.wk.length : ℝ) ≤ Cs * ((SCCutsPre.rx G d W (x i) : ℝ) + 1) ∧ 0 ≤ o.pr ∧
      (∀ t ∈ tlBat i θ k u γ_in, ∃ y ∈ u ++ γ_in.tail, y = t.hd ∨ G.Adj y t.hd) ∧
      γ_in.length - 1 ≤ (2 * Bc c0 K + 3) * SCCutsPre.rx G d W (x i))
    (hspecF : ∀ i θ u γ_in, (i, θ, none, u, γ_in) ∈ finKeys G d c0 K R0 O W a x i →
      let o := mkOcc G d sl P lam c0 K W a x tlBat tlFin (i, θ, none, u, γ_in)
      o.rd ∈ Walks.pfrom G (x i) ∧ o.rd.length + 2 * o.jj = o.wk.length ∧
      (o.wk.length : ℝ) ≤ Cs * ((SCCutsPre.rx G d W (x i) : ℝ) + 1) ∧ 0 ≤ o.pr ∧
      (∀ t ∈ tlFin i θ u γ_in, ∃ y ∈ u ++ γ_in.tail, y = t.hd ∨ G.Adj y t.hd) ∧
      γ_in.length - 1 ≤ (2 * Bc c0 K + 3) * SCCutsPre.rx G d W (x i))
    (v : V) (s r : ℕ) :
    let Ω := occOmega G d c0 K R0 O W a x
    let e := Ω.equivFin.symm
    let oc := fun o => mkOcc G d sl P lam c0 K W a x tlBat tlFin (e o).1
    ∑ o ∈ (univ : Finset (Fin Ω.card)).filter
        (fun o => SCCutsPre.rx G d W (x (e o).1.1) = r ∧ ∃ t ∈ (oc o).tl, t.sc = s ∧ t.hd = v),
      (oc o).pr * (d : ℝ) ^ (-(((oc o).wk.length : ℝ) - 1) + ε0 * ((oc o).jj : ℝ)) ≤
      C * (1 + (r : ℝ)) ^ Cp * (d : ℝ) ^ (ε0 * Cs * ((r : ℝ) + 1)) := by
  dsimp only
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hd_ge1 : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
  set Ω := occOmega G d c0 K R0 O W a x
  set occ := mkOcc G d sl P lam c0 K W a x tlBat tlFin
  let Qrev : OccKey V ι K (nbMax c0) → Prop := fun p =>
    SCCutsPre.rx G d W (x p.1) = r ∧ ∃ t ∈ (occ p).tl, t.sc = s ∧ t.hd = v
  let wt : OccKey V ι K (nbMax c0) → ℝ := fun p =>
    (occ p).pr * (d : ℝ) ^ (-(((occ p).wk.length : ℝ) - 1) + ε0 * ((occ p).jj : ℝ))
  rw [sum_equiv_occOmega Ω Qrev wt]
  set Efac : ℝ := (d : ℝ) ^ (ε0 * Cs * ((r : ℝ) + 1)) with hEfacdef
  have hEfac_nn : 0 ≤ Efac := Real.rpow_nonneg hd0.le _
  set C_rev : ℝ := ((K * nbMax c0 + 1 : ℕ) : ℝ) * ((d + 2 : ℕ) : ℝ) *
    ((2 * Bc c0 K + 3 + 1 : ℕ) : ℝ) * ((3 * Bc c0 K + 3 + 2 : ℕ) : ℝ) *
    (mult : ℝ) * (((d : ℝ) + 1) / d) ^ 3 with hCrev_def
  have hpull_E : ∑ p ∈ Ω.filter Qrev, wt p ≤
      (∑ p ∈ Ω.filter Qrev, (occ p).pr * ((d : ℝ)⁻¹) ^ ((occ p).wk.length - 1)) * Efac := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun p hp => ?_
    obtain ⟨hpΩ, hrx, _⟩ := Finset.mem_filter.1 hp
    rcases p with ⟨i, θ, opt, u, γ_in⟩
    rw [mem_occOmega] at hpΩ
    have hlen_ge1 : 1 ≤ (occ (i, θ, opt, u, γ_in)).wk.length ∧
        (occ (i, θ, opt, u, γ_in)).jj ≤ (occ (i, θ, opt, u, γ_in)).wk.length ∧
        ((occ (i, θ, opt, u, γ_in)).wk.length : ℝ) ≤ Cs * ((r : ℝ) + 1) ∧
        0 ≤ (occ (i, θ, opt, u, γ_in)).pr := by
      cases opt with
      | some k =>
        have hb := hpΩ.resolve_right fun h => by
          have := (finKeys_fst G d c0 K R0 O W a x i _ h).2; simp at this
        have hs := hspecB i θ k u γ_in hb
        have hne := Walks.ne_nil_of_head (Walks.mem_pfrom.1 hs.1).1
        have hpos : 1 ≤ (occ (i, θ, some k, u, γ_in)).rd.length := List.length_pos_of_ne_nil hne
        have hlen_eq := hs.2.1
        refine ⟨by omega, by omega, hrx ▸ hs.2.2.1, hs.2.2.2.1⟩
      | none =>
        have hf := hpΩ.resolve_left fun h => by
          have := (batchKeys_fst G d c0 K R0 O W a x i _ h).2; simp at this
        have hs := hspecF i θ u γ_in hf
        have hne := Walks.ne_nil_of_head (Walks.mem_pfrom.1 hs.1).1
        have hpos : 1 ≤ (occ (i, θ, none, u, γ_in)).rd.length := List.length_pos_of_ne_nil hne
        have hlen_eq := hs.2.1
        refine ⟨by omega, by omega, hrx ▸ hs.2.2.1, hs.2.2.2.1⟩
    have hsplit_e : (d : ℝ) ^ (-(((occ (i, θ, opt, u, γ_in)).wk.length : ℝ) - 1) +
          ε0 * ((occ (i, θ, opt, u, γ_in)).jj : ℝ)) =
        ((d : ℝ)⁻¹) ^ ((occ (i, θ, opt, u, γ_in)).wk.length - 1) *
          (d : ℝ) ^ (ε0 * ((occ (i, θ, opt, u, γ_in)).jj : ℝ)) := by
      rw [Real.rpow_add hd0, Real.rpow_neg hd0.le]
      have hcast : (((occ (i, θ, opt, u, γ_in)).wk.length - 1 : ℕ) : ℝ) =
          ((occ (i, θ, opt, u, γ_in)).wk.length : ℝ) - 1 := by
        rw [Nat.cast_sub hlen_ge1.1, Nat.cast_one]
      rw [← hcast, Real.rpow_natCast, inv_pow]
    have hj_le_E : (d : ℝ) ^ (ε0 * ((occ (i, θ, opt, u, γ_in)).jj : ℝ)) ≤ Efac := by
      refine Real.rpow_le_rpow_of_exponent_le hd_ge1 ?_
      have hj_wk : ((occ (i, θ, opt, u, γ_in)).jj : ℝ) ≤
          ((occ (i, θ, opt, u, γ_in)).wk.length : ℝ) := by exact_mod_cast hlen_ge1.2.1
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hj_wk.trans hlen_ge1.2.2.1) hε0.le
    dsimp only [wt]
    rw [hsplit_e, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hj_le_E (by positivity)) hlen_ge1.2.2.2
  refine hpull_E.trans ?_
  have hbare : ∑ p ∈ Ω.filter Qrev,
      (occ p).pr * ((d : ℝ)⁻¹) ^ ((occ p).wk.length - 1) ≤ C_rev * (1 + (r : ℝ)) ^ 3 := by
    have hR_in_range : ∀ p ∈ Ω.filter Qrev, Rsc G d c0 W (x p.1) ∈ range (r + 1) := by
      intro p hp
      obtain ⟨hpΩ, hrx, _⟩ := Finset.mem_filter.1 hp
      rcases p with ⟨i, θ, opt, u, γ_in⟩
      rw [mem_occOmega] at hpΩ
      have hR0i : R0 ≤ Rsc G d c0 W (x i) := by
        cases opt with
        | some k =>
          exact ((mem_batchKeys G d c0 K R0 O W a x i θ k u γ_in).1
            (hpΩ.resolve_right fun h => by
              have := (finKeys_fst G d c0 K R0 O W a x i _ h).2; simp at this)).1
        | none =>
          exact ((mem_finKeys G d c0 K R0 O W a x i θ u γ_in).1
            (hpΩ.resolve_left fun h => by
              have := (batchKeys_fst G d c0 K R0 O W a x i _ h).2; simp at this)).1
      have hle := Rsc_le_rx_of_le_half hd G hdeg hc0 hc0_h hW_nn (x i) (hR0_2.trans hR0i)
      exact Finset.mem_range.2 (by dsimp only at hrx ⊢; omega)
    rw [← Finset.sum_fiberwise_of_maps_to hR_in_range]
    have hR_bound : ∀ R ∈ range (r + 1),
        ∑ p ∈ (Ω.filter Qrev).filter (fun p => Rsc G d c0 W (x p.1) = R),
          (occ p).pr * ((d : ℝ)⁻¹) ^ ((occ p).wk.length - 1) ≤
        C_rev * (1 + (r : ℝ)) ^ 2 := by
      intro R hRmem
      have hR_le_r : R ≤ r := Nat.lt_succ_iff.1 (Finset.mem_range.1 hRmem)
      by_cases hR0_le : R0 ≤ R
      · exact occ_rev_fixed_R hd G hdeg sl P lam hc0 hc0_h hR0_2 O W hmult tlBat tlFin
          (fun i θ k u γ_in hp => let hs := hspecB i θ k u γ_in hp; ⟨hs.2.2.2.2.1, hs.2.2.2.2.2⟩)
          (fun i θ u γ_in hp => let hs := hspecF i θ u γ_in hp; ⟨hs.2.2.2.2.1, hs.2.2.2.2.2⟩)
          v s r R hR0_le hR_le_r
      · have hempty : (Ω.filter Qrev).filter (fun p => Rsc G d c0 W (x p.1) = R) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro p hp
          obtain ⟨hp1, hReq⟩ := Finset.mem_filter.1 hp
          have hpΩ := (Finset.mem_filter.1 hp1).1
          rcases p with ⟨i, θ, opt, u, γ_in⟩
          rw [mem_occOmega] at hpΩ
          have hR0i : R0 ≤ Rsc G d c0 W (x i) := by
            cases opt with
            | some k =>
              exact ((mem_batchKeys G d c0 K R0 O W a x i θ k u γ_in).1
                (hpΩ.resolve_right fun h => by
                  have := (finKeys_fst G d c0 K R0 O W a x i _ h).2; simp at this)).1
            | none =>
              exact ((mem_finKeys G d c0 K R0 O W a x i θ u γ_in).1
                (hpΩ.resolve_left fun h => by
                  have := (batchKeys_fst G d c0 K R0 O W a x i _ h).2; simp at this)).1
          exact hR0_le (hReq ▸ hR0i)
        rw [hempty, Finset.sum_empty]
        exact mul_nonneg (by rw [hCrev_def]; positivity) (by positivity)
    refine (Finset.sum_le_sum hR_bound).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
  have h1r : (1 : ℝ) ≤ 1 + (r : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) r]
  have hpow : (1 + (r : ℝ)) ^ 3 ≤ (1 + (r : ℝ)) ^ Cp := pow_le_pow_right₀ h1r hCp3
  refine (mul_le_mul_of_nonneg_right hbare hEfac_nn).trans ?_
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul hC_ge_rev hpow (by positivity) hC_nn) hEfac_nn

end packaging

/-- **[COEF-OCC]** (`N.coef_occ`, `overlap.md:119–123`). -/
theorem N.coef_occ_proof {d : ℕ} (hd : 2 ≤ d) : CoefOccStmt d := by
  classical
  intro lamLo P hlo hCert Kth Cb mult hKth hCb
  obtain ⟨c0s_c, hc0s_c, H1⟩ := hCert Cb hCb
  refine ⟨min c0s_c (1 / 2), lt_min hc0s_c (by norm_num), fun c0 hc0 hc0le K => ?_⟩
  have hc0_c : c0 ≤ c0s_c := hc0le.trans (min_le_left _ _)
  have hc0_h : c0 ≤ 1 / 2 := hc0le.trans (min_le_right _ _)
  obtain ⟨R0s_c, H2⟩ := H1 c0 hc0 hc0_c K
  refine ⟨max R0s_c 2, fun R0 hR0 => ?_⟩
  have hR0_c : R0s_c ≤ R0 := (le_max_left _ _).trans hR0
  have hR0_2 : 2 ≤ R0 := (le_max_right _ _).trans hR0
  obtain ⟨Cs_c, c3, C3, Cbias, Kt, hCs_c, hc3, hCbias, hKt, H3⟩ := H2 R0 hR0_c
  set Cs : ℝ := max Cs_c (((3 * Bc c0 K + 3 : ℕ) : ℝ) * c0 + 1)
  have hCs_nn : 0 ≤ Cs := le_max_of_le_left hCs_c
  have hCs_ge_c : Cs_c ≤ Cs := le_max_left _ _
  have hCs_ge_B : ((3 * Bc c0 K + 3 : ℕ) : ℝ) * c0 + 1 ≤ Cs := le_max_right _ _
  refine ⟨Cs, c3, C3, Cbias, Kt, hCs_nn, hc3, hCbias, hKt,
    fun ε0 ζ ε hε0 hε0h hζ hε hεle => ?_⟩
  obtain ⟨C_c, Cp_c, hC_c, H4⟩ := H3 ζ ε hζ hε
  set C_ins : ℝ := ((K * nbMax c0 : ℕ) : ℝ) * 4 + 1
  set C_rev : ℝ := ((K * nbMax c0 + 1 : ℕ) : ℝ) * ((d + 2 : ℕ) : ℝ) *
    ((2 * Bc c0 K + 3 + 1 : ℕ) : ℝ) * ((3 * Bc c0 K + 3 + 2 : ℕ) : ℝ) *
    (mult : ℝ) * (((d : ℝ) + 1) / d) ^ 3
  set C : ℝ := max C_c (max C_ins C_rev)
  set Cp : ℕ := max Cp_c 3
  have hC_nn : 0 ≤ C := le_max_of_le_left hC_c
  have hC_ge_c : C_c ≤ C := le_max_left _ _
  have hC_ge_ins : C_ins ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hC_ge_rev : C_rev ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨C, Cp, hC_nn, ?_⟩
  intro V _ _ G _ hdeg sl Pth lam O W ι _ _ a x hBat _hRet
  let tlBat : ι → RPar K (nbMax c0) → ℕ → List V → List V → List (Tst V d) :=
    fun i θ k u γ_in =>
      if h : (i, θ, some k, u, γ_in) ∈ batchKeys G d c0 K R0 O W a x i then
        let h' := (mem_batchKeys G d c0 K R0 O W a x i θ k u γ_in).1 h
        Classical.choose
          ((H4 V G hdeg sl lam O W (a i) (x i) (hBat.row i) h'.1 θ h'.2.1).1
            k h'.2.2.1 u h'.2.2.2.1 h'.2.2.2.2.1 γ_in h'.2.2.2.2.2)
      else []
  let tlFin : ι → RPar K (nbMax c0) → List V → List V → List (Tst V d) :=
    fun i θ u γ_in =>
      if h : (i, θ, none, u, γ_in) ∈ finKeys G d c0 K R0 O W a x i then
        let h' := (mem_finKeys G d c0 K R0 O W a x i θ u γ_in).1 h
        Classical.choose
          ((H4 V G hdeg sl lam O W (a i) (x i) (hBat.row i) h'.1 θ h'.2.1).2
            u h'.2.2.1 h'.2.2.2.1 h'.2.2.2.2.1 γ_in h'.2.2.2.2.2)
      else []
  have hspecB := fun i θ k u γ_in (hp : (i, θ, some k, u, γ_in) ∈ batchKeys G d c0 K R0 O W a x i) => by
    have h' := (mem_batchKeys G d c0 K R0 O W a x i θ k u γ_in).1 hp
    have htl := Classical.choose_spec
      ((H4 V G hdeg sl lam O W (a i) (x i) (hBat.row i) h'.1 θ h'.2.1).1
        k h'.2.2.1 u h'.2.2.2.1 h'.2.2.2.2.1 γ_in h'.2.2.2.2.2)
    have htl' : tlBat i θ k u γ_in = Classical.choose
        ((H4 V G hdeg sl lam O W (a i) (x i) (hBat.row i) h'.1 θ h'.2.1).1
          k h'.2.2.1 u h'.2.2.2.1 h'.2.2.2.2.1 γ_in h'.2.2.2.2.2) := by
      dsimp only [tlBat]; rw [dif_pos hp]
    rw [← htl'] at htl
    exact key_batch_spec hd G hdeg sl P lam hc0 hc0_h hR0_2 O hBat.W_nn
      (fun j => (hBat.row j).dart) hCs_ge_c hCs_ge_B hC_nn hC_ge_c (le_max_left Cp_c 3 : Cp_c ≤ Cp)
      tlBat tlFin i θ k u γ_in hp htl
  have hspecF := fun i θ u γ_in (hp : (i, θ, none, u, γ_in) ∈ finKeys G d c0 K R0 O W a x i) => by
    have h' := (mem_finKeys G d c0 K R0 O W a x i θ u γ_in).1 hp
    have htl := Classical.choose_spec
      ((H4 V G hdeg sl lam O W (a i) (x i) (hBat.row i) h'.1 θ h'.2.1).2
        u h'.2.2.1 h'.2.2.2.1 h'.2.2.2.2.1 γ_in h'.2.2.2.2.2)
    have htl' : tlFin i θ u γ_in = Classical.choose
        ((H4 V G hdeg sl lam O W (a i) (x i) (hBat.row i) h'.1 θ h'.2.1).2
          u h'.2.2.1 h'.2.2.2.1 h'.2.2.2.2.1 γ_in h'.2.2.2.2.2) := by
      dsimp only [tlFin]; rw [dif_pos hp]
    rw [← htl'] at htl
    exact key_fin_spec hd G hdeg sl P lam hc0 hc0_h hR0_2 O hBat.W_nn
      (fun j => (hBat.row j).dart) hCs_ge_c hCs_ge_B hC_nn hC_ge_c (le_max_left Cp_c 3 : Cp_c ≤ Cp)
      tlBat tlFin i θ u γ_in hp htl
  let Ω := occOmega G d c0 K R0 O W a x
  let e : Fin Ω.card ≃ {p // p ∈ Ω} := Ω.equivFin.symm
  let oc : Fin Ω.card → Occ V d := fun o => mkOcc G d sl P lam c0 K W a x tlBat tlFin (e o).1
  let rwFn : Fin Ω.card → ι := fun o => (e o).1.1
  refine ⟨Ω.card, oc, rwFn, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro σ _ i γ hγpf
    exact occ_decomp_le G sl P lam hc0 hR0_2 O W (fun j => (hBat.row j).dart) tlBat tlFin σ i γ hγpf
  · intro o
    rcases hp : (e o).1 with ⟨i, θ, opt, u, γ_in⟩
    have hm : (i, θ, opt, u, γ_in) ∈ Ω := hp ▸ (e o).2
    rw [mem_occOmega] at hm
    cases opt with
    | some k =>
      have hb := hm.resolve_right fun h => by
        have := (finKeys_fst G d c0 K R0 O W a x i _ h).2; simp at this
      have hs := hspecB i θ k u γ_in hb
      simpa only [oc, rwFn, hp] using ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1⟩
    | none =>
      have hf := hm.resolve_left fun h => by
        have := (batchKeys_fst G d c0 K R0 O W a x i _ h).2; simp at this
      have hs := hspecF i θ u γ_in hf
      simpa only [oc, rwFn, hp] using ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1⟩
  · intro o σ hσ
    rcases hp : (e o).1 with ⟨i, θ, opt, u, γ_in⟩
    have hm : (i, θ, opt, u, γ_in) ∈ Ω := hp ▸ (e o).2
    rw [mem_occOmega] at hm
    cases opt with
    | some k =>
      have hb := hm.resolve_right fun h => by
        have := (finKeys_fst G d c0 K R0 O W a x i _ h).2; simp at this
      simpa only [oc, hp] using ((hspecB i θ k u γ_in hb).2.2.2.2.2.1 σ hσ).1
    | none =>
      have hf := hm.resolve_left fun h => by
        have := (batchKeys_fst G d c0 K R0 O W a x i _ h).2; simp at this
      simpa only [oc, hp] using ((hspecF i θ u γ_in hf).2.2.2.2.2.1 σ hσ).1
  · intro o σ hσ
    rcases hp : (e o).1 with ⟨i, θ, opt, u, γ_in⟩
    have hm : (i, θ, opt, u, γ_in) ∈ Ω := hp ▸ (e o).2
    rw [mem_occOmega] at hm
    cases opt with
    | some k =>
      have hb := hm.resolve_right fun h => by
        have := (finKeys_fst G d c0 K R0 O W a x i _ h).2; simp at this
      simpa only [oc, hp] using ((hspecB i θ k u γ_in hb).2.2.2.2.2.1 σ hσ).2
    | none =>
      have hf := hm.resolve_left fun h => by
        have := (batchKeys_fst G d c0 K R0 O W a x i _ h).2; simp at this
      simpa only [oc, hp] using ((hspecF i θ u γ_in hf).2.2.2.2.2.1 σ hσ).2
  · intro o t ht
    rcases hp : (e o).1 with ⟨i, θ, opt, u, γ_in⟩
    have hm : (i, θ, opt, u, γ_in) ∈ Ω := hp ▸ (e o).2
    rw [mem_occOmega] at hm
    cases opt with
    | some k =>
      have hb := hm.resolve_right fun h => by
        have := (finKeys_fst G d c0 K R0 O W a x i _ h).2; simp at this
      have h1 := (hspecB i θ k u γ_in hb).2.2.2.2.2.2.1 t (by simpa only [oc, hp] using ht)
      simpa only [rwFn, hp] using ⟨h1.1, h1.2.1⟩
    | none =>
      have hf := hm.resolve_left fun h => by
        have := (batchKeys_fst G d c0 K R0 O W a x i _ h).2; simp at this
      have h1 := (hspecF i θ u γ_in hf).2.2.2.2.2.2.1 t (by simpa only [oc, hp] using ht)
      simpa only [rwFn, hp] using ⟨h1.1, h1.2.1⟩
  · intro o s
    rcases hp : (e o).1 with ⟨i, θ, opt, u, γ_in⟩
    have hm : (i, θ, opt, u, γ_in) ∈ Ω := hp ▸ (e o).2
    rw [mem_occOmega] at hm
    cases opt with
    | some k =>
      have hb := hm.resolve_right fun h => by
        have := (finKeys_fst G d c0 K R0 O W a x i _ h).2; simp at this
      simpa only [oc, hp] using (hspecB i θ k u γ_in hb).2.2.2.2.2.2.2.1 s
    | none =>
      have hf := hm.resolve_left fun h => by
        have := (batchKeys_fst G d c0 K R0 O W a x i _ h).2; simp at this
      simpa only [oc, hp] using (hspecF i θ u γ_in hf).2.2.2.2.2.2.2.1 s
  · intro i γ
    exact occ_insertion_le hd G hdeg sl P lam hc0 hc0_h hR0_2 O W (fun j => (hBat.row j).dart)
      hε0h hC_nn hC_ge_ins tlBat tlFin i γ
  · intro v s r
    exact occ_reversal_le hd G hdeg sl P lam hc0 hc0_h hR0_2 O hBat.W_nn hBat.mult_le
      hε0 hC_nn (le_max_right _ _) hC_ge_rev tlBat tlFin
      (fun i θ k u γ_in hp => let hs := hspecB i θ k u γ_in hp
        ⟨hs.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1,
          fun t ht => (hs.2.2.2.2.2.2.1 t ht).2.2, hs.2.2.2.2.2.2.2.2⟩)
      (fun i θ u γ_in hp => let hs := hspecF i θ u γ_in hp
        ⟨hs.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1,
          fun t ht => (hs.2.2.2.2.2.2.1 t ht).2.2, hs.2.2.2.2.2.2.2.2⟩)
      v s r

end CritFPTAS.SCOverlap
