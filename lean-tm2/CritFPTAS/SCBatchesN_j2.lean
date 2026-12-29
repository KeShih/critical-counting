import CritFPTAS.SCBatchesStmts
import CritFPTAS.SCTransportFinal
import CritFPTAS.WalksCycleA

/-!
# SC-BATCHES node [J2] `j2`: proof of `J2Stmt` (`proof/batches.md:28-38`, `SCBatchesNodes.lean:25`)

Inputs: `SCCutsPre.P4Stmt d`, `SCCutsPre.P6Stmt d`. Sorry-free.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Finset

namespace CritFPTAS.SCBatches.N

open CritFPTAS.SCBatches

namespace j2_aux

/-! ## Section 1: Basic `V`, `V₀`, `Rsc`, and elementary inequalities -/

lemma nat_le_pow_self {d : ℕ} (hd : 2 ≤ d) (R : ℕ) : (R : ℝ) ≤ (d : ℝ) ^ R := by
  have h1 : R ≤ 2 ^ R := le_of_lt Nat.lt_two_pow_self
  have h2 : 2 ^ R ≤ d ^ R := Nat.pow_le_pow_left hd R
  exact_mod_cast h1.trans h2

lemma jHor_le {d : ℕ} (hd : 2 ≤ d) {R : ℕ} (hR : 1 ≤ R) :
    (jHor d R : ℝ) ≤ 42 * (d : ℝ) ^ R := by
  unfold jHor
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 1 ≤ d)
  have h1d : (1 : ℝ) ≤ (d : ℝ) ^ R := one_le_pow₀ hd1
  have hRd : (R : ℝ) ≤ (d : ℝ) ^ R := nat_le_pow_self hd R
  have hceil : (⌈(d : ℝ) ^ R⌉₊ : ℝ) ≤ (d : ℝ) ^ R + 1 :=
    (Nat.ceil_lt_add_one (by positivity)).le
  push_cast
  linarith

lemma three_mul_le_jHor {d : ℕ} {R : ℕ} : 3 * R ≤ jHor d R := by
  unfold jHor; omega

lemma sop_nonneg {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : ℕ) {g : V → ℝ} (hg : ∀ y, 0 ≤ g y) (x : V) : 0 ≤ SCTransport.Sop G d g x := by
  unfold SCTransport.Sop
  exact Finset.sum_nonneg fun l _ => mul_nonneg (by positivity)
    (Finset.sum_nonneg fun y _ => mul_nonneg (SCPos0.greenLen_nonneg G d l x y) (hg y))

lemma cutCharge_nonneg {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d : ℕ} (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) (x : V) :
    0 ≤ SCCutsPre.cutCharge G d x := by
  unfold SCCutsPre.cutCharge
  have h1 : 0 ≤ ∑' j : ℕ, ((1 + (j : ℝ)) ^ 6)⁻¹ * Walks.failProb G d j x :=
    tsum_nonneg fun j => mul_nonneg (by positivity)
      (Walks.failProb_nonneg (G := G) (by omega) hdeg j x)
  have h2 := SCPos0.cycleSum_nonneg G d x
  have h3 : 0 ≤ SCGen.degDefect G d x := by
    unfold SCGen.degDefect
    have hdx : (G.degree x : ℝ) ≤ (d : ℝ) + 1 := by exact_mod_cast hdeg x
    have : (G.degree x : ℝ) / ((d : ℝ) + 1) ≤ 1 := (div_le_one (by positivity)).2 hdx
    linarith
  linarith

lemma one_le_greenLen_zero {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (d : ℕ) (x : V) : 1 ≤ Walks.greenLen G d 0 x x := by
  unfold Walks.greenLen
  have hmem : SimpleGraph.Path.nil ∈
      (univ : Finset (G.Path x x)).filter (fun p => p.1.length = 0) := by
    simp
  have h := Finset.single_le_sum
    (f := fun p : G.Path x x => ((d : ℝ)⁻¹) ^ p.1.length)
    (fun _ _ => pow_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) _) hmem
  simpa using h

lemma V0c_pos {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {d : ℕ} (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) (x : V) :
    0 < SCCutsPre.V0c G d x := by
  unfold SCCutsPre.V0c SCTransport.V0
  refine lt_min zero_lt_one ?_
  set g : V → ℝ := fun y => SCPos0.posE G d y + (Fintype.card V : ℝ)⁻¹ + SCCutsPre.cutCharge G d y
  have hg : ∀ y, 0 ≤ g y := fun y =>
    add_nonneg (add_nonneg (SCPos0.posE_nonneg G d y) (by positivity))
      (cutCharge_nonneg G hd hdeg y)
  have hcard : 0 < Fintype.card V := Fintype.card_pos_iff.2 ⟨x⟩
  have hgx : 0 < g x := by
    have h1 : 0 < (Fintype.card V : ℝ)⁻¹ := inv_pos.2 (Nat.cast_pos.2 hcard)
    have h2 := SCPos0.posE_nonneg G d x
    have h3 := cutCharge_nonneg G hd hdeg x
    dsimp [g]; linarith
  have h0mem : 0 ∈ range (Fintype.card V) := mem_range.2 hcard
  have hterm : 0 < (((1 : ℝ) + (0 : ℕ)) ^ 4)⁻¹ * ∑ y, Walks.greenLen G d 0 x y * g y := by
    have hsum : Walks.greenLen G d 0 x x * g x ≤ ∑ y, Walks.greenLen G d 0 x y * g y :=
      Finset.single_le_sum (fun y _ => mul_nonneg (SCPos0.greenLen_nonneg G d 0 x y) (hg y))
        (mem_univ x)
    have hge : g x ≤ Walks.greenLen G d 0 x x * g x := by
      have := mul_le_mul_of_nonneg_right (one_le_greenLen_zero G d x) hgx.le
      simpa using this
    have hpos : 0 < ∑ y, Walks.greenLen G d 0 x y * g y := lt_of_lt_of_le (lt_of_lt_of_le hgx hge) hsum
    simpa using hpos
  unfold SCTransport.Sop
  exact lt_of_lt_of_le hterm (Finset.single_le_sum
    (f := fun l => (((1 : ℝ) + (l : ℕ)) ^ 4)⁻¹ * ∑ y, Walks.greenLen G d l x y * g y)
    (fun l _ => mul_nonneg (by positivity)
      (Finset.sum_nonneg fun y _ => mul_nonneg (SCPos0.greenLen_nonneg G d l x y) (hg y))) h0mem)

lemma V0c_le_Vc {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : ℕ) {W : V → ℝ} (hW : ∀ z, 0 ≤ W z) (x : V) :
    SCCutsPre.V0c G d x ≤ SCCutsPre.Vc G d W x := by
  unfold SCCutsPre.Vc SCTransport.Vfun SCCutsPre.V0c
  refine le_min (min_le_left _ _) ?_
  have hs := sop_nonneg G d hW x
  linarith

lemma Vc_pos_le_one {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d : ℕ} (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1)
    {W : V → ℝ} (hW : ∀ z, 0 ≤ W z) (x : V) :
    0 < SCCutsPre.Vc G d W x ∧ SCCutsPre.Vc G d W x ≤ 1 :=
  ⟨lt_of_lt_of_le (V0c_pos G hd hdeg x) (V0c_le_Vc G d hW x), min_le_left _ _⟩

lemma Rsc_pos {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : ℕ) (c0 : ℝ) (W : V → ℝ) (x : V) : 1 ≤ Rsc G d c0 W x := by
  unfold Rsc
  exact Nat.one_le_pow _ _ (by omega)

lemma scale_lower_Rsc {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d : ℕ} (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1)
    {c0 : ℝ} (hc0 : 0 < c0) {W : V → ℝ} (hW : ∀ z, 0 ≤ W z) (x : V) :
    (d : ℝ) ^ (-(2 * (Rsc G d c0 W x : ℝ)) / c0) < SCCutsPre.Vc G d W x := by
  have hV := Vc_pos_le_one G hd hdeg hW x
  have h := (SCTransport.scale_bounds hd hc0 hV.1 hV.2).1
  simpa [Rsc] using h

lemma scale_upper_Rsc {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d : ℕ} (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1)
    {c0 : ℝ} (hc0 : 0 < c0) {W : V → ℝ} (hW : ∀ z, 0 ≤ W z) (x : V)
    (hR : 2 ≤ Rsc G d c0 W x) :
    SCCutsPre.Vc G d W x ≤ (d : ℝ) ^ (-(Rsc G d c0 W x : ℝ) / c0) := by
  have hV := Vc_pos_le_one G hd hdeg hW x
  have hidx : 1 ≤ SCTransport.scIdx d c0 (SCCutsPre.Vc G d W x) := by
    by_contra h0
    have h0' : SCTransport.scIdx d c0 (SCCutsPre.Vc G d W x) = 0 := by omega
    unfold Rsc at hR; rw [h0'] at hR; omega
  have h := (SCTransport.scale_bounds hd hc0 hV.1 hV.2).2 hidx
  simpa [Rsc] using h

lemma Vc_le_rpow_four_fifths {d : ℕ} (hd : 2 ≤ d) {c0 v : ℝ} (hc0 : 0 < c0) (hv : 0 < v)
    {R : ℕ} (hvu : v ≤ (d : ℝ) ^ (-(R : ℝ) / c0)) :
    v ≤ (d : ℝ) ^ (-(R : ℝ) / (5 * c0)) * v ^ ((4 : ℝ) / 5) := by
  have hd0 : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hsplit : v = v ^ ((1 : ℝ) / 5) * v ^ ((4 : ℝ) / 5) := by
    rw [← Real.rpow_add hv]; norm_num
  have h15 : v ^ ((1 : ℝ) / 5) ≤ (d : ℝ) ^ (-(R : ℝ) / (5 * c0)) := by
    calc v ^ ((1 : ℝ) / 5)
        ≤ ((d : ℝ) ^ (-(R : ℝ) / c0)) ^ ((1 : ℝ) / 5) :=
          Real.rpow_le_rpow hv.le hvu (by norm_num)
      _ = (d : ℝ) ^ ((-(R : ℝ) / c0) * ((1 : ℝ) / 5)) :=
          (Real.rpow_mul hd0.le _ _).symm
      _ = (d : ℝ) ^ (-(R : ℝ) / (5 * c0)) := by congr 1; ring
  calc v = v ^ ((1 : ℝ) / 5) * v ^ ((4 : ℝ) / 5) := hsplit
    _ ≤ (d : ℝ) ^ (-(R : ℝ) / (5 * c0)) * v ^ ((4 : ℝ) / 5) :=
        mul_le_mul_of_nonneg_right h15 (Real.rpow_nonneg hv.le _)

/-! ## Section 2: Structure of `batches R θ` on `parSet c0 K R` -/

lemma mem_parSet_iff {c0 : ℝ} {K R : ℕ} {θ : RPar K (nbMax c0)} :
    θ ∈ parSet c0 K R ↔
      (∀ h : Fin K, θ.1 h ∈ lenSet c0 R) ∧
      (∀ h : Fin K, ∀ b : Fin (nbMax c0), θ.2 h b ∈ depSet R) := by
  simp [parSet, Fintype.mem_piFinset]

lemma nbIn_lt_nbMax {c0 : ℝ} (hc0 : 0 < c0) {R ℓ : ℕ} (hR : 1 ≤ R)
    (hℓ : ℓ ≤ ⌊10 * (R : ℝ) / c0⌋₊) : nbIn R ℓ < nbMax c0 := by
  unfold nbIn nbMax
  have h1 : (ℓ : ℝ) ≤ 10 * (R : ℝ) / c0 :=
    (Nat.cast_le.2 hℓ).trans (Nat.floor_le (by positivity))
  have h2 : 10 / c0 ≤ (⌈10 / c0⌉₊ : ℝ) := Nat.le_ceil _
  have h3 : (ℓ : ℝ) ≤ (⌈10 / c0⌉₊ : ℝ) * (R : ℝ) := by
    calc (ℓ : ℝ) ≤ 10 * (R : ℝ) / c0 := h1
      _ = (10 / c0) * (R : ℝ) := by ring
      _ ≤ (⌈10 / c0⌉₊ : ℝ) * (R : ℝ) := mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg R)
  have hℓnat : ℓ ≤ ⌈10 / c0⌉₊ * R := by exact_mod_cast h3
  have hlt : ℓ + R - 1 < (⌈10 / c0⌉₊ + 1) * R := by
    have : ⌈10 / c0⌉₊ * R + R = (⌈10 / c0⌉₊ + 1) * R := by ring
    omega
  exact (Nat.div_lt_iff_lt_mul (by omega)).2 hlt

lemma nbIn_pos {c0 : ℝ} (hc0 : 0 < c0) {R ℓ : ℕ} (hR : 1 ≤ R)
    (hℓ : ⌈5 * (R : ℝ) / c0⌉₊ ≤ ℓ) : 1 ≤ nbIn R ℓ := by
  unfold nbIn
  have hpos : 0 < 5 * (R : ℝ) / c0 := by positivity
  have hcpos : 1 ≤ ⌈5 * (R : ℝ) / c0⌉₊ := Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 hpos).ne'
  exact (Nat.le_div_iff_mul_le (by omega)).2 (by omega)

lemma blkStart_succ {K NB : ℕ} (θ : RPar K NB) (h : Fin K) :
    blkStart θ (h.1 + 1) = blkStart θ h.1 + θ.1 h := by
  unfold blkStart
  have : ∀ h' : Fin K, (if (h' : ℕ) < h.1 + 1 then θ.1 h' else 0) =
      (if (h' : ℕ) < h.1 then θ.1 h' else 0) + (if h' = h then θ.1 h' else 0) := by
    intro h'
    by_cases hlt : (h' : ℕ) < h.1
    · have hne : h' ≠ h := fun he => by subst he; omega
      rw [if_pos (by omega), if_pos hlt, if_neg hne, add_zero]
    · by_cases heq : h' = h
      · subst heq; simp
      · have hne' : (h' : ℕ) ≠ h.1 := fun h1 => heq (Fin.ext h1)
        rw [if_neg (by omega), if_neg hlt, if_neg heq, add_zero]
  simp_rw [this, Finset.sum_add_distrib]
  simp

lemma blkStart_zero {K NB : ℕ} (θ : RPar K NB) : blkStart θ 0 = 0 := by
  unfold blkStart; simp

lemma totLen_le_Bc_mul_R {c0 : ℝ} (hc0 : 0 < c0) {K R : ℕ} {θ : RPar K (nbMax c0)}
    (hθ : θ ∈ parSet c0 K R) : totLen θ ≤ Bc c0 K * R := by
  have hlen : ∀ h : Fin K, θ.1 h ≤ ⌊10 * (R : ℝ) / c0⌋₊ := fun h => by
    have hm := (mem_parSet_iff.1 hθ).1 h
    simp only [lenSet, mem_filter, mem_Icc] at hm
    exact hm.1.2
  have hsum : (totLen θ : ℝ) ≤ (K : ℝ) * (10 * (R : ℝ) / c0) := by
    unfold totLen blkStart
    have h1 : (∑ h' : Fin K, if (h' : ℕ) < K then θ.1 h' else 0) = ∑ h' : Fin K, θ.1 h' :=
      Finset.sum_congr rfl fun h' _ => if_pos h'.2
    rw [h1, Nat.cast_sum]
    calc ∑ h' : Fin K, (θ.1 h' : ℝ)
        ≤ ∑ _h' : Fin K, (10 * (R : ℝ) / c0) :=
          Finset.sum_le_sum fun h' _ => (Nat.cast_le.2 (hlen h')).trans (Nat.floor_le (by positivity))
      _ = (K : ℝ) * (10 * (R : ℝ) / c0) := by simp
  have h2 : (K : ℝ) * (10 * (R : ℝ) / c0) ≤ (Bc c0 K : ℝ) * (R : ℝ) := by
    unfold Bc
    have hceil : 11 * (K : ℝ) / c0 ≤ (⌈11 * (K : ℝ) / c0⌉₊ : ℝ) := Nat.le_ceil _
    push_cast
    have h10 : 10 * (K : ℝ) / c0 ≤ 11 * (K : ℝ) / c0 :=
      div_le_div_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) K]) hc0.le
    have hR0 : (0 : ℝ) ≤ (R : ℝ) := Nat.cast_nonneg R
    calc (K : ℝ) * (10 * (R : ℝ) / c0) = (10 * (K : ℝ) / c0) * (R : ℝ) := by ring
      _ ≤ ((⌈11 * (K : ℝ) / c0⌉₊ : ℝ) + 10) * (R : ℝ) :=
          mul_le_mul_of_nonneg_right (by linarith) hR0
  exact_mod_cast hsum.trans h2

lemma nBat_le {c0 : ℝ} (hc0 : 0 < c0) {K R : ℕ} (hR : 1 ≤ R) {θ : RPar K (nbMax c0)}
    (hθ : θ ∈ parSet c0 K R) : nBat R θ ≤ K * nbMax c0 := by
  unfold nBat batches
  rw [List.length_flatMap]
  have hle : ∀ h ∈ List.finRange K,
      ((List.range (nbIn R (θ.1 h))).map (fun b =>
        ({ blk := h, start := blkStart θ h + b * R, len := min R (θ.1 h - b * R),
           dep := depAt θ R h b, lastInBlk := decide (b + 1 = nbIn R (θ.1 h)) } : Bat))).length ≤
      nbMax c0 := by
    intro h _
    rw [List.length_map, List.length_range]
    have hm := (mem_parSet_iff.1 hθ).1 h
    simp only [lenSet, mem_filter, mem_Icc] at hm
    exact (nbIn_lt_nbMax hc0 hR hm.1.2).le
  calc (List.map _ (List.finRange K)).sum
      ≤ (List.map (fun _ : Fin K => nbMax c0) (List.finRange K)).sum :=
        List.sum_le_sum fun h hh => hle h hh
    _ = K * nbMax c0 := by simp

lemma batAt_mem_batches {K NB : ℕ} (R : ℕ) (θ : RPar K NB) {k : ℕ} (hk : k < nBat R θ) :
    batAt R θ k ∈ batches R θ := by
  unfold batAt nBat at *
  rw [List.getD_eq_getElem _ _ hk]
  exact List.getElem_mem hk

lemma batAt_bounds {c0 : ℝ} (hc0 : 0 < c0) {K R : ℕ} (hR : 1 ≤ R) {θ : RPar K (nbMax c0)}
    (hθ : θ ∈ parSet c0 K R) {k : ℕ} (hk : k < nBat R θ) :
    1 ≤ (batAt R θ k).len ∧ (batAt R θ k).len ≤ R ∧
    2 * R ≤ (batAt R θ k).dep ∧ (batAt R θ k).dep ≤ 3 * R := by
  have hmem := batAt_mem_batches R θ hk
  unfold batches at hmem
  rw [List.mem_flatMap] at hmem
  obtain ⟨h, _, hb⟩ := hmem
  rw [List.mem_map] at hb
  obtain ⟨b, hb_mem, hbeq⟩ := hb
  rw [List.mem_range] at hb_mem
  have hm := (mem_parSet_iff.1 hθ).1 h
  simp only [lenSet, mem_filter, mem_Icc] at hm
  have hblt : b < nbMax c0 := lt_trans hb_mem (nbIn_lt_nbMax hc0 hR hm.1.2)
  have hdep := (mem_parSet_iff.1 hθ).2 h ⟨b, hblt⟩
  simp only [depSet, mem_Icc] at hdep
  have hbr : b * R < θ.1 h := by
    unfold nbIn at hb_mem
    have h1 : b + 1 ≤ (θ.1 h + R - 1) / R := hb_mem
    have h2 : (b + 1) * R ≤ θ.1 h + R - 1 := (Nat.le_div_iff_mul_le (by omega)).1 h1
    have h3 : (b + 1) * R = b * R + R := by ring
    omega
  rw [← hbeq]
  simp only [depAt, hblt, ↓reduceDIte]
  exact ⟨le_min hR (by omega), min_le_left _ _, hdep.1, hdep.2⟩

/-- One block's batch list. -/
private def blkBats {K NB : ℕ} (R : ℕ) (θ : RPar K NB) (h : Fin K) : List Bat :=
  (List.range (nbIn R (θ.1 h))).map (fun b =>
    ⟨h, blkStart θ h + b * R, min R (θ.1 h - b * R), depAt θ R h b,
      decide (b + 1 = nbIn R (θ.1 h))⟩)

private lemma blkBats_chain {K NB : ℕ} (R : ℕ) (hR : 1 ≤ R) (θ : RPar K NB) (h : Fin K)
    (hpos : 1 ≤ θ.1 h) :
    (blkBats R θ h) ≠ [] ∧
    ((blkBats R θ h).headD ⟨K, totLen θ, 0, R, true⟩).start = blkStart θ h ∧
    (((blkBats R θ h).getLastD ⟨K, totLen θ, 0, R, true⟩).start +
      ((blkBats R θ h).getLastD ⟨K, totLen θ, 0, R, true⟩).len = blkStart θ (h.1 + 1)) ∧
    (blkBats R θ h).IsChain (fun B₁ B₂ => B₁.start + B₁.len = B₂.start) := by
  set n := nbIn R (θ.1 h) with hn_def
  have hn : 1 ≤ n := (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
  have hne : blkBats R θ h ≠ [] := by
    simp [blkBats, List.range_eq_nil]; omega
  refine ⟨hne, ?_, ?_, ?_⟩
  · have h0 : 0 < (blkBats R θ h).length := List.length_pos_iff.2 hne
    rw [List.headD_eq_head?, List.head?_eq_getElem?, List.getElem?_eq_getElem h0]
    simp [blkBats]
  · have hlen : (blkBats R θ h).length = n := by simp [blkBats, n]
    have hlast : (blkBats R θ h).getLastD ⟨K, totLen θ, 0, R, true⟩ =
        (blkBats R θ h)[n - 1]'(by omega) := by
      rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?,
        List.getElem?_eq_getElem (by omega), Option.getD_some]
      congr 1; omega
    rw [hlast]
    simp only [blkBats, List.getElem_map, List.getElem_range]
    have hn_eq : n = (θ.1 h + R - 1) / R := rfl
    have hlt : (n - 1) * R < θ.1 h := by
      have h1 : n ≤ (θ.1 h + R - 1) / R := le_rfl
      have h2 : n * R ≤ θ.1 h + R - 1 := (Nat.le_div_iff_mul_le (by omega)).1 h1
      have h3 : n * R = (n - 1) * R + R := by
        rw [← Nat.add_one_mul, Nat.sub_add_cancel hn]
      omega
    have hge : θ.1 h ≤ n * R := by
      have h1 : (θ.1 h + R - 1) / R < n + 1 := by omega
      have h2 : θ.1 h + R - 1 < (n + 1) * R := (Nat.div_lt_iff_lt_mul (by omega)).1 h1
      have h3 : (n + 1) * R = n * R + R := by ring
      omega
    have hmin : min R (θ.1 h - (n - 1) * R) = θ.1 h - (n - 1) * R := by
      have h3 : n * R = (n - 1) * R + R := by
        rw [← Nat.add_one_mul, Nat.sub_add_cancel hn]
      exact min_eq_right (by omega)
    rw [hmin, blkStart_succ]
    omega
  · rw [List.isChain_iff_getElem]
    intro i hi
    simp only [blkBats, List.length_map, List.length_range, nbIn] at hi
    simp only [blkBats, List.getElem_map, List.getElem_range]
    have hlt : (i + 1) * R < θ.1 h := by
      have h1 : i + 2 ≤ (θ.1 h + R - 1) / R := by omega
      have h2 : (i + 2) * R ≤ θ.1 h + R - 1 := (Nat.le_div_iff_mul_le (by omega)).1 h1
      have h3 : (i + 2) * R = (i + 1) * R + R := by ring
      omega
    have hmin : min R (θ.1 h - i * R) = R := by
      have : (i + 1) * R = i * R + R := by ring
      exact min_eq_left (by omega)
    rw [hmin]
    have : (i + 1) * R = i * R + R := by ring
    omega

private lemma batches_chain_prefix {K NB : ℕ} (R : ℕ) (hR : 1 ≤ R) (θ : RPar K NB)
    (hpos : ∀ h : Fin K, 1 ≤ θ.1 h) :
    ∀ m (hm : m ≤ K),
      let L := ((List.finRange K).take m).flatMap (blkBats R θ)
      L.IsChain (fun B₁ B₂ => B₁.start + B₁.len = B₂.start) ∧
      (L ≠ [] → (L.headD ⟨K, totLen θ, 0, R, true⟩).start = 0) ∧
      (m = 0 → L = []) ∧
      (0 < m → L ≠ [] ∧ (L.getLastD ⟨K, totLen θ, 0, R, true⟩).start +
        (L.getLastD ⟨K, totLen θ, 0, R, true⟩).len = blkStart θ m) := by
  intro m
  induction m with
  | zero =>
    intro _
    simp
  | succ m ih =>
    intro hm
    have hm' : m ≤ K := by omega
    obtain ⟨hch, hhd, hnil, hlast⟩ := ih hm'
    have htake : (List.finRange K).take (m + 1) =
        (List.finRange K).take m ++ [⟨m, by omega⟩] := by
      have hlt : m < (List.finRange K).length := by simp; omega
      rw [List.take_succ_eq_append_getElem hlt]
      simp
    set L₁ := ((List.finRange K).take m).flatMap (blkBats R θ) with hL₁
    set hfin : Fin K := ⟨m, by omega⟩
    set L₂ := blkBats R θ hfin with hL₂
    have hL : ((List.finRange K).take (m + 1)).flatMap (blkBats R θ) = L₁ ++ L₂ := by
      rw [htake, List.flatMap_append]; simp [L₁, L₂]
    obtain ⟨hL₂ne, hL₂hd, hL₂last, hL₂ch⟩ := blkBats_chain R hR θ hfin (hpos hfin)
    rw [hL]
    refine ⟨?_, ?_, by omega, fun _ => ?_⟩
    · refine List.isChain_append.2 ⟨hch, hL₂ch, fun a ha b hb => ?_⟩
      have hL₁ne : L₁ ≠ [] := by intro h; rw [h] at ha; simp at ha
      have hmpos : 0 < m := by
        by_contra h0
        have hm0 : m = 0 := by omega
        exact hL₁ne (hnil hm0)
      have ha' : a = L₁.getLastD ⟨K, totLen θ, 0, R, true⟩ := by
        rw [List.getLastD_eq_getLast?, ha]; rfl
      have hb' : b = L₂.headD ⟨K, totLen θ, 0, R, true⟩ := by
        rw [List.headD_eq_head?, hb]; rfl
      rw [ha', hb', (hlast hmpos).2, hL₂hd]
    · intro _
      by_cases hm0 : m = 0
      · rw [hnil hm0, List.nil_append, hL₂hd]
        change blkStart θ m = 0
        rw [hm0, blkStart_zero]
      · have hL₁ne := (hlast (by omega)).1
        have hhd_eq : (L₁ ++ L₂).headD ⟨K, totLen θ, 0, R, true⟩ =
            L₁.headD ⟨K, totLen θ, 0, R, true⟩ := by
          rw [List.headD_eq_head?, List.headD_eq_head?, List.head?_append_of_ne_nil _ hL₁ne]
        rw [hhd_eq]
        exact hhd hL₁ne
    · refine ⟨List.append_ne_nil_of_right_ne_nil _ hL₂ne, ?_⟩
      have hlast_eq : (L₁ ++ L₂).getLastD ⟨K, totLen θ, 0, R, true⟩ =
          L₂.getLastD ⟨K, totLen θ, 0, R, true⟩ := by
        rw [List.getLastD_eq_getLast?, List.getLastD_eq_getLast?,
          List.getLast?_append_of_ne_nil _ hL₂ne]
      rw [hlast_eq]
      exact hL₂last

lemma batAt_start_end {K NB : ℕ} (R : ℕ) (θ : RPar K NB) :
    (batAt R θ (nBat R θ)).start = totLen θ := by
  unfold batAt nBat
  rw [List.getD_eq_default _ _ le_rfl]

lemma batAt_start_zero {c0 : ℝ} (hc0 : 0 < c0) {K R : ℕ} (hR : 1 ≤ R) {θ : RPar K (nbMax c0)}
    (hθ : θ ∈ parSet c0 K R) : (batAt R θ 0).start = 0 := by
  have hpos : ∀ h : Fin K, 1 ≤ θ.1 h := fun h => by
    have hm := (mem_parSet_iff.1 hθ).1 h
    simp only [lenSet, mem_filter, mem_Icc] at hm
    have hcpos : 1 ≤ ⌈5 * (R : ℝ) / c0⌉₊ :=
      Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 (by positivity)).ne'
    exact hcpos.trans hm.1.1
  by_cases hK : K = 0
  · subst hK
    have hn0 : nBat R θ = 0 := by simp [nBat, batches]
    have h0eq : batAt R θ 0 = batAt R θ (nBat R θ) := by rw [hn0]
    rw [h0eq, batAt_start_end, totLen, blkStart]; simp
  · have h := batches_chain_prefix R hR θ hpos K le_rfl
    have htake : (List.finRange K).take K = List.finRange K := by
      rw [List.take_of_length_le]; simp
    simp only [htake] at h
    have hbat : (List.finRange K).flatMap (blkBats R θ) = batches R θ := rfl
    rw [hbat] at h
    have hne : batches R θ ≠ [] := (h.2.2.2 (by omega)).1
    have h0lt : 0 < (batches R θ).length := List.length_pos_iff.2 hne
    have h0eq : batAt R θ 0 = (batches R θ).headD ⟨K, totLen θ, 0, R, true⟩ := by
      unfold batAt
      rw [List.getD_eq_getElem _ _ h0lt, List.headD_eq_head?, List.head?_eq_getElem?,
        List.getElem?_eq_getElem h0lt]; rfl
    rw [h0eq]
    exact h.2.1 hne

lemma batAt_start_succ {c0 : ℝ} (hc0 : 0 < c0) {K R : ℕ} (hR : 1 ≤ R) {θ : RPar K (nbMax c0)}
    (hθ : θ ∈ parSet c0 K R) {k : ℕ} (hk : k < nBat R θ) :
    (batAt R θ k).start + (batAt R θ k).len = (batAt R θ (k + 1)).start := by
  have hpos : ∀ h : Fin K, 1 ≤ θ.1 h := fun h => by
    have hm := (mem_parSet_iff.1 hθ).1 h
    simp only [lenSet, mem_filter, mem_Icc] at hm
    have hcpos : 1 ≤ ⌈5 * (R : ℝ) / c0⌉₊ :=
      Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 (by positivity)).ne'
    exact hcpos.trans hm.1.1
  have h := batches_chain_prefix R hR θ hpos K le_rfl
  have htake : (List.finRange K).take K = List.finRange K := by
    rw [List.take_of_length_le]; simp
  simp only [htake] at h
  have hbat : (List.finRange K).flatMap (blkBats R θ) = batches R θ := rfl
  rw [hbat] at h
  by_cases hlt : k + 1 < nBat R θ
  · have hch := List.isChain_iff_getElem.1 h.1 k (by unfold nBat at hlt; exact hlt)
    unfold batAt
    rw [List.getD_eq_getElem _ _ hk, List.getD_eq_getElem _ _ hlt]
    exact hch
  · have hkeq : k + 1 = nBat R θ := by omega
    have hKpos : 0 < K := by
      by_contra hK0
      have hK' : K = 0 := by omega
      subst hK'
      simp [nBat, batches] at hk
    rw [hkeq, batAt_start_end]
    have hlast_eq : batAt R θ k = (batches R θ).getLastD ⟨K, totLen θ, 0, R, true⟩ := by
      unfold batAt nBat at *
      rw [List.getD_eq_getElem _ _ hk, List.getLastD_eq_getLast?, List.getLast?_eq_getElem?]
      simp [show (batches R θ).length - 1 = k by omega, hk]
    rw [hlast_eq]
    exact (h.2.2.2 hKpos).2

lemma batAt_start_mono {c0 : ℝ} (hc0 : 0 < c0) {K R : ℕ} (hR : 1 ≤ R) {θ : RPar K (nbMax c0)}
    (hθ : θ ∈ parSet c0 K R) {k₁ k₂ : ℕ} (h12 : k₁ ≤ k₂) (h2 : k₂ ≤ nBat R θ) :
    (batAt R θ k₁).start ≤ (batAt R θ k₂).start := by
  induction k₂, h12 using Nat.le_induction with
  | base => exact le_rfl
  | succ m h1m ih =>
    have hm : m < nBat R θ := by omega
    calc (batAt R θ k₁).start ≤ (batAt R θ m).start := ih (by omega)
      _ ≤ (batAt R θ m).start + (batAt R θ m).len := Nat.le_add_right _ _
      _ = (batAt R θ (m + 1)).start := batAt_start_succ hc0 hR hθ hm

lemma batAt_start_strictMono {c0 : ℝ} (hc0 : 0 < c0) {K R : ℕ} (hR : 1 ≤ R)
    {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R) {k₁ k₂ : ℕ}
    (h12 : k₁ < k₂) (h2 : k₂ ≤ nBat R θ) :
    (batAt R θ k₁).start + (batAt R θ k₁).len ≤ (batAt R θ k₂).start := by
  rw [batAt_start_succ hc0 hR hθ (by omega)]
  exact batAt_start_mono hc0 hR hθ (by omega) h2

lemma batAt_start_pos {c0 : ℝ} (hc0 : 0 < c0) {K R : ℕ} (hR : 1 ≤ R) {θ : RPar K (nbMax c0)}
    (hθ : θ ∈ parSet c0 K R) {k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ nBat R θ) :
    1 ≤ (batAt R θ k).start := by
  have h1 := batAt_start_strictMono hc0 hR hθ (by omega : 0 < k) hkn
  have hlen := (batAt_bounds hc0 hR hθ (by omega : 0 < nBat R θ)).1
  omega

lemma batAt_start_le_totLen {c0 : ℝ} (hc0 : 0 < c0) {K R : ℕ} (hR : 1 ≤ R)
    {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R) {k : ℕ} (hk : k ≤ nBat R θ) :
    (batAt R θ k).start ≤ totLen θ := by
  rw [← batAt_start_end R θ]
  exact batAt_start_mono hc0 hR hθ hk le_rfl

lemma chkFin_iff_chkAt {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (d : ℕ) (c0 : ℝ) (W : V → ℝ) (O : Finset V) {K NB : ℕ}
    (R : ℕ) (θ : RPar K NB) (a₀ x : V) (u : List V) :
    chkFin G d c0 W O R θ a₀ x u ↔ chkAt G d c0 W O R θ a₀ x u (nBat R θ) := by
  unfold chkFin chkAt
  rw [batAt_start_end]

open Classical in
lemma failMass_eq_sum {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (d : ℕ) (c0 : ℝ) (W : V → ℝ) (O : Finset V) {K NB : ℕ}
    (R : ℕ) (θ : RPar K NB) (a₀ x : V) :
    failMass G d c0 W O R θ a₀ x =
      ∑ k ∈ range (nBat R θ + 1), ∑ u ∈ rtPre G a₀ x (batAt R θ k).start,
        ((d : ℝ)⁻¹) ^ (batAt R θ k).start *
          (if okBef G d c0 W O R θ a₀ x u k ∧ ¬ chkAt G d c0 W O R θ a₀ x u k then 1 else 0) := by
  unfold failMass
  rw [Finset.sum_range_succ, batAt_start_end]
  congr 1
  refine Finset.sum_congr rfl fun u _ => ?_
  simp only [chkFin_iff_chkAt]

/-! ## Section 3: Path counting, `rtPre`, `bPlus`, and `greenLen` -/

section paths

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Surviving simple paths of length `k` from `z` avoiding `a` and `O` after the start. -/
def survFull (O : Finset V) (a z : V) (k : ℕ) : Finset (List V) :=
  (Walks.pfrom G z).filter (fun l => l.length = k + 1 ∧ a ∉ l ∧ ∀ v ∈ l.tail, v ∉ O)

lemma bPlus_eq_card (d : ℕ) (O : Finset V) (a z : V) (J : ℕ) :
    SCCutsPre.bPlus G d O a z J = 1 - ((survFull G O a z J).card : ℝ) * ((d : ℝ)⁻¹) ^ J := by
  simp [SCCutsPre.bPlus, survFull]

lemma greenLen_eq_sum_pl (d k : ℕ) (x y : V) :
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

lemma sum_pfrom_len_eq_greenLen (d k : ℕ) (x : V) (h : V → ℝ) :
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

lemma split_dropLast_getLastD {l : List V} (hl : l ≠ []) (x : V) :
    l.dropLast ++ [l.getLastD x] = l := by
  have h1 : l.getLastD x = l.getLast hl := by
    rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hl]; rfl
  rw [h1, List.dropLast_append_getLast hl]

lemma getLast?_eq_some_getLastD {l : List V} (hl : l ≠ []) (x : V) :
    l.getLast? = some (l.getLastD x) :=
  (Walks.getLastD_eq_iff hl).1 rfl

lemma getLastD_cons_cons {a b : V} {t : List V} (x : V) :
    (a :: b :: t).getLastD x = (b :: t).getLastD x := by
  simp [List.getLastD_eq_getLast?]

lemma getLastD_append_of_ne_nil {l₁ l₂ : List V} (h₂ : l₂ ≠ []) (x : V) :
    (l₁ ++ l₂).getLastD x = l₂.getLastD x := by
  rw [List.getLastD_eq_getLast?, List.getLastD_eq_getLast?, List.getLast?_append_of_ne_nil _ h₂]

lemma getLastD_cons_eq_append {L₁ A : List V} {x v : V} (hlast : L₁.getLastD x = v) :
    (v :: A).getLastD v = (L₁ ++ A).getLastD x := by
  rcases A with _ | ⟨c, A'⟩
  · rw [List.append_nil, hlast]; simp [List.getLastD_eq_getLast?]
  · rw [getLastD_cons_cons, getLastD_append_of_ne_nil (by simp)]
    rw [List.getLastD_eq_getLast?, List.getLastD_eq_getLast?,
      List.getLast?_eq_some_getLast (by simp : c :: A' ≠ [])]; rfl

lemma isChain_append_of_cons {L₁ A : List V} {v : V} (h₁ : L₁.IsChain G.Adj)
    (hlast : L₁.getLast? = some v) (h₂ : (v :: A).IsChain G.Adj) :
    (L₁ ++ A).IsChain G.Adj := by
  rcases A with _ | ⟨c, A'⟩
  · simpa using h₁
  · have hvc := List.isChain_cons_cons.1 h₂
    refine List.isChain_append.2 ⟨h₁, hvc.2, fun a ha b hb => ?_⟩
    rw [hlast] at ha
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hb
    rw [Option.some.inj ha.symm, ← hb]; exact hvc.1

lemma vtx_eq_getLastD {a₀ x : V} {t : ℕ} {u : List V} (hu : u ∈ rtPre G a₀ x t) :
    vtx x u t = u.getLastD x := by
  have hlen : u.length = t + 1 := (mem_filter.1 hu).2.1
  unfold vtx
  rw [List.getD_eq_getElem _ _ (by omega), List.getLastD_eq_getLast?,
    List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
  simp only [Option.getD_some]
  congr 1; omega

lemma prd_eq_dropLast_getLastD {a₀ x : V} {t : ℕ} (ht : 1 ≤ t) {u : List V}
    (hu : u ∈ rtPre G a₀ x t) :
    prd a₀ u t = u.dropLast.getLastD x := by
  simp only [rtPre, mem_filter] at hu
  unfold prd
  rw [if_neg (by omega), List.getD_eq_getElem _ _ (by omega)]
  have hdl : u.dropLast.length = t := by simp [hu.2.1]
  have hne : u.dropLast ≠ [] := List.ne_nil_of_length_pos (by omega)
  rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, hdl]
  simp only [List.getElem?_eq_getElem (show t - 1 < u.dropLast.length by omega),
    List.getElem_dropLast, Option.getD_some]

lemma prd_adj_vtx_at {a₀ x : V} (hax : G.Adj a₀ x) {t s : ℕ} (hs : s ≤ t) {u : List V}
    (hu : u ∈ rtPre G a₀ x t) : G.Adj (prd a₀ u s) (vtx x u s) := by
  simp only [rtPre, mem_filter, Walks.mem_pfrom] at hu
  obtain ⟨⟨hhead, -, hch⟩, hlen, -⟩ := hu
  by_cases hs0 : s = 0
  · subst hs0
    unfold prd vtx
    rw [if_pos rfl, List.getD_eq_getElem _ _ (by omega)]
    have h0 : u[0]'(by omega) = x := by
      have := List.head?_eq_getElem? (l := u)
      rw [hhead, List.getElem?_eq_getElem (by omega)] at this
      exact Option.some.inj this.symm
    rw [h0]; exact hax
  · unfold prd vtx
    rw [if_neg hs0, List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
    have h := List.isChain_iff_getElem.1 hch (s - 1) (by omega)
    simpa [Nat.sub_add_cancel (by omega : 1 ≤ s)] using h

lemma prd_adj_vtx {a₀ x : V} (hax : G.Adj a₀ x) {t : ℕ} {u : List V}
    (hu : u ∈ rtPre G a₀ x t) : G.Adj (prd a₀ u t) (vtx x u t) :=
  prd_adj_vtx_at G hax le_rfl hu

lemma rtPre_zero {a₀ x : V} (hax : G.Adj a₀ x) : rtPre G a₀ x 0 = {[x]} := by
  ext u
  simp only [rtPre, mem_filter, Walks.mem_pfrom, mem_singleton]
  constructor
  · rintro ⟨⟨hhead, -, -⟩, hlen, -⟩
    rcases u with _ | ⟨y, _ | ⟨z, t⟩⟩
    · simp at hlen
    · simp only [List.head?_cons, Option.some.injEq] at hhead; rw [hhead]
    · simp at hlen
  · rintro rfl
    exact ⟨⟨rfl, List.nodup_singleton _, List.isChain_singleton _⟩, rfl,
      by simp [hax.ne]⟩

lemma rtPre_take {a₀ x : V} {t s : ℕ} (hs : s ≤ t) {u : List V} (hu : u ∈ rtPre G a₀ x t) :
    u.take (s + 1) ∈ rtPre G a₀ x s := by
  simp only [rtPre, mem_filter, Walks.mem_pfrom] at hu ⊢
  obtain ⟨⟨hhead, hnd, hch⟩, hlen, ha⟩ := hu
  have hsplit : u.take (s + 1) ++ u.drop (s + 1) = u := List.take_append_drop (s + 1) u
  have htl : (u.take (s + 1)).length = s + 1 := List.length_take_of_le (by omega)
  have hne : u.take (s + 1) ≠ [] := List.ne_nil_of_length_pos (by omega)
  refine ⟨⟨?_, (List.nodup_append.1 (hsplit.symm ▸ hnd)).1,
    (List.isChain_append.1 (hsplit.symm ▸ hch)).1⟩, htl, fun h => ha (List.mem_of_mem_take h)⟩
  rw [← hsplit, List.head?_append_of_ne_nil _ hne] at hhead
  exact hhead

lemma rtPre_ext_one_card_le {d : ℕ} (hdeg : ∀ v, G.degree v ≤ d + 1) {a₀ x : V}
    (hax : G.Adj a₀ x) {t : ℕ} {u : List V} (hu : u ∈ rtPre G a₀ x t) :
    ((rtPre G a₀ x (t + 1)).filter (fun w => u <+: w)).card ≤ d := by
  have hulen : u.length = t + 1 := (mem_filter.1 hu).2.1
  have hune : u ≠ [] := List.ne_nil_of_length_pos (by omega)
  set N := (G.neighborFinset (u.getLastD x)).erase (prd a₀ u t)
  have hN : N.card ≤ d := by
    have hadj : G.Adj (u.getLastD x) (prd a₀ u t) := by
      rw [← vtx_eq_getLastD G hu]; exact (prd_adj_vtx G hax hu).symm
    rw [Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset G _ _).2 hadj),
      SimpleGraph.card_neighborFinset_eq_degree]
    have := hdeg (u.getLastD x); omega
  refine (Finset.card_le_card_of_injOn (fun w => w.getLastD x) ?_ ?_).trans hN
  · intro w hw
    simp only [Finset.mem_coe, mem_filter, rtPre, Walks.mem_pfrom] at hw
    obtain ⟨⟨⟨-, wnd, wch⟩, wlen, wa⟩, hpre⟩ := hw
    have hwne : w ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hwdl : w.dropLast = u := by
      obtain ⟨r, rfl⟩ := hpre
      have hrlen : r.length = 1 := by simp [hulen] at wlen; omega
      rcases r with _ | ⟨z, _ | ⟨_, _⟩⟩
      · simp at hrlen
      · simp
      · simp at hrlen
    have hsplit : u ++ [w.getLastD x] = w := by
      rw [← hwdl]; exact split_dropLast_getLastD hwne x
    rw [← hsplit] at wnd wch wa
    have hadj : G.Adj (u.getLastD x) (w.getLastD x) :=
      (List.isChain_append.1 wch).2.2 (u.getLastD x) (getLast?_eq_some_getLastD hune x)
        (w.getLastD x) (by simp)
    have hne_prd : w.getLastD x ≠ prd a₀ u t := by
      by_cases ht0 : t = 0
      · subst ht0; simp only [prd, ↓reduceIte]
        intro h; exact wa (by rw [← h]; simp)
      · rw [prd_eq_dropLast_getLastD G (by omega) hu]
        have hdlne : u.dropLast ≠ [] := List.ne_nil_of_length_pos (by simp [hulen]; omega)
        have hmem_u : u.dropLast.getLastD x ∈ u := by
          have : u.dropLast.getLastD x = u.dropLast.getLast hdlne := by
            rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hdlne]; rfl
          rw [this]; exact List.mem_of_mem_dropLast (List.getLast_mem hdlne)
        exact ((List.nodup_append.1 wnd).2.2 _ hmem_u _ (by simp)).symm
    exact Finset.mem_coe.2 (mem_erase.2 ⟨hne_prd, (SimpleGraph.mem_neighborFinset G _ _).2 hadj⟩)
  · intro w₁ hw₁ w₂ hw₂ heq
    simp only [Finset.mem_coe, mem_filter, rtPre] at hw₁ hw₂
    have h1ne : w₁ ≠ [] := List.ne_nil_of_length_pos (by omega)
    have h2ne : w₂ ≠ [] := List.ne_nil_of_length_pos (by omega)
    have h1dl : w₁.dropLast = u := by
      obtain ⟨r, rfl⟩ := hw₁.2
      have hr : r.length = 1 := by simp [hulen] at hw₁; omega
      rcases r with _ | ⟨z, _ | ⟨_, _⟩⟩ <;> simp_all
    have h2dl : w₂.dropLast = u := by
      obtain ⟨r, rfl⟩ := hw₂.2
      have hr : r.length = 1 := by simp [hulen] at hw₂; omega
      rcases r with _ | ⟨z, _ | ⟨_, _⟩⟩ <;> simp_all
    dsimp only at heq
    rw [← split_dropLast_getLastD h1ne x, ← split_dropLast_getLastD h2ne x, h1dl, h2dl, heq]

lemma rtPre_ext_one_card_le_pred {d : ℕ} (hdeg : ∀ v, G.degree v ≤ d + 1) {a₀ x : V}
    (hax : G.Adj a₀ x) {t : ℕ} {u : List V} (hu : u ∈ rtPre G a₀ x t)
    {y : V} (hyadj : G.Adj (u.getLastD x) y) (hyprd : y ≠ prd a₀ u t) (hyforb : y = a₀ ∨ y ∈ u) :
    ((rtPre G a₀ x (t + 1)).filter (fun w => u <+: w)).card ≤ d - 1 := by
  have hulen : u.length = t + 1 := (mem_filter.1 hu).2.1
  have hune : u ≠ [] := List.ne_nil_of_length_pos (by omega)
  set N := ((G.neighborFinset (u.getLastD x)).erase (prd a₀ u t)).erase y
  have hN : N.card ≤ d - 1 := by
    have hadj : G.Adj (u.getLastD x) (prd a₀ u t) := by
      rw [← vtx_eq_getLastD G hu]; exact (prd_adj_vtx G hax hu).symm
    have hy_in : y ∈ (G.neighborFinset (u.getLastD x)).erase (prd a₀ u t) :=
      mem_erase.2 ⟨hyprd, (SimpleGraph.mem_neighborFinset G _ _).2 hyadj⟩
    rw [Finset.card_erase_of_mem hy_in,
      Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset G _ _).2 hadj),
      SimpleGraph.card_neighborFinset_eq_degree]
    have := hdeg (u.getLastD x); omega
  refine (Finset.card_le_card_of_injOn (fun w => w.getLastD x) ?_ ?_).trans hN
  · intro w hw
    simp only [Finset.mem_coe, mem_filter, rtPre, Walks.mem_pfrom] at hw
    obtain ⟨⟨⟨-, wnd, wch⟩, wlen, wa⟩, hpre⟩ := hw
    have hwne : w ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hwdl : w.dropLast = u := by
      obtain ⟨r, rfl⟩ := hpre
      have hrlen : r.length = 1 := by simp [hulen] at wlen; omega
      rcases r with _ | ⟨z, _ | ⟨_, _⟩⟩ <;> simp_all
    have hsplit : u ++ [w.getLastD x] = w := by
      rw [← hwdl]; exact split_dropLast_getLastD hwne x
    rw [← hsplit] at wnd wch wa
    have hadj : G.Adj (u.getLastD x) (w.getLastD x) :=
      (List.isChain_append.1 wch).2.2 (u.getLastD x) (getLast?_eq_some_getLastD hune x)
        (w.getLastD x) (by simp)
    have hne_prd : w.getLastD x ≠ prd a₀ u t := by
      by_cases ht0 : t = 0
      · subst ht0; simp only [prd, ↓reduceIte]
        intro h; exact wa (by rw [← h]; simp)
      · rw [prd_eq_dropLast_getLastD G (by omega) hu]
        have hdlne : u.dropLast ≠ [] := List.ne_nil_of_length_pos (by simp [hulen]; omega)
        have hmem_u : u.dropLast.getLastD x ∈ u := by
          have : u.dropLast.getLastD x = u.dropLast.getLast hdlne := by
            rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hdlne]; rfl
          rw [this]; exact List.mem_of_mem_dropLast (List.getLast_mem hdlne)
        exact ((List.nodup_append.1 wnd).2.2 _ hmem_u _ (by simp)).symm
    have hne_y : w.getLastD x ≠ y := by
      intro heq
      rw [heq] at wnd wa
      rcases hyforb with rfl | hyu
      · exact wa (by simp)
      · exact (List.nodup_append.1 wnd).2.2 y hyu y (by simp) rfl
    exact Finset.mem_coe.2 (mem_erase.2 ⟨hne_y, mem_erase.2 ⟨hne_prd,
      (SimpleGraph.mem_neighborFinset G _ _).2 hadj⟩⟩)
  · intro w₁ hw₁ w₂ hw₂ heq
    simp only [Finset.mem_coe, mem_filter, rtPre] at hw₁ hw₂
    have h1ne : w₁ ≠ [] := List.ne_nil_of_length_pos (by omega)
    have h2ne : w₂ ≠ [] := List.ne_nil_of_length_pos (by omega)
    have h1dl : w₁.dropLast = u := by
      obtain ⟨r, rfl⟩ := hw₁.2
      have hr : r.length = 1 := by simp [hulen] at hw₁; omega
      rcases r with _ | ⟨z, _ | ⟨_, _⟩⟩ <;> simp_all
    have h2dl : w₂.dropLast = u := by
      obtain ⟨r, rfl⟩ := hw₂.2
      have hr : r.length = 1 := by simp [hulen] at hw₂; omega
      rcases r with _ | ⟨z, _ | ⟨_, _⟩⟩ <;> simp_all
    dsimp only at heq
    rw [← split_dropLast_getLastD h1ne x, ← split_dropLast_getLastD h2ne x, h1dl, h2dl, heq]

lemma card_rtPre_ext_le {d : ℕ} (hdeg : ∀ v, G.degree v ≤ d + 1) {a₀ x : V}
    (hax : G.Adj a₀ x) {t : ℕ} {u : List V} (hu : u ∈ rtPre G a₀ x t) :
    ∀ m : ℕ, ((rtPre G a₀ x (t + m)).filter (fun w => u <+: w)).card ≤ d ^ m
  | 0 => by
    have hsub : (rtPre G a₀ x (t + 0)).filter (fun w => u <+: w) ⊆ {u} := by
      intro w hw
      simp only [mem_filter, rtPre] at hw
      have hulen : u.length = t + 1 := (mem_filter.1 hu).2.1
      rw [mem_singleton]
      exact (hw.2.eq_of_length (by omega)).symm
    simpa using Finset.card_le_card hsub
  | m + 1 => by
    have ih := card_rtPre_ext_le hdeg hax hu m
    set P := (rtPre G a₀ x (t + m)).filter (fun w => u <+: w)
    set Q := (rtPre G a₀ x (t + (m + 1))).filter (fun w => u <+: w)
    have hfiber : Q.card = ∑ η ∈ P, (Q.filter (fun w => w.take (t + m + 1) = η)).card := by
      have h := Finset.card_eq_sum_card_fiberwise (s := Q) (t := P)
        (f := fun w => w.take (t + m + 1)) ?_
      · exact h
      · intro w hw
        simp only [Finset.mem_coe, Q, P, mem_filter] at hw ⊢
        refine ⟨rtPre_take G (by omega) hw.1, ?_⟩
        have hulen : u.length = t + 1 := (mem_filter.1 hu).2.1
        obtain ⟨r, rfl⟩ := hw.2
        have : (u ++ r).take (t + m + 1) = u ++ r.take m := by
          rw [List.take_append, hulen, show t + m + 1 - (t + 1) = m by omega,
            List.take_of_length_le (by omega)]
        rw [this]; exact List.prefix_append _ _
    rw [hfiber]
    calc ∑ η ∈ P, (Q.filter (fun w => w.take (t + m + 1) = η)).card
        ≤ ∑ η ∈ P, d := by
          refine Finset.sum_le_sum fun η hη => ?_
          have hsub : Q.filter (fun w => w.take (t + m + 1) = η) ⊆
              (rtPre G a₀ x (t + m + 1)).filter (fun w => η <+: w) := by
            intro w hw
            simp only [Q, mem_filter] at hw ⊢
            refine ⟨by simpa [Nat.add_assoc] using hw.1.1, ?_⟩
            rw [← hw.2]; exact List.take_prefix _ _
          exact (Finset.card_le_card hsub).trans
            (rtPre_ext_one_card_le G hdeg hax (mem_filter.1 hη).1)
      _ = P.card * d := by simp
      _ ≤ d ^ m * d := Nat.mul_le_mul_right d ih
      _ = d ^ (m + 1) := by rw [pow_succ]

lemma card_rtPre_le {d : ℕ} (hdeg : ∀ v, G.degree v ≤ d + 1) {a₀ x : V}
    (hax : G.Adj a₀ x) (m : ℕ) : (rtPre G a₀ x m).card ≤ d ^ m := by
  have hx : [x] ∈ rtPre G a₀ x 0 := by rw [rtPre_zero G hax]; simp
  have heq : (rtPre G a₀ x (0 + m)).filter (fun w => [x] <+: w) = rtPre G a₀ x m := by
    ext w
    simp only [Nat.zero_add, mem_filter, rtPre, Walks.mem_pfrom]
    constructor
    · exact fun h => h.1
    · intro h
      refine ⟨h, ?_⟩
      rcases w with _ | ⟨y, t⟩
      · simp at h
      · simp only [List.head?_cons, Option.some.injEq] at h
        rw [h.1.1]; exact ⟨t, rfl⟩
  rw [← heq]
  exact card_rtPre_ext_le G hdeg hax hx m

lemma bPlus_nonneg {d : ℕ} (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1)
    (O : Finset V) {a z : V} (haz : G.Adj a z) (J : ℕ) :
    0 ≤ SCCutsPre.bPlus G d O a z J := by
  rw [bPlus_eq_card]
  have hsub : survFull G O a z J ⊆ rtPre G a z J := by
    intro l hl; simp only [survFull, rtPre, mem_filter] at hl ⊢
    exact ⟨hl.1, hl.2.1, hl.2.2.1⟩
  have hc : ((survFull G O a z J).card : ℝ) ≤ (d : ℝ) ^ J := by
    exact_mod_cast (Finset.card_le_card hsub).trans (card_rtPre_le G hdeg haz J)
  have hd0 : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hmul : ((survFull G O a z J).card : ℝ) * ((d : ℝ)⁻¹) ^ J ≤ 1 := by
    calc ((survFull G O a z J).card : ℝ) * ((d : ℝ)⁻¹) ^ J
        ≤ (d : ℝ) ^ J * ((d : ℝ)⁻¹) ^ J := mul_le_mul_of_nonneg_right hc (by positivity)
      _ = ((d : ℝ) * (d : ℝ)⁻¹) ^ J := (mul_pow _ _ _).symm
      _ = 1 := by rw [mul_inv_cancel₀ hd0.ne', one_pow]
  linarith

lemma bDart_nonneg {d : ℕ} (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1)
    (O : Finset V) {a z : V} (haz : G.Adj a z) (J : ℕ) :
    0 ≤ SCCutsPre.bDart G d O a z J := by
  unfold SCCutsPre.bDart
  split_ifs
  · norm_num
  · exact bPlus_nonneg G hd hdeg O haz J

/-- A single forbidden forward edge along an extension `η` of `u` costs at least `1` in
`d^M` extensions (`batches.md:36`). -/
lemma card_rtPre_ext_le_pred_of_forb {d : ℕ} (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1)
    {a₀ x : V} (hax : G.Adj a₀ x) {t j M : ℕ} (hjM : j < M) {u η : List V}
    (hu : u ∈ rtPre G a₀ x t) (hη : η ∈ rtPre G a₀ x (t + j)) (huη : u <+: η)
    {y : V} (hyadj : G.Adj (η.getLastD x) y) (hyprd : y ≠ prd a₀ η (t + j))
    (hyforb : y = a₀ ∨ y ∈ η) :
    ((rtPre G a₀ x (t + M)).filter (fun w => u <+: w)).card ≤ d ^ M - 1 := by
  set P := (rtPre G a₀ x (t + j)).filter (fun w => u <+: w)
  set Q := (rtPre G a₀ x (t + M)).filter (fun w => u <+: w)
  have hηP : η ∈ P := mem_filter.2 ⟨hη, huη⟩
  have hulen : u.length = t + 1 := (mem_filter.1 hu).2.1
  have hfiber : Q.card = ∑ ξ ∈ P, (Q.filter (fun w => w.take (t + j + 1) = ξ)).card := by
    refine Finset.card_eq_sum_card_fiberwise fun w hw => ?_
    simp only [Finset.mem_coe, Q, P, mem_filter] at hw ⊢
    refine ⟨rtPre_take G (by omega) hw.1, ?_⟩
    obtain ⟨r, rfl⟩ := hw.2
    have : (u ++ r).take (t + j + 1) = u ++ r.take j := by
      rw [List.take_append, hulen, show t + j + 1 - (t + 1) = j by omega,
        List.take_of_length_le (by omega)]
    rw [this]; exact List.prefix_append _ _
  have hother : ∀ ξ ∈ P, (Q.filter (fun w => w.take (t + j + 1) = ξ)).card ≤ d ^ (M - j) := by
    intro ξ hξ
    have hsub : Q.filter (fun w => w.take (t + j + 1) = ξ) ⊆
        (rtPre G a₀ x ((t + j) + (M - j))).filter (fun w => ξ <+: w) := by
      intro w hw
      simp only [Q, mem_filter] at hw ⊢
      refine ⟨show w ∈ rtPre G a₀ x (t + j + (M - j)) by
          rw [show t + j + (M - j) = t + M by omega]; exact hw.1.1, ?_⟩
      rw [← hw.2]; exact List.take_prefix _ _
    exact (Finset.card_le_card hsub).trans
      (card_rtPre_ext_le G hdeg hax (mem_filter.1 hξ).1 (M - j))
  have hbad : (Q.filter (fun w => w.take (t + j + 1) = η)).card ≤ (d - 1) * d ^ (M - j - 1) := by
    set Qη := Q.filter (fun w => w.take (t + j + 1) = η)
    set E1 := (rtPre G a₀ x (t + j + 1)).filter (fun w => η <+: w)
    have hηlen : η.length = t + j + 1 := (mem_filter.1 hη).2.1
    have hfib2 : Qη.card = ∑ ζ ∈ E1, (Qη.filter (fun w => w.take (t + j + 2) = ζ)).card := by
      refine Finset.card_eq_sum_card_fiberwise fun w hw => ?_
      simp only [Finset.mem_coe, Qη, Q, E1, mem_filter] at hw ⊢
      refine ⟨rtPre_take G (by omega) hw.1.1, ?_⟩
      have hpre : η <+: w := by rw [← hw.2]; exact List.take_prefix _ _
      obtain ⟨r, rfl⟩ := hpre
      have : (η ++ r).take (t + j + 2) = η ++ r.take 1 := by
        rw [List.take_append, hηlen, show t + j + 2 - (t + j + 1) = 1 by omega,
          List.take_of_length_le (by omega)]
      rw [this]; exact List.prefix_append _ _
    rw [hfib2]
    calc ∑ ζ ∈ E1, (Qη.filter (fun w => w.take (t + j + 2) = ζ)).card
        ≤ ∑ ζ ∈ E1, d ^ (M - j - 1) := by
          refine Finset.sum_le_sum fun ζ hζ => ?_
          have hsub : Qη.filter (fun w => w.take (t + j + 2) = ζ) ⊆
              (rtPre G a₀ x ((t + j + 1) + (M - j - 1))).filter (fun w => ζ <+: w) := by
            intro w hw
            simp only [Qη, Q, mem_filter] at hw ⊢
            refine ⟨show w ∈ rtPre G a₀ x (t + j + 1 + (M - j - 1)) by
                rw [show t + j + 1 + (M - j - 1) = t + M by omega]; exact hw.1.1.1, ?_⟩
            rw [← hw.2]; exact List.take_prefix _ _
          exact (Finset.card_le_card hsub).trans
            (card_rtPre_ext_le G hdeg hax (mem_filter.1 hζ).1 (M - j - 1))
      _ = E1.card * d ^ (M - j - 1) := by simp
      _ ≤ (d - 1) * d ^ (M - j - 1) :=
          Nat.mul_le_mul_right _ (rtPre_ext_one_card_le_pred G hdeg hax hη hyadj hyprd hyforb)
  have hPcard : P.card ≤ d ^ j := card_rtPre_ext_le G hdeg hax hu j
  have hPpos : 1 ≤ P.card := Finset.one_le_card.2 ⟨η, hηP⟩
  rw [hfiber, ← Finset.add_sum_erase _ _ hηP]
  have hrest : ∑ ξ ∈ P.erase η, (Q.filter (fun w => w.take (t + j + 1) = ξ)).card ≤
      (d ^ j - 1) * d ^ (M - j) := by
    calc ∑ ξ ∈ P.erase η, (Q.filter (fun w => w.take (t + j + 1) = ξ)).card
        ≤ ∑ _ξ ∈ P.erase η, d ^ (M - j) :=
          Finset.sum_le_sum fun ξ hξ => hother ξ (mem_of_mem_erase hξ)
      _ = (P.card - 1) * d ^ (M - j) := by rw [Finset.sum_const, Finset.card_erase_of_mem hηP]; simp
      _ ≤ (d ^ j - 1) * d ^ (M - j) := Nat.mul_le_mul_right _ (Nat.sub_le_sub_right hPcard 1)
  have h1pow : 1 ≤ d ^ (M - j - 1) := Nat.one_le_pow _ _ (by omega)
  have hd_split : d ^ (M - j) = d * d ^ (M - j - 1) := by
    rw [← pow_succ', show M - j - 1 + 1 = M - j by omega]
  have hdj_pos : 1 ≤ d ^ j := Nat.one_le_pow _ _ (by omega)
  have htot : (d - 1) * d ^ (M - j - 1) + (d ^ j - 1) * d ^ (M - j) + d ^ (M - j - 1) = d ^ M := by
    have hmul : d ^ j * d ^ (M - j) = d ^ M := by rw [← pow_add, show j + (M - j) = M by omega]
    have h1 : (d - 1) * d ^ (M - j - 1) + d ^ (M - j - 1) = d * d ^ (M - j - 1) := by
      calc (d - 1) * d ^ (M - j - 1) + d ^ (M - j - 1)
          = ((d - 1) + 1) * d ^ (M - j - 1) := by ring
        _ = d * d ^ (M - j - 1) := by rw [Nat.sub_add_cancel (by omega)]
    have h2 : d ^ (M - j) + (d ^ j - 1) * d ^ (M - j) = d ^ j * d ^ (M - j) := by
      calc d ^ (M - j) + (d ^ j - 1) * d ^ (M - j)
          = (1 + (d ^ j - 1)) * d ^ (M - j) := by ring
        _ = d ^ j * d ^ (M - j) := by rw [Nat.add_sub_of_le hdj_pos]
    linarith
  omega

/-- A prefix hitting `O` at step `1 ≤ j ≤ M` forces `bPlus ≥ d^{-j}` (`batches.md:33`). -/
lemma pow_inv_le_bPlus_of_hit_O {d : ℕ} (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1)
    (O : Finset V) {p v : V} (hpv : G.Adj p v) {j M : ℕ} (hj1 : 1 ≤ j) (hjM : j ≤ M)
    {γ : List V} (hγ : γ ∈ rtPre G p v j) (hO : γ.getLastD v ∈ O) :
    ((d : ℝ)⁻¹) ^ j ≤ SCCutsPre.bPlus G d O p v M := by
  rw [bPlus_eq_card]
  set P := (rtPre G p v j).erase γ
  set S := survFull G O p v M
  have hcardS : S.card ≤ P.card * d ^ (M - j) := by
    have hfib : S.card = ∑ ξ ∈ P, (S.filter (fun w => w.take (j + 1) = ξ)).card := by
      refine Finset.card_eq_sum_card_fiberwise fun w hw => ?_
      simp only [Finset.mem_coe, S, P, survFull, mem_filter, mem_erase] at hw ⊢
      have hrt : w ∈ rtPre G p v M := mem_filter.2 ⟨hw.1, hw.2.1, hw.2.2.1⟩
      refine ⟨?_, rtPre_take G hjM hrt⟩
      intro heq
      have hγlen : γ.length = j + 1 := (mem_filter.1 hγ).2.1
      have hγne : γ ≠ [] := List.ne_nil_of_length_pos (by omega)
      have hmem_tail : γ.getLastD v ∈ γ.tail := by
        rcases γ with _ | ⟨a, _ | ⟨b, t⟩⟩
        · simp at hγlen
        · simp at hγlen; omega
        · simp only [List.tail_cons, getLastD_cons_cons]
          exact List.mem_of_getLast? (getLast?_eq_some_getLastD (by simp) v)
      have hmem_wtail : γ.getLastD v ∈ w.tail := by
        have hmem_take : γ.getLastD v ∈ (w.take (j + 1)).tail := heq.symm ▸ hmem_tail
        have h1 : (w.take (j + 1)).tail = w.tail.take j := by
          rcases w with _ | ⟨a, t⟩
          · simp at hw
          · simp
        rw [h1] at hmem_take
        exact List.mem_of_mem_take hmem_take
      exact hw.2.2.2 (γ.getLastD v) hmem_wtail hO
    rw [hfib]
    calc ∑ ξ ∈ P, (S.filter (fun w => w.take (j + 1) = ξ)).card
        ≤ ∑ _ξ ∈ P, d ^ (M - j) := by
          refine Finset.sum_le_sum fun ξ hξ => ?_
          have hsub : S.filter (fun w => w.take (j + 1) = ξ) ⊆
              (rtPre G p v (j + (M - j))).filter (fun w => ξ <+: w) := by
            intro w hw
            simp only [S, survFull, rtPre, mem_filter] at hw ⊢
            refine ⟨⟨hw.1.1, by omega, hw.1.2.2.1⟩, ?_⟩
            rw [← hw.2]; exact List.take_prefix _ _
          exact (Finset.card_le_card hsub).trans
            (card_rtPre_ext_le G hdeg hpv (mem_of_mem_erase hξ) (M - j))
      _ = P.card * d ^ (M - j) := by simp
  have hPcard : P.card ≤ d ^ j - 1 := by
    rw [Finset.card_erase_of_mem hγ]
    exact Nat.sub_le_sub_right (card_rtPre_le G hdeg hpv j) 1
  have h1 : S.card + d ^ (M - j) ≤ d ^ M := by
    have hdj : 1 ≤ d ^ j := Nat.one_le_pow _ _ (by omega)
    have hmul : (d ^ j - 1) * d ^ (M - j) + d ^ (M - j) = d ^ M := by
      have : d ^ j = (d ^ j - 1) + 1 := by omega
      calc (d ^ j - 1) * d ^ (M - j) + d ^ (M - j)
          = ((d ^ j - 1) + 1) * d ^ (M - j) := by ring
        _ = d ^ j * d ^ (M - j) := by rw [← this]
        _ = d ^ M := by rw [← pow_add, show j + (M - j) = M by omega]
    have h2 : S.card ≤ (d ^ j - 1) * d ^ (M - j) := hcardS.trans (Nat.mul_le_mul_right _ hPcard)
    omega
  have hd0 : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have h1r : (S.card : ℝ) + (d : ℝ) ^ (M - j) ≤ (d : ℝ) ^ M := by exact_mod_cast h1
  have hmul := mul_le_mul_of_nonneg_right h1r (pow_nonneg (inv_nonneg.2 hd0.le) M)
  rw [add_mul] at hmul
  have hinvM : (d : ℝ) ^ M * ((d : ℝ)⁻¹) ^ M = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ hd0.ne', one_pow]
  have hinvMj : (d : ℝ) ^ (M - j) * ((d : ℝ)⁻¹) ^ M = ((d : ℝ)⁻¹) ^ j := by
    calc (d : ℝ) ^ (M - j) * ((d : ℝ)⁻¹) ^ M
        = (d : ℝ) ^ (M - j) * (((d : ℝ)⁻¹) ^ (M - j) * ((d : ℝ)⁻¹) ^ j) := by
          rw [← pow_add, Nat.sub_add_cancel hjM]
      _ = ((d : ℝ) * (d : ℝ)⁻¹) ^ (M - j) * ((d : ℝ)⁻¹) ^ j := by rw [← mul_assoc, ← mul_pow]
      _ = ((d : ℝ)⁻¹) ^ j := by rw [mul_inv_cancel₀ hd0.ne', one_pow, one_mul]
  rw [hinvM, hinvMj] at hmul
  linarith

/-- If every `u ∈ S ⊆ rtPre G a₀ x t` has at most `d^M - 1` surviving extensions of length `t + M`,
then `|S| d^{-t} ≤ d^M bPlus G d O a₀ x (t + M)` (`batches.md:36`). -/
lemma bad_rtPre_mass_le_bPlus {d : ℕ} (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1)
    (O : Finset V) {a₀ x : V} (hax : G.Adj a₀ x) (t M : ℕ) (S : Finset (List V))
    (hS : S ⊆ rtPre G a₀ x t)
    (hbad : ∀ u ∈ S, ((rtPre G a₀ x (t + M)).filter (fun w => u <+: w)).card ≤ d ^ M - 1) :
    (S.card : ℝ) * ((d : ℝ)⁻¹) ^ t ≤ (d : ℝ) ^ M * SCCutsPre.bPlus G d O a₀ x (t + M) := by
  set F := survFull G O a₀ x (t + M)
  set P := rtPre G a₀ x t
  have hfib : F.card = ∑ u ∈ P, (F.filter (fun w => w.take (t + 1) = u)).card := by
    refine Finset.card_eq_sum_card_fiberwise fun w hw => ?_
    simp only [Finset.mem_coe, F, survFull, mem_filter] at hw ⊢
    exact rtPre_take G (by omega) (mem_filter.2 ⟨hw.1, hw.2.1, hw.2.2.1⟩)
  have hle_ext : ∀ u ∈ P, (F.filter (fun w => w.take (t + 1) = u)).card ≤
      ((rtPre G a₀ x (t + M)).filter (fun w => u <+: w)).card := by
    intro u hu
    refine Finset.card_le_card fun w hw => ?_
    simp only [F, survFull, rtPre, mem_filter] at hw ⊢
    exact ⟨⟨hw.1.1, hw.1.2.1, hw.1.2.2.1⟩, by rw [← hw.2]; exact List.take_prefix _ _⟩
  have hsplit : F.card =
      ∑ u ∈ S, (F.filter (fun w => w.take (t + 1) = u)).card +
      ∑ u ∈ P \ S, (F.filter (fun w => w.take (t + 1) = u)).card := by
    rw [hfib, ← Finset.sum_sdiff hS, add_comm]
  have hSsum : ∑ u ∈ S, (F.filter (fun w => w.take (t + 1) = u)).card ≤ S.card * (d ^ M - 1) := by
    calc ∑ u ∈ S, (F.filter (fun w => w.take (t + 1) = u)).card
        ≤ ∑ _u ∈ S, (d ^ M - 1) := Finset.sum_le_sum fun u hu =>
          (hle_ext u (hS hu)).trans (hbad u hu)
      _ = S.card * (d ^ M - 1) := by simp
  have hRsum : ∑ u ∈ P \ S, (F.filter (fun w => w.take (t + 1) = u)).card ≤
      (P.card - S.card) * d ^ M := by
    calc ∑ u ∈ P \ S, (F.filter (fun w => w.take (t + 1) = u)).card
        ≤ ∑ _u ∈ P \ S, d ^ M := Finset.sum_le_sum fun u hu =>
          (hle_ext u (mem_sdiff.1 hu).1).trans (card_rtPre_ext_le G hdeg hax (mem_sdiff.1 hu).1 M)
      _ = (P \ S).card * d ^ M := by simp
      _ = (P.card - S.card) * d ^ M := by rw [Finset.card_sdiff_of_subset hS]
  have hS_le_P : S.card ≤ P.card := Finset.card_le_card hS
  have hP_le : P.card ≤ d ^ t := card_rtPre_le G hdeg hax t
  have hdM1 : 1 ≤ d ^ M := Nat.one_le_pow _ _ (by omega)
  have hF_bound : F.card + S.card ≤ d ^ (t + M) := by
    have h1 : S.card * (d ^ M - 1) + S.card = S.card * d ^ M := by
      have : d ^ M = (d ^ M - 1) + 1 := by omega
      conv_rhs => rw [this, mul_add, mul_one]
    have h2 : S.card * d ^ M + (P.card - S.card) * d ^ M = P.card * d ^ M := by
      rw [← add_mul, Nat.add_sub_of_le hS_le_P]
    have h3 : P.card * d ^ M ≤ d ^ (t + M) := by
      rw [pow_add]; exact Nat.mul_le_mul_right _ hP_le
    omega
  have hd0 : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hFr : (F.card : ℝ) + (S.card : ℝ) ≤ (d : ℝ) ^ (t + M) := by exact_mod_cast hF_bound
  have hmul := mul_le_mul_of_nonneg_right hFr (pow_nonneg (inv_nonneg.2 hd0.le) (t + M))
  rw [add_mul] at hmul
  have hinv1 : (d : ℝ) ^ (t + M) * ((d : ℝ)⁻¹) ^ (t + M) = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ hd0.ne', one_pow]
  rw [hinv1] at hmul
  rw [bPlus_eq_card]
  have h2 : (S.card : ℝ) * ((d : ℝ)⁻¹) ^ (t + M) ≤ 1 - (F.card : ℝ) * ((d : ℝ)⁻¹) ^ (t + M) := by
    linarith
  have h3 := mul_le_mul_of_nonneg_left h2 (pow_nonneg hd0.le M)
  have hlhs : (d : ℝ) ^ M * ((S.card : ℝ) * ((d : ℝ)⁻¹) ^ (t + M)) =
      (S.card : ℝ) * ((d : ℝ)⁻¹) ^ t := by
    rw [pow_add]
    have hinvM : (d : ℝ) ^ M * ((d : ℝ)⁻¹) ^ M = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ hd0.ne', one_pow]
    calc (d : ℝ) ^ M * ((S.card : ℝ) * (((d : ℝ)⁻¹) ^ t * ((d : ℝ)⁻¹) ^ M))
        = (S.card : ℝ) * ((d : ℝ)⁻¹) ^ t * ((d : ℝ) ^ M * ((d : ℝ)⁻¹) ^ M) := by ring
      _ = (S.card : ℝ) * ((d : ℝ)⁻¹) ^ t := by rw [hinvM, mul_one]
  rwa [hlhs] at h3

end paths

/-! ## Section 4: Geometry of `okBef`, `retInt`, `fwdPaths`, and `chkFwd` -/

section geom

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

lemma fwdPaths_tail_mem_pfrom {p v : V} {j : ℕ} {q : List V}
    (hq : q ∈ SCLarge.fwdPaths G p v j) :
    q.tail ∈ Walks.pfrom G v ∧ q.tail.length = j + 1 ∧ p ∉ q.tail ∧
    q = p :: q.tail ∧ q.tail.getLastD v = q.getLastD p := by
  simp only [SCLarge.fwdPaths, mem_filter, Walks.mem_pfrom] at hq
  obtain ⟨⟨hhead, hnd, hch⟩, hlen, h1⟩ := hq
  rcases q with _ | ⟨a, _ | ⟨b, r⟩⟩
  · simp at hlen
  · simp at hlen
  · simp only [List.head?_cons, Option.some.injEq] at hhead
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at h1
    subst hhead; subst h1
    simp only [List.tail_cons, List.length_cons] at hlen ⊢
    have hnd' := List.nodup_cons.1 hnd
    have hch' := List.isChain_cons_cons.1 hch
    refine ⟨Walks.mem_pfrom.2 ⟨rfl, hnd'.2, hch'.2⟩, by omega, hnd'.1, trivial, ?_⟩
    rw [getLastD_cons_cons]
    rw [List.getLastD_eq_getLast?, List.getLastD_eq_getLast?,
      List.getLast?_eq_some_getLast (by simp : b :: r ≠ [])]; rfl

lemma fwdPaths_tail_mem_rtPre {p v : V} {j : ℕ} {q : List V}
    (hq : q ∈ SCLarge.fwdPaths G p v j) : q.tail ∈ rtPre G p v j := by
  obtain ⟨hpf, hlen, hp, -, -⟩ := fwdPaths_tail_mem_pfrom G hq
  exact mem_filter.2 ⟨hpf, hlen, hp⟩

lemma spine_mem_fwdPaths {a₀ x : V} (hax : G.Adj a₀ x) {t s j : ℕ} (hsj : s + j ≤ t)
    {u : List V} (hu : u ∈ rtPre G a₀ x t) :
    prd a₀ u s :: (u.drop s).take (j + 1) ∈ SCLarge.fwdPaths G (prd a₀ u s) (vtx x u s) j ∧
    (prd a₀ u s :: (u.drop s).take (j + 1)).getLastD (prd a₀ u s) = vtx x u (s + j) := by
  simp only [rtPre, mem_filter, Walks.mem_pfrom] at hu
  obtain ⟨⟨hhead, hnd, hch⟩, hlen, ha⟩ := hu
  set seg := (u.drop s).take (j + 1) with hseg_def
  have hseglen : seg.length = j + 1 := by
    rw [hseg_def, List.length_take_of_le]; simp [hlen]; omega
  have hseg_eq : ∀ i (hi : i < j + 1), seg[i]'(by omega) = u[s + i]'(by omega) := by
    intro i hi
    simp [seg]
  have hseg0 : seg.head? = some (vtx x u s) := by
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega), hseg_eq 0 (by omega),
      vtx, List.getD_eq_getElem u x (by omega)]
    congr 1
  have hseglast : seg.getLastD (prd a₀ u s) = vtx x u (s + j) := by
    rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, hseglen,
      show j + 1 - 1 = j by omega, List.getElem?_eq_getElem (by omega), hseg_eq j (by omega),
      Option.getD_some, vtx, List.getD_eq_getElem u x (by omega)]
  have hseg_sub_nd : seg.Nodup := by
    have h1 : (u.drop s).Nodup := (List.nodup_append.1 (by rwa [List.take_append_drop])).2.1
    exact (List.nodup_append.1 (by rwa [List.take_append_drop])).1
  have hseg_sub_ch : seg.IsChain G.Adj := by
    have h1 : (u.drop s).IsChain G.Adj := (List.isChain_append.1 (by rwa [List.take_append_drop])).2.1
    exact (List.isChain_append.1 (by rwa [List.take_append_drop])).1
  have hprd_not_mem : prd a₀ u s ∉ seg := by
    by_cases hs0 : s = 0
    · subst hs0; simp only [prd, ↓reduceIte]
      intro hmem
      exact ha (List.mem_of_mem_drop (List.mem_of_mem_take hmem))
    · simp only [prd, hs0, ↓reduceIte]
      rw [List.getD_eq_getElem _ _ (by omega)]
      intro hmem
      obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.1 hmem
      rw [hseg_eq i (by omega)] at hget
      have hfin : (⟨s + i, by omega⟩ : Fin u.length) = ⟨s - 1, by omega⟩ :=
        (List.nodup_iff_injective_getElem.1 hnd) hget
      simp only [Fin.mk.injEq] at hfin
      omega
  have hadj : G.Adj (prd a₀ u s) (vtx x u s) :=
    prd_adj_vtx_at G hax (by omega) (mem_filter.2 ⟨Walks.mem_pfrom.2 ⟨hhead, hnd, hch⟩, hlen, ha⟩)
  have hcons_ch : (prd a₀ u s :: seg).IsChain G.Adj := by
    rcases hseg : seg with _ | ⟨v0, r⟩
    · simp [hseg] at hseglen
    · rw [hseg, List.head?_cons, Option.some.injEq] at hseg0
      subst hseg0
      exact List.isChain_cons_cons.2 ⟨hadj, hseg ▸ hseg_sub_ch⟩
  have hcons_last : (prd a₀ u s :: seg).getLastD (prd a₀ u s) = vtx x u (s + j) := by
    rcases hseg : seg with _ | ⟨v0, r⟩
    · simp [hseg] at hseglen
    · rw [getLastD_cons_cons, ← hseg]; exact hseglast
  refine ⟨?_, hcons_last⟩
  simp only [SCLarge.fwdPaths, mem_filter, Walks.mem_pfrom]
  refine ⟨⟨rfl, List.nodup_cons.2 ⟨hprd_not_mem, hseg_sub_nd⟩, hcons_ch⟩,
    by simp [hseglen], ?_⟩
  rcases hseg : seg with _ | ⟨v0, r⟩
  · simp [hseg] at hseglen
  · rw [hseg, List.head?_cons, Option.some.injEq] at hseg0
    simp [hseg0]

/-- `okBef ... u k` implies `chkPre O u t` and `u ∈ survivors G O a₀ x t` (in fact `∀ y ∈ u.tail, y ∉ O`). -/
lemma okBef_tail_not_mem_O {d : ℕ} {c0 : ℝ} (hc0 : 0 < c0) {K R : ℕ} (hR : 1 ≤ R)
    {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R) {W : V → ℝ} {O : Finset V}
    {a₀ x : V} (hax : G.Adj a₀ x) {k : ℕ} (hkn : k ≤ nBat R θ) {u : List V}
    (hu : u ∈ rtPre G a₀ x (batAt R θ k).start)
    (hok : okBef G d c0 W O R θ a₀ x u k) :
    ∀ y ∈ u.tail, y ∉ O := by
  have hulen : u.length = (batAt R θ k).start + 1 := (mem_filter.1 hu).2.1
  by_cases hk0 : k = 0
  · subst hk0
    have hs0 := batAt_start_zero hc0 hR hθ
    rcases u with _ | ⟨a, _ | ⟨b, r⟩⟩
    · simp at hulen
    · simp
    · simp [hs0] at hulen
  · have hkm : k - 1 < k := by omega
    have hchk := hok (k - 1) hkm
    have hpre := hchk.1
    have hfwd := hchk.2.2
    have hsucc : (batAt R θ (k - 1)).start + (batAt R θ (k - 1)).len = (batAt R θ k).start := by
      have := batAt_start_succ hc0 hR hθ (by omega : k - 1 < nBat R θ)
      rwa [Nat.sub_add_cancel (by omega : 1 ≤ k)] at this
    have hlenb := (batAt_bounds hc0 hR hθ (by omega : k - 1 < nBat R θ)).2.1
    intro y hy
    rcases u with _ | ⟨a, r⟩
    · simp at hulen
    · simp only [List.tail_cons] at hy
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hy
      have hi' : i + 1 ≤ (batAt R θ k).start := by simp at hulen; omega
      by_cases hle : i + 1 ≤ (batAt R θ (k - 1)).start
      · apply hpre
        have hmem_take : r[i] ∈ ((a :: r).take ((batAt R θ (k - 1)).start + 1)).tail := by
          simp only [List.take_succ_cons, List.tail_cons]
          exact List.mem_iff_getElem.2 ⟨i, by simp; omega, by simp⟩
        exact hmem_take
      · set s' := (batAt R θ (k - 1)).start
        set j := (i + 1) - s'
        have hj1 : 1 ≤ j := by omega
        have hjlen : j ≤ (batAt R θ (k - 1)).len := by omega
        have hj3R : j ≤ 3 * R := by omega
        have hsp := spine_mem_fwdPaths G hax (t := (batAt R θ k).start) (s := s') (j := j)
          (by omega) hu
        have hnotO := (hfwd.2.2 j hj1 hj3R _ hsp.1).1
        rw [hsp.2] at hnotO
        have hveq : vtx x (a :: r) (s' + j) = r[i] := by
          unfold vtx
          rw [List.getD_eq_getElem _ _ (by simp at hulen ⊢; omega)]
          have : s' + j = i + 1 := by omega
          simp [this]
        rwa [hveq] at hnotO

lemma okBef_chkPre_and_survivor {d : ℕ} {c0 : ℝ} (hc0 : 0 < c0) {K R : ℕ} (hR : 1 ≤ R)
    {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R) {W : V → ℝ} {O : Finset V}
    {a₀ x : V} (hax : G.Adj a₀ x) {k : ℕ} (hkn : k ≤ nBat R θ) {u : List V}
    (hu : u ∈ rtPre G a₀ x (batAt R θ k).start)
    (hok : okBef G d c0 W O R θ a₀ x u k) :
    chkPre O u (batAt R θ k).start ∧ u ∈ SCCutsPre.survivors G O a₀ x (batAt R θ k).start := by
  have htail := okBef_tail_not_mem_O G hc0 hR hθ hax hkn hu hok
  have hulen : u.length = (batAt R θ k).start + 1 := (mem_filter.1 hu).2.1
  refine ⟨?_, ?_⟩
  · unfold chkPre
    rw [List.take_of_length_le (by omega)]
    exact htail
  · simp only [SCCutsPre.survivors, rtPre, mem_filter] at hu ⊢
    exact ⟨hu.1, hu.2.1, hu.2.2, fun v hv => htail v (List.mem_of_mem_dropLast hv)⟩

/-- `chkJ1` implies `FullBall G d v (3 * R + 1)` when `c0 ≤ 1 / 6000` and `R ≥ max 2 h0_P4` (`batches.md:33`). -/
lemma chkJ1_implies_fullBall {d : ℕ} (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1)
    {h0_P4 : ℕ}
    (hP4c : ∀ (v : V) (h : ℕ), h0_P4 ≤ h → SCCutsPre.V0c G d v ≤ ((d : ℝ)⁻¹) ^ h →
      SCCutsPre.FullBall G d v (h / 5))
    {c0 : ℝ} (hc0 : 0 < c0) (hc0s : c0 ≤ 1 / 6000) {W : V → ℝ} (hW : ∀ z, 0 ≤ W z)
    {O : Finset V} {R : ℕ} (hR2 : 2 ≤ R) (hRh0 : h0_P4 ≤ R) {init : Bool} {p v : V}
    (hj1 : chkJ1 G d c0 W O R init p v) :
    SCCutsPre.FullBall G d v (3 * R + 1) := by
  have hVc : SCCutsPre.Vc G d W v ≤ (d : ℝ) ^ (-(3 * Hc c0 * (R : ℝ) / 2)) := hj1.1
  set E : ℝ := 3 * Hc c0 * (R : ℝ) / 2 with hE_def
  set h : ℕ := ⌊E⌋₊ with hh_def
  have hE900 : (900 * R : ℝ) ≤ E := by
    rw [hE_def, Hc]
    have h1 : (6000 : ℝ) ≤ c0⁻¹ := (le_inv_comm₀ (by norm_num) hc0).2 (by linarith)
    have h2 : (900 : ℝ) ≤ 3 / (20 * c0) := by
      have : 3 / (20 * c0) = (3 / 20) * c0⁻¹ := by ring
      rw [this]; linarith
    have h3 : 3 * (1 / (10 * c0)) * (R : ℝ) / 2 = (3 / (20 * c0)) * (R : ℝ) := by ring
    rw [h3]
    exact mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg R)
  have hh_ge : 900 * R - 1 ≤ h := by
    have h1 : (900 * R : ℕ) ≤ h := Nat.le_floor (by exact_mod_cast hE900)
    omega
  have hh0 : h0_P4 ≤ h := by omega
  have hdiv : 3 * R + 1 ≤ h / 5 := by omega
  have hV0_le : SCCutsPre.V0c G d v ≤ ((d : ℝ)⁻¹) ^ h := by
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 1 ≤ d)
    have hd0 : (0 : ℝ) < (d : ℝ) := by positivity
    have hE0 : 0 ≤ E := by rw [hE_def, Hc]; positivity
    have hfloor : (h : ℝ) ≤ E := Nat.floor_le hE0
    have hpow : (d : ℝ) ^ (-E) ≤ (d : ℝ) ^ (-(h : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hd1 (by linarith)
    have heq : (d : ℝ) ^ (-(h : ℝ)) = ((d : ℝ)⁻¹) ^ h := by
      rw [Real.rpow_neg hd0.le, Real.rpow_natCast, inv_pow]
    exact (V0c_le_Vc G d hW v).trans (hVc.trans (hpow.trans (le_of_eq heq)))
  have hfb := hP4c v h hh0 hV0_le
  exact ⟨fun γ hγ hlen => hfb.1 γ hγ (hlen.trans hdiv),
    fun γ hγ γ' hγ' hlen hlen' hlast => hfb.2 γ hγ γ' hγ' (by omega) (by omega) hlast⟩

/-- `chkJ1` implies the first three clauses of `chkFwd` (fullness, injectivity, avoiding `O`). -/
lemma chkJ1_implies_chkFwd_123 {d : ℕ} (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1)
    {h0_P4 : ℕ}
    (hP4c : ∀ (v : V) (h : ℕ), h0_P4 ≤ h → SCCutsPre.V0c G d v ≤ ((d : ℝ)⁻¹) ^ h →
      SCCutsPre.FullBall G d v (h / 5))
    {c0 : ℝ} (hc0 : 0 < c0) (hc0s : c0 ≤ 1 / 6000) {W : V → ℝ} (hW : ∀ z, 0 ≤ W z)
    {O : Finset V} {R : ℕ} (hR2 : 2 ≤ R) (hRh0 : h0_P4 ≤ R) {init : Bool} {p v : V}
    (hpv : G.Adj p v) (hj1 : chkJ1 G d c0 W O R init p v) :
    (∀ j < 3 * R, ∀ q ∈ SCLarge.fwdPaths G p v j, G.degree (q.getLastD p) = d + 1) ∧
    (∀ j ≤ 3 * R, ∀ j' ≤ 3 * R, ∀ q ∈ SCLarge.fwdPaths G p v j, ∀ q' ∈ SCLarge.fwdPaths G p v j',
      q.getLastD p = q'.getLastD p → q = q') ∧
    (∀ j, 1 ≤ j → j ≤ 3 * R → ∀ q ∈ SCLarge.fwdPaths G p v j, q.getLastD p ∉ O) := by
  have hfb := chkJ1_implies_fullBall G hd hdeg hP4c hc0 hc0s hW hR2 hRh0 hj1
  have hbPlus_le : SCCutsPre.bPlus G d O p v (jHor d R) ≤ ((d : ℝ)⁻¹) ^ (1000 * R) := by
    have h2 := hj1.2
    cases init
    · simp only [Bool.false_eq_true, ↓reduceIte, SCCutsPre.bDart] at h2
      by_cases hvO : v ∈ O
      · rw [if_pos hvO] at h2
        exfalso
        have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
        have hlt : ((d : ℝ)⁻¹) ^ (1000 * R) < 1 :=
          pow_lt_one₀ (by positivity) (inv_lt_one_of_one_lt₀ (by linarith)) (by omega)
        linarith
      · rwa [if_neg hvO] at h2
    · simpa using h2
  refine ⟨?_, ?_, ?_⟩
  · intro j hj q hq
    obtain ⟨hpf, hlen, -, -, hlast⟩ := fwdPaths_tail_mem_pfrom G hq
    rw [← hlast]
    exact hfb.1 q.tail hpf (by omega)
  · intro j hj j' hj' q hq q' hq' hlast
    obtain ⟨hpf, hlen, -, hqeq, hql⟩ := fwdPaths_tail_mem_pfrom G hq
    obtain ⟨hpf', hlen', -, hqeq', hql'⟩ := fwdPaths_tail_mem_pfrom G hq'
    have htail_eq := hfb.2 q.tail hpf q'.tail hpf' (by omega) (by omega) (by rw [hql, hql', hlast])
    rw [hqeq, hqeq', htail_eq]
  · intro j hj1 hj3R q hq hO
    have hrt := fwdPaths_tail_mem_rtPre G hq
    have hlast := (fwdPaths_tail_mem_pfrom G hq).2.2.2.2
    have hlow := pow_inv_le_bPlus_of_hit_O G hd hdeg O hpv hj1
      (hj3R.trans (three_mul_le_jHor (d := d))) hrt (hlast.symm ▸ hO)
    have hhd : ((d : ℝ)⁻¹) ^ (1000 * R) < ((d : ℝ)⁻¹) ^ j := by
      have hd1 : (1 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 1 < d)
      have hdi0 : (0 : ℝ) < (d : ℝ)⁻¹ := inv_pos.2 (by linarith)
      have hdi1 : (d : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hd1
      exact pow_lt_pow_right_of_lt_one₀ hdi0 hdi1 (by omega)
    linarith

lemma vtx_not_mem_inc {d : ℕ} {c0 : ℝ} (hc0 : 0 < c0) {K R : ℕ} (hR : 1 ≤ R)
    {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R) {W : V → ℝ} {O : Finset V}
    {a₀ x : V} (hax : G.Adj a₀ x) {k : ℕ} (hkn : k ≤ nBat R θ) {u : List V}
    (hu : u ∈ rtPre G a₀ x (batAt R θ k).start)
    (hok : okBef G d c0 W O R θ a₀ x u k) :
    vtx x u (batAt R θ k).start ∉ insert a₀ (retInt G R θ a₀ x u k) := by
  have hulen : u.length = (batAt R θ k).start + 1 := (mem_filter.1 hu).2.1
  have hv_ne_a0 : vtx x u (batAt R θ k).start ≠ a₀ := by
    intro heq
    have hmem : vtx x u (batAt R θ k).start ∈ u := by
      unfold vtx
      rw [List.getD_eq_getElem _ _ (by omega)]
      exact List.getElem_mem (by omega)
    exact (mem_filter.1 hu).2.2 (heq ▸ hmem)
  by_cases hk0 : k = 0
  · subst hk0
    simp [retInt, hv_ne_a0]
  · intro hmem
    rcases mem_insert.1 hmem with heq | hret
    · exact hv_ne_a0 heq
    · simp only [retInt, mem_biUnion, mem_range, mem_sdiff] at hret
      obtain ⟨k', hk'lt, hfwd_in, hfwd_out⟩ := hret
      by_cases hk'eq : k' = k - 1
      · subst hk'eq
        apply hfwd_out
        have hsucc : (batAt R θ (k - 1)).start + (batAt R θ (k - 1)).len = (batAt R θ k).start := by
          have := batAt_start_succ hc0 hR hθ (by omega : k - 1 < nBat R θ)
          rwa [Nat.sub_add_cancel (by omega : 1 ≤ k)] at this
        have hb := batAt_bounds hc0 hR hθ (by omega : k - 1 < nBat R θ)
        have hDpos : 0 < (batAt R θ (k - 1)).dep - (batAt R θ (k - 1)).len := by omega
        rw [hsucc]
        simp only [fwdSet, mem_biUnion, mem_range, mem_image]
        refine ⟨0, hDpos, [prd a₀ u (batAt R θ k).start, vtx x u (batAt R θ k).start], ?_, by simp⟩
        have hadj := prd_adj_vtx G hax hu
        simp only [SCLarge.fwdPaths, mem_filter, Walks.mem_pfrom]
        exact ⟨⟨rfl, by simp [hadj.ne], by simp [hadj]⟩, rfl, rfl⟩
      · have hk'lt2 : k' < k - 1 := by omega
        have hchk := hok (k - 1) (by omega)
        have hfwd := hchk.2.2
        have hsucc : (batAt R θ (k - 1)).start + (batAt R θ (k - 1)).len = (batAt R θ k).start := by
          have := batAt_start_succ hc0 hR hθ (by omega : k - 1 < nBat R θ)
          rwa [Nat.sub_add_cancel (by omega : 1 ≤ k)] at this
        have hb := batAt_bounds hc0 hR hθ (by omega : k - 1 < nBat R θ)
        have hsp := spine_mem_fwdPaths G hax (t := (batAt R θ k).start)
          (s := (batAt R θ (k - 1)).start) (j := (batAt R θ (k - 1)).len) (by omega) hu
        have hnotInc := (hfwd.2.2 (batAt R θ (k - 1)).len hb.1 (by omega) _ hsp.1).2.1
        rw [hsp.2, hsucc] at hnotInc
        apply hnotInc
        refine mem_insert_of_mem ?_
        simp only [retInt, mem_biUnion, mem_range, mem_sdiff]
        exact ⟨k', hk'lt2, hfwd_in, hfwd_out⟩

lemma prd_mem_inc {c0 : ℝ} (hc0 : 0 < c0) {K R : ℕ} (hR : 1 ≤ R)
    {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R) {a₀ x : V} (hax : G.Adj a₀ x)
    {k k' : ℕ} (hk' : k' < k) (hkn : k ≤ nBat R θ) {u : List V}
    (hu : u ∈ rtPre G a₀ x (batAt R θ k).start) :
    prd a₀ u (batAt R θ k').start ∈ insert a₀ (retInt G R θ a₀ x u k') := by
  by_cases hk'0 : k' = 0
  · subst hk'0
    rw [batAt_start_zero hc0 hR hθ]
    simp [prd]
  · refine mem_insert_of_mem ?_
    simp only [retInt, mem_biUnion, mem_range, mem_sdiff]
    refine ⟨k' - 1, by omega, ?_, ?_⟩
    · have hsucc : (batAt R θ (k' - 1)).start + (batAt R θ (k' - 1)).len = (batAt R θ k').start := by
        have := batAt_start_succ hc0 hR hθ (by omega : k' - 1 < nBat R θ)
        rwa [Nat.sub_add_cancel (by omega : 1 ≤ k')] at this
      have hb := batAt_bounds hc0 hR hθ (by omega : k' - 1 < nBat R θ)
      have hsk_le : (batAt R θ k').start ≤ (batAt R θ k).start :=
        batAt_start_mono hc0 hR hθ (by omega) hkn
      have hsp := spine_mem_fwdPaths G hax (t := (batAt R θ k).start)
        (s := (batAt R θ (k' - 1)).start) (j := (batAt R θ (k' - 1)).len - 1) (by omega) hu
      simp only [fwdSet, mem_biUnion, mem_range, mem_image]
      refine ⟨(batAt R θ (k' - 1)).len - 1, by omega, _, hsp.1, ?_⟩
      rw [hsp.2]
      have hspos : 1 ≤ (batAt R θ k').start := batAt_start_pos hc0 hR hθ (by omega) (by omega)
      have hidx : (batAt R θ (k' - 1)).start + ((batAt R θ (k' - 1)).len - 1) =
          (batAt R θ k').start - 1 := by omega
      have hulen : u.length = (batAt R θ k).start + 1 := (mem_filter.1 hu).2.1
      rw [hidx]; unfold vtx prd
      rw [if_neg (by omega), List.getD_eq_getElem _ _ (by omega),
        List.getD_eq_getElem _ _ (by omega)]
    · have hsucc : (batAt R θ (k' - 1)).start + (batAt R θ (k' - 1)).len = (batAt R θ k').start := by
        have := batAt_start_succ hc0 hR hθ (by omega : k' - 1 < nBat R θ)
        rwa [Nat.sub_add_cancel (by omega : 1 ≤ k')] at this
      rw [hsucc]
      simp only [fwdSet, mem_biUnion, mem_range, mem_image, not_exists, not_and]
      intro j _ q hq heq
      obtain ⟨-, hlen, hp, -, hlast⟩ := fwdPaths_tail_mem_pfrom G hq
      have hne : q.tail ≠ [] := List.ne_nil_of_length_pos (by omega)
      have hmem : q.tail.getLastD (vtx x u (batAt R θ k').start) ∈ q.tail :=
        List.mem_of_getLast? (getLast?_eq_some_getLastD hne _)
      rw [hlast, heq] at hmem
      exact hp hmem

/-- **Claim 1**: if `z ∈ fwdSet(k') \ fwdSet_end(k')` is reached by `r ∈ fwdPaths G p' v' m`
(`1 ≤ m < T'`), then its parent `r[m]` ALSO lies in `fwdSet(k') \ fwdSet_end(k')` (`batches.md:34`). -/
lemma parent_mem_retInt {d : ℕ} {c0 : ℝ} (hc0 : 0 < c0) {K R : ℕ} (hR : 1 ≤ R)
    {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R) {W : V → ℝ} {O : Finset V}
    {a₀ x : V} (hax : G.Adj a₀ x) {k k' : ℕ} (hk' : k' < k) (hkn : k ≤ nBat R θ)
    {u : List V} (hu : u ∈ rtPre G a₀ x (batAt R θ k).start)
    (hok : okBef G d c0 W O R θ a₀ x u k)
    {m : ℕ} (hm1 : 1 ≤ m) (hmT : m < (batAt R θ k').dep) {r : List V}
    (hr : r ∈ SCLarge.fwdPaths G (prd a₀ u (batAt R θ k').start)
      (vtx x u (batAt R θ k').start) m)
    (hz_not : r.getLastD (prd a₀ u (batAt R θ k').start) ∉
      fwdSet G (prd a₀ u ((batAt R θ k').start + (batAt R θ k').len))
        (vtx x u ((batAt R θ k').start + (batAt R θ k').len))
        ((batAt R θ k').dep - (batAt R θ k').len)) :
    (r.dropLast).getLastD (prd a₀ u (batAt R θ k').start) ∈ retInt G R θ a₀ x u k := by
  set s' := (batAt R θ k').start
  set l' := (batAt R θ k').len
  set T' := (batAt R θ k').dep
  set p' := prd a₀ u s'
  set v' := vtx x u s'
  set p'' := prd a₀ u (s' + l')
  set v'' := vtx x u (s' + l')
  have hb := batAt_bounds hc0 hR hθ (by omega : k' < nBat R θ)
  have hchk := hok k' hk'
  have hfwd := hchk.2.2
  have hr_len : r.length = m + 2 := (mem_filter.1 hr).2.1
  have hr_ne : r ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hrdl_mem : r.dropLast ∈ SCLarge.fwdPaths G p' v' (m - 1) := by
    simp only [SCLarge.fwdPaths, mem_filter, Walks.mem_pfrom] at hr ⊢
    obtain ⟨⟨hhead, hnd, hch⟩, hlen, h1⟩ := hr
    have hsplit : r.dropLast ++ [r.getLastD p'] = r := split_dropLast_getLastD hr_ne p'
    have hdllen : r.dropLast.length = m + 1 := by simp [hlen]
    have hdlne : r.dropLast ≠ [] := List.ne_nil_of_length_pos (by omega)
    refine ⟨⟨?_, (List.nodup_append.1 (hsplit.symm ▸ hnd)).1,
      (List.isChain_append.1 (hsplit.symm ▸ hch)).1⟩, by omega, ?_⟩
    · rw [← hsplit, List.head?_append_of_ne_nil _ hdlne] at hhead; exact hhead
    · rw [← hsplit, List.getElem?_append_left (by omega)] at h1; exact h1
  set y := (r.dropLast).getLastD p' with hy_def
  set z := r.getLastD p' with hz_def
  simp only [retInt, mem_biUnion, mem_range, mem_sdiff]
  refine ⟨k', hk', ?_, ?_⟩
  · simp only [fwdSet, mem_biUnion, mem_range, mem_image]
    exact ⟨m - 1, by omega, r.dropLast, hrdl_mem, rfl⟩
  · intro hy_in
    simp only [fwdSet, mem_biUnion, mem_range, mem_image] at hy_in
    obtain ⟨d₂, hd₂, q₂, hq₂, hq₂_last⟩ := hy_in
    have hs'_le : s' + l' ≤ (batAt R θ k).start := batAt_start_strictMono hc0 hR hθ hk' hkn
    set sp := p' :: (u.drop s').take (l' + 1) with hsp_def
    have hsp := spine_mem_fwdPaths G hax hs'_le hu
    have hsp_mem : sp ∈ SCLarge.fwdPaths G p' v' l' := hsp.1
    have hsp_last : sp.getLastD p' = v'' := hsp.2
    have hsp_len : sp.length = l' + 2 := (mem_filter.1 hsp_mem).2.1
    have hsp_p'' : sp[l']'(by omega) = p'' := by
      have hulen : u.length = (batAt R θ k).start + 1 := (mem_filter.1 hu).2.1
      have h1 : sp[l']'(by omega) = ((u.drop s').take (l' + 1))[l' - 1]'(by simp [hulen]; omega) := by
        have hpos : 1 ≤ l' := hb.1
        obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le' hpos
        have hsp_eq : sp[l']'(by omega) = sp[n + 1]'(by omega) := by congr 1
        rw [hsp_eq]
        simp only [sp, List.getElem_cons_succ]
        congr 1; omega
      rw [h1, List.getElem_take, List.getElem_drop]
      simp only [p'', prd]
      rw [if_neg (by omega), List.getD_eq_getElem u a₀ (by omega)]
      congr 1; omega
    have hq₂_len : q₂.length = d₂ + 2 := (mem_filter.1 hq₂).2.1
    have hq₂_0 : q₂[0]'(by omega) = p'' := by
      have hh := (Walks.mem_pfrom.1 (mem_filter.1 hq₂).1).1
      rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hh
      exact Option.some.inj hh
    have hq₂_1 : q₂[1]'(by omega) = v'' := by
      have h1 := (mem_filter.1 hq₂).2.2
      rw [List.getElem?_eq_getElem (by omega)] at h1
      exact Option.some.inj h1
    set rem := q₂.drop 2 with hrem_def
    have hq₂_eq : q₂ = p'' :: v'' :: rem := by
      rcases hq₂_c : q₂ with _ | ⟨a, _ | ⟨b, t⟩⟩
      · simp [hq₂_c] at hq₂_len
      · simp [hq₂_c] at hq₂_len
      · simp only [hq₂_c, List.getElem_cons_zero] at hq₂_0
        simp only [hq₂_c, List.getElem_cons_succ, List.getElem_cons_zero] at hq₂_1
        subst hq₂_0; subst hq₂_1
        simp [rem, hq₂_c]
    have hrem_len : rem.length = d₂ := by simp [rem, hq₂_len]
    have hsp_nd : sp.Nodup := (Walks.mem_pfrom.1 (mem_filter.1 hsp_mem).1).2.1
    have hsp_ch : sp.IsChain G.Adj := (Walks.mem_pfrom.1 (mem_filter.1 hsp_mem).1).2.2
    have hq₂_nd : q₂.Nodup := (Walks.mem_pfrom.1 (mem_filter.1 hq₂).1).2.1
    have hq₂_ch : q₂.IsChain G.Adj := (Walks.mem_pfrom.1 (mem_filter.1 hq₂).1).2.2
    have hcat_ch : (sp ++ rem).IsChain G.Adj := by
      rw [hq₂_eq] at hq₂_ch
      have hvr_ch : (v'' :: rem).IsChain G.Adj := (List.isChain_cons_cons.1 hq₂_ch).2
      have hsplast : sp.getLast? = some v'' := by
        rw [getLast?_eq_some_getLastD (by simp [sp]) p', hsp_last]
      exact isChain_append_of_cons G hsp_ch hsplast hvr_ch
    have hcat_nd : (sp ++ rem).Nodup := by
      by_contra hnotnd
      have hrem_nd : rem.Nodup := by
        rw [hq₂_eq] at hq₂_nd
        exact (List.nodup_cons.1 (List.nodup_cons.1 hq₂_nd).2).2
      have hmeet : ∃ w ∈ rem, w ∈ sp := by
        by_contra hdisj
        push Not at hdisj
        exact hnotnd (List.nodup_append.2 ⟨hsp_nd, hrem_nd, fun a ha b hb heq =>
          hdisj b hb (heq ▸ ha)⟩)
      obtain ⟨A, w, B, hrem_split, hw_sp, hA_disj⟩ := Walks.first_hit sp hmeet
      set α := sp ++ A with hα_def
      have hA_len : A.length < d₂ := by
        have := congrArg List.length hrem_split
        simp [hrem_len] at this; omega
      have hα_nd : α.Nodup := by
        have hA_nd : A.Nodup := (List.nodup_append.1 (hrem_split ▸ hrem_nd)).1
        exact List.nodup_append.2 ⟨hsp_nd, hA_nd, fun a ha b hb heq => hA_disj b hb (heq ▸ ha)⟩
      have hα_ch : α.IsChain G.Adj := by
        have h1 : sp ++ rem = α ++ (w :: B) := by rw [hrem_split]; simp [α]
        exact (List.isChain_append.1 (h1 ▸ hcat_ch)).1
      have hα_adj_w : G.Adj (α.getLastD p') w := by
        have h1 : sp ++ rem = α ++ (w :: B) := by rw [hrem_split]; simp [α]
        have hch1 := List.isChain_append.1 (h1 ▸ hcat_ch)
        exact hch1.2.2 (α.getLastD p') (getLast?_eq_some_getLastD (by simp [α, sp]) p') w rfl
      have hα_mem : α ∈ SCLarge.fwdPaths G p' v' (l' + A.length) := by
        simp only [SCLarge.fwdPaths, mem_filter, Walks.mem_pfrom]
        have hsp_h := (Walks.mem_pfrom.1 (mem_filter.1 hsp_mem).1).1
        have hsp_1 := (mem_filter.1 hsp_mem).2.2
        refine ⟨⟨by rw [List.head?_append_of_ne_nil _ (by simp [sp])]; exact hsp_h, hα_nd, hα_ch⟩,
          by simp [α, hsp_len]; omega,
          by rw [List.getElem?_append_left (by omega)]; exact hsp_1⟩
      have hw_ne_p'' : w ≠ p'' := by
        rw [hq₂_eq] at hq₂_nd
        have hw_rem : w ∈ rem := by rw [hrem_split]; simp
        intro h; exact (List.nodup_cons.1 hq₂_nd).1 (by simp [← h, hw_rem])
      have hw_ne_v'' : w ≠ v'' := by
        rw [hq₂_eq] at hq₂_nd
        have hw_rem : w ∈ rem := by rw [hrem_split]; simp
        intro h; exact (List.nodup_cons.1 (List.nodup_cons.1 hq₂_nd).2).1 (h ▸ hw_rem)
      obtain ⟨idx, hidx, hw_eq⟩ := List.mem_iff_getElem.1 hw_sp
      by_cases hidx0 : idx = 0
      · have hw_p' : w = p' := by
          subst hidx0; rw [← hw_eq]; simp [sp]
        have hp'_inc : p' ∈ insert a₀ (retInt G R θ a₀ x u k') :=
          prd_mem_inc G hc0 hR hθ hax hk' hkn hu
        exact (hfwd.2.2 (l' + A.length) (by omega) (by omega) α hα_mem).2.2 p' hp'_inc
          (hw_p' ▸ hα_adj_w)
      · have hidx_lt : idx < l' := by
          have h1 : idx ≠ l' := fun h => by
            subst h; exact hw_ne_p'' (hw_eq.symm.trans hsp_p'')
          have h2 : idx ≠ l' + 1 := fun h => by
            subst h
            have hlast_sp : sp[l' + 1]'(by omega) = v'' := by
              rw [← hsp_last, List.getLastD_eq_getLast?, List.getLast?_eq_getElem?,
                List.getElem?_eq_getElem (by omega), Option.getD_some]
              congr 1; omega
            exact hw_ne_v'' (hw_eq.symm.trans hlast_sp)
          omega
        set α₂ := sp.take (idx + 1) ++ [α.getLastD p'] with hα₂_def
        have htk_len : (sp.take (idx + 1)).length = idx + 1 :=
          List.length_take_of_le (by omega)
        have hα₂_mem : α₂ ∈ SCLarge.fwdPaths G p' v' idx := by
          simp only [SCLarge.fwdPaths, mem_filter, Walks.mem_pfrom]
          have hsp_h := (Walks.mem_pfrom.1 (mem_filter.1 hsp_mem).1).1
          have hsp_1 := (mem_filter.1 hsp_mem).2.2
          have htk_nd : (sp.take (idx + 1)).Nodup :=
            (List.nodup_append.1 (by rwa [List.take_append_drop])).1
          have htk_ch : (sp.take (idx + 1)).IsChain G.Adj :=
            (List.isChain_append.1 (by rwa [List.take_append_drop])).1
          have hlast_not_tk : α.getLastD p' ∉ sp.take (idx + 1) := by
            intro hmem
            obtain ⟨j1, hj1, hget⟩ := List.mem_iff_getElem.1 hmem
            have hα_len : α.length = l' + A.length + 2 := by simp [α, hsp_len]; omega
            have hlast_α : α.getLastD p' = α[l' + A.length + 1]'(by omega) := by
              rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?,
                List.getElem?_eq_getElem (by omega), Option.getD_some]
              congr 1; omega
            have hget2 : α[j1]'(by omega) = α[l' + A.length + 1]'(by omega) := by
              rw [← hlast_α, ← hget]
              simp [α, List.getElem_append_left (show j1 < sp.length by omega)]
            have hfin : (⟨j1, by omega⟩ : Fin α.length) = ⟨l' + A.length + 1, by omega⟩ :=
              (List.nodup_iff_injective_getElem.1 hα_nd) hget2
            simp only [Fin.mk.injEq] at hfin
            omega
          have htk_last : (sp.take (idx + 1)).getLast? = some w := by
            rw [List.getLast?_eq_getElem?, htk_len, show idx + 1 - 1 = idx by omega,
              List.getElem?_eq_getElem (by omega), List.getElem_take, hw_eq]
          refine ⟨⟨?_, List.nodup_append.2 ⟨htk_nd, List.nodup_singleton _,
              fun a ha b hb heq => by simp at hb; subst hb; subst heq; exact hlast_not_tk ha⟩,
            List.isChain_append.2 ⟨htk_ch, List.isChain_singleton _, fun a ha b hb => by
              rw [htk_last] at ha
              simp only [Option.mem_def, Option.some.injEq, List.head?_cons] at ha hb
              rw [← ha, ← hb]; exact hα_adj_w.symm⟩⟩,
            by simp [α₂, htk_len], ?_⟩
          · rw [List.head?_append_of_ne_nil _ (List.ne_nil_of_length_pos (by omega))]
            have h1 := hsp_h
            rw [← List.take_append_drop (idx + 1) sp,
              List.head?_append_of_ne_nil _ (List.ne_nil_of_length_pos (by omega))] at h1
            exact h1
          · rw [List.getElem?_append_left (by omega)]
            have h1 := hsp_1
            rw [← List.take_append_drop (idx + 1) sp,
              List.getElem?_append_left (by omega)] at h1
            exact h1
        have hα₂_last : α₂.getLastD p' = α.getLastD p' := by simp [α₂]
        have heq_α := hfwd.2.1 (l' + A.length) (by omega) idx (by omega) α hα_mem α₂ hα₂_mem
          hα₂_last.symm
        have hlen_eq := congrArg List.length heq_α
        simp [α, α₂, hsp_len, htk_len] at hlen_eq
        omega
    -- Now `sp ++ rem ∈ fwdPaths G p' v' (l' + d₂)` with endpoint `y`, so `r.dropLast = sp ++ rem`
    have hcat_mem : sp ++ rem ∈ SCLarge.fwdPaths G p' v' (l' + d₂) := by
      simp only [SCLarge.fwdPaths, mem_filter, Walks.mem_pfrom]
      have hsp_h := (Walks.mem_pfrom.1 (mem_filter.1 hsp_mem).1).1
      have hsp_1 := (mem_filter.1 hsp_mem).2.2
      refine ⟨⟨by rw [List.head?_append_of_ne_nil _ (by simp [sp])]; exact hsp_h, hcat_nd, hcat_ch⟩,
        by simp [hsp_len, hrem_len]; omega,
        by rw [List.getElem?_append_left (by omega)]; exact hsp_1⟩
    have hcat_last : (sp ++ rem).getLastD p' = y := by
      rw [← hq₂_last, hq₂_eq]
      rcases hrem : rem with _ | ⟨c, rem'⟩
      · rw [List.append_nil, hsp_last]; simp [List.getLastD_eq_getLast?]
      · rw [getLastD_append_of_ne_nil (by simp), getLastD_cons_cons, getLastD_cons_cons]
        rw [List.getLastD_eq_getLast?, List.getLastD_eq_getLast?,
          List.getLast?_eq_some_getLast (by simp : c :: rem' ≠ [])]; rfl
    have hrdl_eq : r.dropLast = sp ++ rem :=
      hfwd.2.1 (m - 1) (by omega) (l' + d₂) (by omega) r.dropLast hrdl_mem (sp ++ rem) hcat_mem
        (by rw [hcat_last])
    have hml : m - 1 = l' + d₂ := by
      have := congrArg List.length hrdl_eq
      simp [hr_len, hsp_len, hrem_len] at this
      omega
    have hr_eq : r = sp ++ rem ++ [z] := by
      rw [← split_dropLast_getLastD hr_ne p', hrdl_eq]
    have hsp_drop : sp.drop l' = [p'', v''] := by
      have hlen2 : (sp.drop l').length = 2 := by simp [hsp_len]
      rcases hsd : sp.drop l' with _ | ⟨a, _ | ⟨b, _ | ⟨c, t⟩⟩⟩
      · simp [hsd] at hlen2
      · simp [hsd] at hlen2
      · have ha : a = p'' := by
          have h1 : (sp.drop l')[0]'(by simp [hsd]) = sp[l']'(by omega) := by simp
          simp only [hsd, List.getElem_cons_zero] at h1
          exact h1.trans hsp_p''
        have hb' : b = v'' := by
          have h1 : (sp.drop l')[1]'(by simp [hsd]) = sp[l' + 1]'(by omega) := by simp
          simp only [hsd, List.getElem_cons_succ, List.getElem_cons_zero] at h1
          have hlast_sp : sp[l' + 1]'(by omega) = v'' := by
            rw [← hsp_last, List.getLastD_eq_getLast?, List.getLast?_eq_getElem?,
              List.getElem?_eq_getElem (by omega), Option.getD_some]
            congr 1; omega
          exact h1.trans hlast_sp
        rw [ha, hb']
      · simp [hsd] at hlen2
    have hq2z_eq : q₂ ++ [z] = r.drop l' := by
      rw [hr_eq, List.append_assoc, List.drop_append_of_le_length (by omega), hsp_drop, hq₂_eq]
      simp
    have hq2z_mem : q₂ ++ [z] ∈ SCLarge.fwdPaths G p'' v'' (d₂ + 1) := by
      simp only [SCLarge.fwdPaths, mem_filter, Walks.mem_pfrom]
      have hr_nd : r.Nodup := (Walks.mem_pfrom.1 (mem_filter.1 hr).1).2.1
      have hr_ch : r.IsChain G.Adj := (Walks.mem_pfrom.1 (mem_filter.1 hr).1).2.2
      have hnd' : (q₂ ++ [z]).Nodup := by
        rw [hq2z_eq]; exact (List.nodup_append.1 (by rwa [List.take_append_drop])).2.1
      have hch' : (q₂ ++ [z]).IsChain G.Adj := by
        rw [hq2z_eq]; exact (List.isChain_append.1 (by rwa [List.take_append_drop])).2.1
      refine ⟨⟨by rw [hq₂_eq]; rfl, hnd', hch'⟩, by simp [hq₂_len],
        by rw [hq₂_eq]; rfl⟩
    apply hz_not
    simp only [fwdSet, mem_biUnion, mem_range, mem_image]
    exact ⟨d₂ + 1, by omega, q₂ ++ [z], hq2z_mem, by simp⟩

/-- When `okBef` and `chkJ1` hold but `chkFwd` fails, there is a forbidden extension within
`6R + 2` steps (`batches.md:33-37`). -/
lemma not_chkFwd_implies_card_ext_le {d : ℕ} (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1)
    {h0_P4 : ℕ}
    (hP4c : ∀ (v : V) (h : ℕ), h0_P4 ≤ h → SCCutsPre.V0c G d v ≤ ((d : ℝ)⁻¹) ^ h →
      SCCutsPre.FullBall G d v (h / 5))
    {c0 : ℝ} (hc0 : 0 < c0) (hc0s : c0 ≤ 1 / 6000) {K R : ℕ} (hR2 : 2 ≤ R) (hRh0 : h0_P4 ≤ R)
    {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R) {W : V → ℝ} (hW : ∀ z, 0 ≤ W z)
    {O : Finset V} {a₀ x : V} (hax : G.Adj a₀ x) {k : ℕ} (hkn : k ≤ nBat R θ) {u : List V}
    (hu : u ∈ rtPre G a₀ x (batAt R θ k).start)
    (hok : okBef G d c0 W O R θ a₀ x u k)
    (hj1 : chkJ1 G d c0 W O R (decide ((batAt R θ k).start = 0))
      (prd a₀ u (batAt R θ k).start) (vtx x u (batAt R θ k).start))
    (hnfwd : ¬ chkFwd G d O (insert a₀ (retInt G R θ a₀ x u k))
      (prd a₀ u (batAt R θ k).start) (vtx x u (batAt R θ k).start) (3 * R)) :
    ((rtPre G a₀ x ((batAt R θ k).start + (6 * R + 2))).filter (fun w => u <+: w)).card ≤
      d ^ (6 * R + 2) - 1 := by
  have hR1 : 1 ≤ R := by omega
  set t := (batAt R θ k).start
  set p := prd a₀ u t
  set v := vtx x u t
  set Inc := insert a₀ (retInt G R θ a₀ x u k)
  have hpv : G.Adj p v := prd_adj_vtx G hax hu
  have h123 := chkJ1_implies_chkFwd_123 G hd hdeg hP4c hc0 hc0s hW hR2 hRh0 hpv hj1
  have hfb := chkJ1_implies_fullBall G hd hdeg hP4c hc0 hc0s hW hR2 hRh0 hj1
  have hv_not_inc : v ∉ Inc := vtx_not_mem_inc G hc0 hR1 hθ hax hkn hu hok
  -- Step 1: Failure of `chkFwd` gives a forward path of length `1 ≤ j ≤ 3R + 1` ending in `Inc`.
  have hex_inc : ∃ j, 1 ≤ j ∧ j ≤ 3 * R + 1 ∧ ∃ q ∈ SCLarge.fwdPaths G p v j, q.getLastD p ∈ Inc := by
    by_cases h4 : ∀ j, 1 ≤ j → j ≤ 3 * R → ∀ q ∈ SCLarge.fwdPaths G p v j, q.getLastD p ∉ Inc
    · have h5 : ∃ j, 1 ≤ j ∧ j ≤ 3 * R ∧ ∃ q ∈ SCLarge.fwdPaths G p v j,
          ∃ y ∈ Inc, G.Adj (q.getLastD p) y := by
        by_contra hno
        push Not at hno
        exact hnfwd ⟨h123.1, h123.2.1, fun j hj1 hj3 q hq =>
          ⟨h123.2.2 j hj1 hj3 q hq, h4 j hj1 hj3 q hq, hno j hj1 hj3 q hq⟩⟩
      obtain ⟨j, hj1, hj3, q, hq, y, hyInc, hadj⟩ := h5
      by_cases hyq : y ∈ q
      · exfalso
        obtain ⟨hpf, hlen, hp, hqeq, hql⟩ := fwdPaths_tail_mem_pfrom G hq
        obtain ⟨i, hi, hy_eq⟩ := List.mem_iff_getElem.1 hyq
        have hqlen : q.length = j + 2 := (mem_filter.1 hq).2.1
        by_cases hi0 : i = 0
        · have hyp : y = p := by
            subst hi0
            have hh := (Walks.mem_pfrom.1 (mem_filter.1 hq).1).1
            rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hh
            rw [← hy_eq]; exact Option.some.inj hh
          -- `[v, p]` and `q.tail ++ [p]` contradict `FullBall G d v (3 * R + 1)`
          have hvp : [v, p] ∈ Walks.pfrom G v :=
            Walks.mem_pfrom.2 ⟨rfl, by simp [hpv.symm.ne], by simp [hpv.symm]⟩
          have hqtp : q.tail ++ [p] ∈ Walks.pfrom G v := by
            obtain ⟨hh, hnd, hch⟩ := Walks.mem_pfrom.1 hpf
            have hne : q.tail ≠ [] := List.ne_nil_of_length_pos (by omega)
            refine Walks.mem_pfrom.2 ⟨by rw [List.head?_append_of_ne_nil _ hne]; exact hh,
              List.nodup_append.2 ⟨hnd, List.nodup_singleton _,
                fun a ha b hb heq => by simp at hb; exact hp (hb ▸ heq ▸ ha)⟩,
              List.isChain_append.2 ⟨hch, List.isChain_singleton _, fun a ha b hb => by
                rw [getLast?_eq_some_getLastD hne v] at ha
                simp only [Option.mem_def, Option.some.injEq, List.head?_cons] at ha hb
                rw [← ha, ← hb, hql]; exact hyp ▸ hadj⟩⟩
          have heq := hfb.2 [v, p] hvp (q.tail ++ [p]) hqtp (by simp)
            (by simp [hlen]; omega) (by simp)
          have := congrArg List.length heq
          simp [hlen] at this; omega
        · by_cases hi1 : i = 1
          · have hyv : y = v := by
              subst hi1
              have h1 := (mem_filter.1 hq).2.2
              rw [List.getElem?_eq_getElem (by omega)] at h1
              rw [← hy_eq]; exact Option.some.inj h1
            exact hv_not_inc (hyv ▸ hyInc)
          · by_cases hilast : i = j + 1
            · have hyend : y = q.getLastD p := by
                subst hilast
                rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?,
                  List.getElem?_eq_getElem (by omega), Option.getD_some, ← hy_eq]
                congr 1; omega
              exact G.loopless.irrefl y (hyend ▸ hadj)
            · -- `2 ≤ i ≤ j`: `q.take (i + 1) ∈ fwdPaths G p v (i - 1)` ends in `y ∈ Inc`, contradicting `h4`
              have hqt : q.take (i + 1) ∈ SCLarge.fwdPaths G p v (i - 1) := by
                simp only [SCLarge.fwdPaths, mem_filter, Walks.mem_pfrom] at hq ⊢
                obtain ⟨⟨hh, hnd, hch⟩, hlen', h1⟩ := hq
                have htl : (q.take (i + 1)).length = i + 1 := List.length_take_of_le (by omega)
                refine ⟨⟨by rw [← List.take_append_drop (i + 1) q,
                      List.head?_append_of_ne_nil _ (List.ne_nil_of_length_pos (by omega))] at hh; exact hh,
                    (List.nodup_append.1 (by rwa [List.take_append_drop])).1,
                    (List.isChain_append.1 (by rwa [List.take_append_drop])).1⟩,
                  by omega,
                  by rw [← List.take_append_drop (i + 1) q, List.getElem?_append_left (by omega)] at h1; exact h1⟩
              have hqt_last : (q.take (i + 1)).getLastD p = y := by
                have htl : (q.take (i + 1)).length = i + 1 := List.length_take_of_le (by omega)
                rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?,
                  List.getElem?_eq_getElem (by omega), Option.getD_some, List.getElem_take]
                have hget : q[(q.take (i + 1)).length - 1]'(by omega) = q[i]'(by omega) := by
                  congr 1; omega
                rw [hget, hy_eq]
              exact h4 (i - 1) (by omega) (by omega) (q.take (i + 1)) hqt (hqt_last ▸ hyInc)
      · -- `y ∉ q`: `q ++ [y] ∈ fwdPaths G p v (j + 1)`
        have hqy : q ++ [y] ∈ SCLarge.fwdPaths G p v (j + 1) := by
          simp only [SCLarge.fwdPaths, mem_filter, Walks.mem_pfrom] at hq ⊢
          obtain ⟨⟨hh, hnd, hch⟩, hlen', h1⟩ := hq
          have hqne : q ≠ [] := List.ne_nil_of_length_pos (by omega)
          refine ⟨⟨by rw [List.head?_append_of_ne_nil _ hqne]; exact hh,
              List.nodup_append.2 ⟨hnd, List.nodup_singleton _,
                fun a ha b hb heq => by simp at hb; exact hyq (hb ▸ heq ▸ ha)⟩,
              List.isChain_append.2 ⟨hch, List.isChain_singleton _, fun a ha b hb => by
                rw [getLast?_eq_some_getLastD hqne p] at ha
                simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hb
                rw [Option.some.inj ha.symm, ← hb]; exact hadj⟩⟩,
            by simp [hlen'], by rw [List.getElem?_append_left (by omega)]; exact h1⟩
        exact ⟨j + 1, by omega, by omega, q ++ [y], hqy, by simp [hyInc]⟩
    · push Not at h4
      obtain ⟨j, hj1, hj3, q, hq, hinc⟩ := h4
      exact ⟨j, hj1, by omega, q, hq, hinc⟩
  -- Step 2: Take a shortest such `j` (`1 ≤ j ≤ 3R + 1`).
  classical
  let Pj : ℕ → Prop := fun j => 1 ≤ j ∧ j ≤ 3 * R + 1 ∧
    ∃ q ∈ SCLarge.fwdPaths G p v j, q.getLastD p ∈ Inc
  have hPj : ∃ j, Pj j := hex_inc
  set j := Nat.find hPj
  have hj_spec : Pj j := Nat.find_spec hPj
  have hj_min : ∀ j' < j, ¬ Pj j' := fun j' hj' => Nat.find_min hPj hj'
  obtain ⟨hj1, hj31, q, hq, hz_inc⟩ := hj_spec
  obtain ⟨hγ_pf, hγ_len, hp_not_γ, hq_eq, hγ_last⟩ := fwdPaths_tail_mem_pfrom G hq
  set γ := q.tail with hγ_def
  set z := q.getLastD p with hz_def
  have hγ_head : γ.head? = some v := (Walks.mem_pfrom.1 hγ_pf).1
  have hγ_nd : γ.Nodup := (Walks.mem_pfrom.1 hγ_pf).2.1
  have hγ_ch : γ.IsChain G.Adj := (Walks.mem_pfrom.1 hγ_pf).2.2
  have hγ_eq : γ = v :: γ.tail := by
    rcases h : γ with _ | ⟨a, r⟩
    · simp [h] at hγ_len
    · simp only [h, List.head?_cons, Option.some.injEq] at hγ_head
      rw [hγ_head]; rfl
  have hγt_len : γ.tail.length = j := by
    have := congrArg List.length hγ_eq; simp only [hγ_len, List.length_cons] at this; omega
  have hγt_nd : γ.tail.Nodup := by
    rw [hγ_eq] at hγ_nd; exact (List.nodup_cons.1 hγ_nd).2
  have hu_len : u.length = t + 1 := (mem_filter.1 hu).2.1
  have hu_nd : u.Nodup := (Walks.mem_pfrom.1 (mem_filter.1 hu).1).2.1
  have hu_ch : u.IsChain G.Adj := (Walks.mem_pfrom.1 (mem_filter.1 hu).1).2.2
  have hu_head : u.head? = some x := (Walks.mem_pfrom.1 (mem_filter.1 hu).1).1
  have hu_a0 : a₀ ∉ u := (mem_filter.1 hu).2.2
  have hu_last : u.getLastD x = v := (vtx_eq_getLastD G hu).symm
  -- Step 3: Split on whether `γ.tail` meets `a₀ :: u` (Possibility 2A vs 2B).
  by_cases hhit : ∃ w ∈ γ.tail, w ∈ a₀ :: u
  · -- Possibility 2A: follow `γ.tail` to its first hit in `a₀ :: u`.
    obtain ⟨A, b, B, hγt_split, hb_mem, hA_disj⟩ := Walks.first_hit (a₀ :: u) hhit
    have hA_len : A.length < j := by
      have := congrArg List.length hγt_split; simp [hγt_len] at this; omega
    set η := u ++ A with hη_def
    have hη_len : η.length = t + A.length + 1 := by simp [η, hu_len]; omega
    have hη_mem : η ∈ rtPre G a₀ x (t + A.length) := by
      simp only [rtPre, mem_filter, Walks.mem_pfrom]
      have hA_nd : A.Nodup := (List.nodup_append.1 (hγt_split ▸ hγt_nd)).1
      have hA_ch : (v :: A).IsChain G.Adj := by
        have h1 : γ = (v :: A) ++ (b :: B) := by rw [hγ_eq, hγt_split]; simp
        exact (List.isChain_append.1 (h1 ▸ hγ_ch)).1
      have hη_ch : η.IsChain G.Adj :=
        isChain_append_of_cons G hu_ch
          (by rw [getLast?_eq_some_getLastD (List.ne_nil_of_length_pos (show u.length > 0 by omega)) x, hu_last])
          hA_ch
      refine ⟨⟨by rw [List.head?_append_of_ne_nil _ (List.ne_nil_of_length_pos (show u.length > 0 by omega))]; exact hu_head,
          List.nodup_append.2 ⟨hu_nd, hA_nd, fun a ha c hc heq =>
            hA_disj c hc (List.mem_cons_of_mem _ (heq ▸ ha))⟩,
          hη_ch⟩, hη_len, fun h => by
        rcases List.mem_append.1 h with h1 | h2
        · exact hu_a0 h1
        · exact hA_disj a₀ h2 List.mem_cons_self⟩
    have hη_adj_b : G.Adj (η.getLastD x) b := by
      have h1 : γ = (v :: A) ++ (b :: B) := by rw [hγ_eq, hγt_split]; simp
      have hch1 := List.isChain_append.1 (h1 ▸ hγ_ch)
      have hlast_eq : (v :: A).getLastD v = η.getLastD x :=
        getLastD_cons_eq_append hu_last
      rw [← hlast_eq]
      exact hch1.2.2 _ (getLast?_eq_some_getLastD (List.cons_ne_nil _ _) v) b rfl
    have hb_ne_prd : b ≠ prd a₀ η (t + A.length) := by
      by_cases hA_nil : A = []
      · have hηu : η = u := by simp [η, hA_nil]
        have hlen0 : A.length = 0 := by simp [hA_nil]
        rw [hlen0, Nat.add_zero, hηu]
        have hb_γ : b ∈ γ := by rw [hγ_eq, hγt_split, hA_nil]; simp
        intro heq
        exact hp_not_γ (by rw [← show b = p from heq]; exact hb_γ)
      · have hApos : 1 ≤ A.length := List.length_pos_iff.2 hA_nil
        have hpos : 1 ≤ t + A.length := by omega
        rw [prd_eq_dropLast_getLastD G hpos hη_mem]
        have hdl_in : η.dropLast.getLastD x ∈ v :: A := by
          have h1 : η.dropLast.getLastD x = η[t + A.length - 1]'(by omega) := by
            rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?,
              List.getElem?_eq_getElem (by simp [hη_len]; omega), Option.getD_some,
              List.getElem_dropLast]
            congr 1; simp [hη_len]
          rw [h1]
          by_cases hA1 : A.length = 1
          · have hidx : t + A.length - 1 = t := by omega
            have hget : η[t + A.length - 1]'(by omega) = u[t]'(by omega) := by
              rw [show η[t + A.length - 1]'(by omega) = η[t]'(by omega) by congr 1]
              simp [η, List.getElem_append_left (show t < u.length by omega)]
            have hut : u[t]'(by omega) = v := by
              rw [← hu_last, List.getLastD_eq_getLast?, List.getLast?_eq_getElem?,
                List.getElem?_eq_getElem (by omega), Option.getD_some]
              congr 1; omega
            rw [hget, hut]; simp
          · have hge : u.length ≤ t + A.length - 1 := by omega
            have hget : η[t + A.length - 1]'(by omega) = A[A.length - 2]'(by omega) := by
              simp only [η, List.getElem_append_right hge, hu_len]
              congr 1; omega
            rw [hget]
            exact List.mem_cons_of_mem _ (List.getElem_mem _)
        have h1 : γ = (v :: A) ++ (b :: B) := by rw [hγ_eq, hγt_split]; simp
        have hnd1 := List.nodup_append.1 (h1 ▸ hγ_nd)
        exact (hnd1.2.2 _ hdl_in b List.mem_cons_self).symm
    have hb_forb : b = a₀ ∨ b ∈ η := by
      rcases List.mem_cons.1 hb_mem with rfl | hbu
      · exact Or.inl rfl
      · exact Or.inr (List.mem_append_left _ hbu)
    exact card_rtPre_ext_le_pred_of_forb G hd hdeg hax (j := A.length) (M := 6 * R + 2)
      (by omega) hu hη_mem (List.prefix_append _ _) hη_adj_b hb_ne_prd hb_forb
  · -- Possibility 2B: `γ.tail` is disjoint from `a₀ :: u`, so `z ∈ retInt ... k`.
    push Not at hhit
    have hz_in_γt : z ∈ γ.tail := by
      have hne : γ.tail ≠ [] := List.ne_nil_of_length_pos (by omega)
      have : z = γ.tail.getLastD v := by
        rw [← hγ_last, hγ_eq]
        rcases h : γ.tail with _ | ⟨c, r'⟩
        · exact absurd h hne
        · rw [getLastD_cons_cons]
          rw [List.getLastD_eq_getLast?, List.getLastD_eq_getLast?,
            List.getLast?_eq_some_getLast (by simp : c :: r' ≠ [])]; rfl
      rw [this]; exact List.mem_of_getLast? (getLast?_eq_some_getLastD hne v)
    have hz_ne_a0 : z ≠ a₀ := fun h => hhit z hz_in_γt (by rw [h]; exact List.mem_cons_self)
    have hz_ret : z ∈ retInt G R θ a₀ x u k := by
      rcases mem_insert.1 hz_inc with heq | hret
      · exact absurd heq hz_ne_a0
      · exact hret
    simp only [retInt, mem_biUnion, mem_range, mem_sdiff] at hz_ret
    obtain ⟨k', hk'lt, hfwd_in, hfwd_out⟩ := hz_ret
    simp only [fwdSet, mem_biUnion, mem_range, mem_image] at hfwd_in
    obtain ⟨m, hmT, r, hr, hr_last⟩ := hfwd_in
    have hb' := batAt_bounds hc0 hR1 hθ (by omega : k' < nBat R θ)
    have hs'_le : (batAt R θ k').start ≤ t := batAt_start_mono hc0 hR1 hθ (by omega) hkn
    have hv'_mem_u : vtx x u (batAt R θ k').start ∈ u := by
      unfold vtx; rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
    have hm1 : 1 ≤ m := by
      by_contra hm0
      have h0 : m = 0 := by omega
      subst h0
      obtain ⟨hpf', hlen', -, -, hlast'⟩ := fwdPaths_tail_mem_pfrom G hr
      have hrt0 : r.tail = [vtx x u (batAt R θ k').start] := by
        rcases ht : r.tail with _ | ⟨a, _ | ⟨b, _⟩⟩
        · simp [ht] at hlen'
        · have hh := (Walks.mem_pfrom.1 hpf').1
          simp only [ht, List.head?_cons, Option.some.injEq] at hh; rw [hh]
        · simp [ht] at hlen'
      have hzv' : z = vtx x u (batAt R θ k').start := by
        rw [← hr_last, ← hlast', hrt0]; simp
      exact hhit z hz_in_γt (List.mem_cons_of_mem _ (hzv' ▸ hv'_mem_u))
    -- By Claim 1, the parent `y` of `z` in `r` lies in `retInt ... k ⊆ Inc`.
    have hy_ret : (r.dropLast).getLastD (prd a₀ u (batAt R θ k').start) ∈ retInt G R θ a₀ x u k :=
      parent_mem_retInt G hc0 hR1 hθ hax hk'lt hkn hu hok hm1 hmT hr (hr_last.symm ▸ hfwd_out)
    set y := (r.dropLast).getLastD (prd a₀ u (batAt R θ k').start) with hy_def
    have hy_inc : y ∈ Inc := mem_insert_of_mem hy_ret
    -- Build `η₀ = u ++ γ.tail ∈ rtPre G a₀ x (t + j)`.
    set η₀ := u ++ γ.tail with hη₀_def
    have hη₀_len : η₀.length = t + j + 1 := by simp [η₀, hu_len, hγt_len]; omega
    have hη₀_mem : η₀ ∈ rtPre G a₀ x (t + j) := by
      simp only [rtPre, mem_filter, Walks.mem_pfrom]
      have hη₀_ch : η₀.IsChain G.Adj :=
        isChain_append_of_cons G hu_ch
          (by rw [getLast?_eq_some_getLastD (List.ne_nil_of_length_pos (show u.length > 0 by omega)) x, hu_last])
          (hγ_eq ▸ hγ_ch)
      refine ⟨⟨by rw [List.head?_append_of_ne_nil _ (List.ne_nil_of_length_pos (show u.length > 0 by omega))]; exact hu_head,
          List.nodup_append.2 ⟨hu_nd, hγt_nd, fun a ha b' hb' heq =>
            hhit b' hb' (List.mem_cons_of_mem _ (heq ▸ ha))⟩,
          hη₀_ch⟩, hη₀_len, fun h => by
        rcases List.mem_append.1 h with h1 | h2
        · exact hu_a0 h1
        · exact hhit a₀ h2 List.mem_cons_self⟩
    have hη₀_last : η₀.getLastD x = z := by
      rw [← hγ_last, hγ_eq, getLastD_cons_eq_append hu_last]
    -- Crucially, `y ≠ prd a₀ η₀ (t + j)` by minimality of `j` (for `j ≥ 2`) or `v ∉ Inc` (for `j = 1`)!
    have hy_ne_prd0 : y ≠ prd a₀ η₀ (t + j) := by
      rw [prd_eq_dropLast_getLastD G (by omega) hη₀_mem]
      intro heq
      have hprd_not_inc : η₀.dropLast.getLastD x ∉ Inc := by
        by_cases hj1' : j = 1
        · have hdl : η₀.dropLast = u := by
            rcases h : γ.tail with _ | ⟨c, _ | ⟨_, _⟩⟩
            · simp [h] at hγt_len; omega
            · simp [η₀, h]
            · simp [h] at hγt_len; omega
          rw [hdl, hu_last]; exact hv_not_inc
        · have hqdl : q.dropLast ∈ SCLarge.fwdPaths G p v (j - 1) := by
            simp only [SCLarge.fwdPaths, mem_filter, Walks.mem_pfrom] at hq ⊢
            obtain ⟨⟨hh, hnd, hch⟩, hlen', h1⟩ := hq
            have hqne : q ≠ [] := List.ne_nil_of_length_pos (by omega)
            have hsplit := split_dropLast_getLastD hqne p
            have hdlne : q.dropLast ≠ [] := List.ne_nil_of_length_pos (by simp [hlen'])
            refine ⟨⟨by rw [← hsplit, List.head?_append_of_ne_nil _ hdlne] at hh; exact hh,
                (List.nodup_append.1 (hsplit.symm ▸ hnd)).1,
                (List.isChain_append.1 (hsplit.symm ▸ hch)).1⟩,
              by simp [hlen']; omega,
              by rw [← hsplit, List.getElem?_append_left (by simp [hlen']; omega)] at h1; exact h1⟩
          have hlast_eq : (q.dropLast).getLastD p = η₀.dropLast.getLastD x := by
            have hγt_ne : γ.tail ≠ [] := List.ne_nil_of_length_pos (by omega)
            have hγt_dl_ne : γ.tail.dropLast ≠ [] := List.ne_nil_of_length_pos (by simp [hγt_len]; omega)
            have h1 : η₀.dropLast = u ++ γ.tail.dropLast := by
              rw [hη₀_def, List.dropLast_append_of_ne_nil hγt_ne]
            have h2 : q.dropLast = p :: v :: γ.tail.dropLast := by
              rw [hq_eq, hγ_eq]
              rcases h : γ.tail with _ | ⟨c, r'⟩
              · exact absurd h hγt_ne
              · simp
            rw [h1, h2, getLastD_append_of_ne_nil hγt_dl_ne]
            rcases h : γ.tail.dropLast with _ | ⟨c, r'⟩
            · exact absurd h hγt_dl_ne
            · rw [getLastD_cons_cons, getLastD_cons_cons]
              rw [List.getLastD_eq_getLast?, List.getLastD_eq_getLast?,
                List.getLast?_eq_some_getLast (by simp : c :: r' ≠ [])]; rfl
          intro hinc'
          exact hj_min (j - 1) (by omega) ⟨by omega, by omega, q.dropLast, hqdl, hlast_eq.symm ▸ hinc'⟩
      exact hprd_not_inc (heq ▸ hy_inc)
    -- Reverse `r.tail` to get a simple path `ρ` of length `m` from `z` to `v' ∈ u ⊆ a₀ :: η₀` with second vertex `y`.
    obtain ⟨hr_pf, hr_tlen, -, hr_eq, hr_tlast⟩ := fwdPaths_tail_mem_pfrom G hr
    set ρ := r.tail.reverse with hρ_def
    have hρ_len : ρ.length = m + 1 := by simp [ρ, hr_tlen]
    have hρ_nd : ρ.Nodup := List.nodup_reverse.2 (Walks.mem_pfrom.1 hr_pf).2.1
    have hρ_ch : ρ.IsChain G.Adj :=
      List.isChain_reverse.2 ((Walks.mem_pfrom.1 hr_pf).2.2.imp fun _ _ h => h.symm)
    have hρ_head : ρ.head? = some z := by
      rw [hρ_def, List.head?_reverse,
        getLast?_eq_some_getLastD (List.ne_nil_of_length_pos (show r.tail.length > 0 by omega)),
        hr_tlast, hr_last]
    have hρ_last : ρ.getLast? = some (vtx x u (batAt R θ k').start) := by
      rw [hρ_def, List.getLast?_reverse]; exact (Walks.mem_pfrom.1 hr_pf).1
    have hρ_1 : ρ[1]'(by omega) = y := by
      have hr_len : r.length = m + 2 := (mem_filter.1 hr).2.1
      have h1 : ρ[1]'(by omega) = r.tail[m - 1]'(by omega) := by
        simp [ρ, List.getElem_reverse, hr_tlen]
      have h2 : y = r[m]'(by omega) := by
        have hrdl_len : r.dropLast.length = m + 1 := by simp [hr_len]
        rw [hy_def, List.getLastD_eq_getLast?, List.getLast?_eq_getElem?,
          List.getElem?_eq_getElem (by omega), Option.getD_some,
          List.getElem_dropLast]
        congr 1; omega
      have h3 : r[m]'(by omega) = r.tail[m - 1]'(by omega) := by
        rw [List.getElem_tail]; congr 1; omega
      rw [h1, h2, h3]
    have hρ_eq : ρ = z :: ρ.tail := by
      rcases h : ρ with _ | ⟨a, s⟩
      · simp [h] at hρ_len
      · simp only [h, List.head?_cons, Option.some.injEq] at hρ_head
        rw [hρ_head]; rfl
    have hρt_len : ρ.tail.length = m := by
      have := congrArg List.length hρ_eq; simp only [hρ_len, List.length_cons] at this; omega
    have hρt_nd : ρ.tail.Nodup := by
      rw [hρ_eq] at hρ_nd; exact (List.nodup_cons.1 hρ_nd).2
    have hρt_hit : ∃ w ∈ ρ.tail, w ∈ a₀ :: η₀ := by
      refine ⟨vtx x u (batAt R θ k').start, ?_, List.mem_cons_of_mem _ (List.mem_append_left _ hv'_mem_u)⟩
      rcases h : ρ.tail with _ | ⟨c, s⟩
      · simp [h] at hρt_len; omega
      · rw [hρ_eq, h, List.getLast?_cons_cons] at hρ_last
        exact List.mem_of_getLast? hρ_last
    obtain ⟨A, b, B, hρt_split, hb_mem, hA_disj⟩ := Walks.first_hit (a₀ :: η₀) hρt_hit
    have hA_len : A.length < m := by
      have := congrArg List.length hρt_split; simp [hρt_len] at this; omega
    set η := η₀ ++ A with hη_def
    have hη_len : η.length = t + (j + A.length) + 1 := by simp [η, hη₀_len]; omega
    have hη₀_nd : η₀.Nodup := (Walks.mem_pfrom.1 (mem_filter.1 hη₀_mem).1).2.1
    have hη₀_ch : η₀.IsChain G.Adj := (Walks.mem_pfrom.1 (mem_filter.1 hη₀_mem).1).2.2
    have hη₀_head : η₀.head? = some x := (Walks.mem_pfrom.1 (mem_filter.1 hη₀_mem).1).1
    have hη₀_a0 : a₀ ∉ η₀ := (mem_filter.1 hη₀_mem).2.2
    have hη_mem : η ∈ rtPre G a₀ x (t + (j + A.length)) := by
      simp only [rtPre, mem_filter, Walks.mem_pfrom]
      have hA_nd : A.Nodup := (List.nodup_append.1 (hρt_split ▸ hρt_nd)).1
      have hA_ch : (z :: A).IsChain G.Adj := by
        have h1 : ρ = (z :: A) ++ (b :: B) := by rw [hρ_eq, hρt_split]; simp
        exact (List.isChain_append.1 (h1 ▸ hρ_ch)).1
      have hη_ch : η.IsChain G.Adj :=
        isChain_append_of_cons G hη₀_ch
          (by rw [getLast?_eq_some_getLastD (List.ne_nil_of_length_pos (show η₀.length > 0 by omega)) x, hη₀_last])
          hA_ch
      refine ⟨⟨by rw [List.head?_append_of_ne_nil _ (List.ne_nil_of_length_pos (show η₀.length > 0 by omega))]; exact hη₀_head,
          List.nodup_append.2 ⟨hη₀_nd, hA_nd, fun a ha c hc heq =>
            hA_disj c hc (List.mem_cons_of_mem _ (heq ▸ ha))⟩,
          hη_ch⟩, hη_len, fun h => by
        rcases List.mem_append.1 h with h1 | h2
        · exact hη₀_a0 h1
        · exact hA_disj a₀ h2 List.mem_cons_self⟩
    have hη_adj_b : G.Adj (η.getLastD x) b := by
      have h1 : ρ = (z :: A) ++ (b :: B) := by rw [hρ_eq, hρt_split]; simp
      have hch1 := List.isChain_append.1 (h1 ▸ hρ_ch)
      have hlast_eq : (z :: A).getLastD z = η.getLastD x :=
        getLastD_cons_eq_append hη₀_last
      rw [← hlast_eq]
      exact hch1.2.2 _ (getLast?_eq_some_getLastD (List.cons_ne_nil _ _) z) b rfl
    have hb_ne_prd : b ≠ prd a₀ η (t + (j + A.length)) := by
      by_cases hA_nil : A = []
      · have hb_eq_y : b = y := by
          have h1 : ρ = z :: b :: B := by rw [hρ_eq, hρt_split, hA_nil]; simp
          rw [← hρ_1]; simp [h1]
        have hlen0 : A.length = 0 := by simp [hA_nil]
        rw [hlen0, Nat.add_zero, show η = η₀ by simp [η, hA_nil], hb_eq_y]
        exact hy_ne_prd0
      · have hApos : 1 ≤ A.length := List.length_pos_iff.2 hA_nil
        have hpos : 1 ≤ t + (j + A.length) := by omega
        rw [prd_eq_dropLast_getLastD G hpos hη_mem]
        have hdl_in : η.dropLast.getLastD x ∈ z :: A := by
          have h1 : η.dropLast.getLastD x = η[t + j + A.length - 1]'(by omega) := by
            rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?,
              List.getElem?_eq_getElem (by simp [hη_len]; omega), Option.getD_some,
              List.getElem_dropLast]
            congr 1; simp [hη_len]; omega
          rw [h1]
          by_cases hA1 : A.length = 1
          · have hget : η[t + j + A.length - 1]'(by omega) = η₀[t + j]'(by omega) := by
              rw [show η[t + j + A.length - 1]'(by omega) = η[t + j]'(by omega) by congr 1; omega]
              simp [η, List.getElem_append_left (show t + j < η₀.length by omega)]
            have hη0t : η₀[t + j]'(by omega) = z := by
              rw [← hη₀_last, List.getLastD_eq_getLast?, List.getLast?_eq_getElem?,
                List.getElem?_eq_getElem (by omega), Option.getD_some]
              congr 1; omega
            rw [hget, hη0t]; simp
          · have hge : η₀.length ≤ t + j + A.length - 1 := by omega
            have hget : η[t + j + A.length - 1]'(by omega) = A[A.length - 2]'(by omega) := by
              simp only [η, List.getElem_append_right hge, hη₀_len]
              congr 1; omega
            rw [hget]
            exact List.mem_cons_of_mem _ (List.getElem_mem _)
        have h1 : ρ = (z :: A) ++ (b :: B) := by rw [hρ_eq, hρt_split]; simp
        have hnd1 := List.nodup_append.1 (h1 ▸ hρ_nd)
        exact (hnd1.2.2 _ hdl_in b List.mem_cons_self).symm
    have hb_forb : b = a₀ ∨ b ∈ η := by
      rcases List.mem_cons.1 hb_mem with rfl | hbη
      · exact Or.inl rfl
      · exact Or.inr (List.mem_append_left _ hbη)
    have huη : u <+: η := (List.prefix_append _ _).trans (List.prefix_append _ _)
    exact card_rtPre_ext_le_pred_of_forb G hd hdeg hax (j := j + A.length) (M := 6 * R + 2)
      (by omega) hu hη_mem huη hη_adj_b hb_ne_prd hb_forb

end geom

/-! ## Section 5: Per-checkpoint bound and assembly of [J2] -/

set_option maxHeartbeats 600000 in
open Classical in
lemma checkpoint_fail_le {d : ℕ} (hd : 2 ≤ d)
    {C4 : ℝ} {h0_P4 : ℕ} (hC4 : 0 ≤ C4)
    {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v ≤ d + 1)
    (hP4b : ∀ W : V → ℝ, (∀ z, 0 ≤ W z) → ∀ (j : ℕ) (x : V),
      ∑ y, Walks.greenLen G d j x y * SCCutsPre.Vc G d W y ≤
        C4 * (1 + (j : ℝ)) ^ 5 * SCCutsPre.Vc G d W x)
    (hP4c : ∀ (x : V) (h : ℕ), h0_P4 ≤ h → SCCutsPre.V0c G d x ≤ ((d : ℝ)⁻¹) ^ h →
      SCCutsPre.FullBall G d x (h / 5))
    (hP6a : ∀ (O : Finset V) (a x : V) (J j : ℕ), G.Adj a x → 1 ≤ j →
      ∑ l ∈ SCCutsPre.survivors G O a x j,
          ((d : ℝ)⁻¹) ^ j * SCCutsPre.bDart G d O (l.dropLast.getLastD x) (l.getLastD x) J ≤
        SCCutsPre.bPlus G d O a x (J + j))
    {lamLo Cb c0 : ℝ} (hlo : 0 < lamLo) (hCb : 0 ≤ Cb) (hc0 : 0 < c0) (hc0s : c0 ≤ 1 / 6000)
    {K : ℕ} {lam : V → ℝ} {O : Finset V} {W : V → ℝ} {a₀ x : V}
    (hrow : RowOK G d lamLo Cb lam O W a₀ x)
    (hR2 : 2 ≤ Rsc G d c0 W x) (hRh0 : h0_P4 ≤ Rsc G d c0 W x)
    {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K (Rsc G d c0 W x))
    {k : ℕ} (hkn : k ≤ nBat (Rsc G d c0 W x) θ) :
    ∑ u ∈ rtPre G a₀ x (batAt (Rsc G d c0 W x) θ k).start,
      ((d : ℝ)⁻¹) ^ (batAt (Rsc G d c0 W x) θ k).start *
        (if okBef G d c0 W O (Rsc G d c0 W x) θ a₀ x u k ∧
            ¬ chkAt G d c0 W O (Rsc G d c0 W x) θ a₀ x u k then 1 else 0) ≤
      (C4 * (1 + (Bc c0 K : ℝ)) ^ 5 + Cb * (43 + (Bc c0 K : ℝ)) ^ 6 +
        Cb * (d : ℝ) ^ 2 * (9 + (Bc c0 K : ℝ)) ^ 6) *
        SCCutsPre.Vc G d W x ^ ((4 : ℝ) / 5) := by
  classical
  set R := Rsc G d c0 W x with hR_def
  set t := (batAt R θ k).start with ht_def
  set Vx := SCCutsPre.Vc G d W x with hVx_def
  have hR1 : 1 ≤ R := by omega
  have hd0 : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 1 ≤ d)
  have hVpos : 0 < Vx := (Vc_pos_le_one G hd hdeg hrow.W_nn x).1
  have hVup : Vx ≤ (d : ℝ) ^ (-(R : ℝ) / c0) := scale_upper_Rsc G hd hdeg hc0 hrow.W_nn x hR2
  have hV45 : Vx ≤ (d : ℝ) ^ (-(R : ℝ) / (5 * c0)) * Vx ^ ((4 : ℝ) / 5) :=
    Vc_le_rpow_four_fifths hd hc0 hVpos hVup
  have ht_le : t ≤ Bc c0 K * R :=
    (batAt_start_le_totLen hc0 hR1 hθ hkn).trans (totLen_le_Bc_mul_R hc0 hθ)
  have hRd : (R : ℝ) ≤ (d : ℝ) ^ R := nat_le_pow_self hd R
  have h1d : (1 : ℝ) ≤ (d : ℝ) ^ R := one_le_pow₀ hd1
  -- Split failure into three parts: (1a) `V` too large, (1b) `b` too large, (2) `chkJ1 ∧ ¬ chkFwd`.
  let P1a : List V → Prop := fun u =>
    ¬ (SCCutsPre.Vc G d W (vtx x u t) ≤ (d : ℝ) ^ (-(3 * Hc c0 * (R : ℝ) / 2)))
  let P1b : List V → Prop := fun u =>
    okBef G d c0 W O R θ a₀ x u k ∧
    ¬ ((if decide (t = 0) then SCCutsPre.bPlus G d O (prd a₀ u t) (vtx x u t) (jHor d R)
        else SCCutsPre.bDart G d O (prd a₀ u t) (vtx x u t) (jHor d R)) ≤
      ((d : ℝ)⁻¹) ^ (1000 * R))
  let P2 : List V → Prop := fun u =>
    okBef G d c0 W O R θ a₀ x u k ∧
    chkJ1 G d c0 W O R (decide (t = 0)) (prd a₀ u t) (vtx x u t) ∧
    ¬ chkFwd G d O (insert a₀ (retInt G R θ a₀ x u k)) (prd a₀ u t) (vtx x u t) (3 * R)
  have hsplit : ∑ u ∈ rtPre G a₀ x t, ((d : ℝ)⁻¹) ^ t *
        (if okBef G d c0 W O R θ a₀ x u k ∧ ¬ chkAt G d c0 W O R θ a₀ x u k then 1 else 0) ≤
      (∑ u ∈ rtPre G a₀ x t, ((d : ℝ)⁻¹) ^ t * (if P1a u then 1 else 0)) +
      (∑ u ∈ rtPre G a₀ x t, ((d : ℝ)⁻¹) ^ t * (if P1b u then 1 else 0)) +
      (∑ u ∈ rtPre G a₀ x t, ((d : ℝ)⁻¹) ^ t * (if P2 u then 1 else 0)) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun u hu => ?_
    rw [← mul_add, ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    by_cases hfail : okBef G d c0 W O R θ a₀ x u k ∧ ¬ chkAt G d c0 W O R θ a₀ x u k
    · rw [if_pos hfail]
      have hpre := (okBef_chkPre_and_survivor G hc0 hR1 hθ hrow.dart hkn hu hfail.1).1
      by_cases hj1 : chkJ1 G d c0 W O R (decide (t = 0)) (prd a₀ u t) (vtx x u t)
      · have hnfwd : ¬ chkFwd G d O (insert a₀ (retInt G R θ a₀ x u k)) (prd a₀ u t) (vtx x u t) (3 * R) :=
          fun hf => hfail.2 ⟨hpre, hj1, hf⟩
        have hp2 : P2 u := ⟨hfail.1, hj1, hnfwd⟩
        rw [if_pos hp2]; split_ifs <;> norm_num
      · unfold chkJ1 at hj1
        by_cases ha : SCCutsPre.Vc G d W (vtx x u t) ≤ (d : ℝ) ^ (-(3 * Hc c0 * (R : ℝ) / 2))
        · have hb : P1b u := ⟨hfail.1, fun hb' => hj1 ⟨ha, hb'⟩⟩
          rw [if_pos hb]; split_ifs <;> norm_num
        · rw [if_pos ha]; split_ifs <;> norm_num
    · rw [if_neg hfail]; split_ifs <;> norm_num
  -- Part (1a): Markov + (P4b)
  have h1a : ∑ u ∈ rtPre G a₀ x t, ((d : ℝ)⁻¹) ^ t * (if P1a u then 1 else 0) ≤
      C4 * (1 + (Bc c0 K : ℝ)) ^ 5 * Vx ^ ((4 : ℝ) / 5) := by
    let E : ℝ := 3 * Hc c0 * (R : ℝ) / 2
    have hEpos : 0 < (d : ℝ) ^ E := Real.rpow_pos_of_pos hd0 E
    have hmarkov : ∀ u ∈ rtPre G a₀ x t,
        ((d : ℝ)⁻¹) ^ t * (if P1a u then 1 else 0) ≤
        (d : ℝ) ^ E * (((d : ℝ)⁻¹) ^ t * SCCutsPre.Vc G d W (u.getLastD x)) := by
      intro u hu
      have hVu : 0 ≤ SCCutsPre.Vc G d W (u.getLastD x) :=
        (Vc_pos_le_one G hd hdeg hrow.W_nn _).1.le
      have hpt : (if P1a u then (1 : ℝ) else 0) ≤ (d : ℝ) ^ E * SCCutsPre.Vc G d W (u.getLastD x) := by
        by_cases h : P1a u
        · rw [if_pos h]
          have hgt : (d : ℝ) ^ (-E) < SCCutsPre.Vc G d W (u.getLastD x) := by
            rw [← vtx_eq_getLastD G hu]; exact lt_of_not_ge h
          have hmul := mul_le_mul_of_nonneg_left hgt.le hEpos.le
          rwa [← Real.rpow_add hd0, add_neg_cancel, Real.rpow_zero] at hmul
        · rw [if_neg h]; exact mul_nonneg hEpos.le hVu
      calc ((d : ℝ)⁻¹) ^ t * (if P1a u then 1 else 0)
          ≤ ((d : ℝ)⁻¹) ^ t * ((d : ℝ) ^ E * SCCutsPre.Vc G d W (u.getLastD x)) :=
            mul_le_mul_of_nonneg_left hpt (by positivity)
        _ = (d : ℝ) ^ E * (((d : ℝ)⁻¹) ^ t * SCCutsPre.Vc G d W (u.getLastD x)) := by ring
    have hsub : rtPre G a₀ x t ⊆ (Walks.pfrom G x).filter (fun u => u.length = t + 1) := by
      intro u hu; simp only [rtPre, mem_filter] at hu ⊢; exact ⟨hu.1, hu.2.1⟩
    have hsum1 : ∑ u ∈ rtPre G a₀ x t, ((d : ℝ)⁻¹) ^ t * (if P1a u then 1 else 0) ≤
        (d : ℝ) ^ E * (C4 * (1 + (t : ℝ)) ^ 5 * Vx) := by
      calc ∑ u ∈ rtPre G a₀ x t, ((d : ℝ)⁻¹) ^ t * (if P1a u then 1 else 0)
          ≤ ∑ u ∈ rtPre G a₀ x t,
              (d : ℝ) ^ E * (((d : ℝ)⁻¹) ^ t * SCCutsPre.Vc G d W (u.getLastD x)) :=
            Finset.sum_le_sum hmarkov
        _ = (d : ℝ) ^ E * ∑ u ∈ rtPre G a₀ x t,
              ((d : ℝ)⁻¹) ^ t * SCCutsPre.Vc G d W (u.getLastD x) := (Finset.mul_sum _ _ _).symm
        _ ≤ (d : ℝ) ^ E * ∑ u ∈ (Walks.pfrom G x).filter (fun u => u.length = t + 1),
              ((d : ℝ)⁻¹) ^ t * SCCutsPre.Vc G d W (u.getLastD x) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hsub fun u _ _ =>
              mul_nonneg (by positivity) (Vc_pos_le_one G hd hdeg hrow.W_nn _).1.le) hEpos.le
        _ = (d : ℝ) ^ E * ∑ y, Walks.greenLen G d t x y * SCCutsPre.Vc G d W y := by
            rw [sum_pfrom_len_eq_greenLen]
        _ ≤ (d : ℝ) ^ E * (C4 * (1 + (t : ℝ)) ^ 5 * Vx) :=
            mul_le_mul_of_nonneg_left (hP4b W hrow.W_nn t x) hEpos.le
    have ht_bd : 1 + (t : ℝ) ≤ (1 + (Bc c0 K : ℝ)) * (d : ℝ) ^ R := by
      have ht_r : (t : ℝ) ≤ (Bc c0 K : ℝ) * (R : ℝ) := by exact_mod_cast ht_le
      have h1 : (Bc c0 K : ℝ) * (R : ℝ) ≤ (Bc c0 K : ℝ) * (d : ℝ) ^ R :=
        mul_le_mul_of_nonneg_left hRd (Nat.cast_nonneg _)
      linarith
    have hpow5 : (1 + (t : ℝ)) ^ 5 ≤ (1 + (Bc c0 K : ℝ)) ^ 5 * (d : ℝ) ^ ((5 * R : ℝ)) := by
      calc (1 + (t : ℝ)) ^ 5
          ≤ ((1 + (Bc c0 K : ℝ)) * (d : ℝ) ^ R) ^ 5 := pow_le_pow_left₀ (by positivity) ht_bd 5
        _ = (1 + (Bc c0 K : ℝ)) ^ 5 * ((d : ℝ) ^ R) ^ 5 := mul_pow _ _ _
        _ = (1 + (Bc c0 K : ℝ)) ^ 5 * (d : ℝ) ^ ((5 * R : ℝ)) := by
            rw [← pow_mul (d : ℝ) R 5, ← Real.rpow_natCast (d : ℝ) (R * 5),
              show ((R * 5 : ℕ) : ℝ) = 5 * (R : ℝ) by push_cast; ring]
    have hexp : (d : ℝ) ^ E * (d : ℝ) ^ ((5 * R : ℝ)) * (d : ℝ) ^ (-(R : ℝ) / (5 * c0)) ≤ 1 := by
      rw [← Real.rpow_add hd0, ← Real.rpow_add hd0]
      refine Real.rpow_le_one_of_one_le_of_nonpos hd1 ?_
      have hc0inv : (6000 : ℝ) ≤ c0⁻¹ := (le_inv_comm₀ (by norm_num) hc0).2 (by linarith)
      have heq : E + 5 * (R : ℝ) + -(R : ℝ) / (5 * c0) = (5 - c0⁻¹ / 20) * (R : ℝ) := by
        dsimp [E]; unfold Hc; field_simp; ring
      rw [heq]
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg R)
    calc ∑ u ∈ rtPre G a₀ x t, ((d : ℝ)⁻¹) ^ t * (if P1a u then 1 else 0)
        ≤ (d : ℝ) ^ E * (C4 * (1 + (t : ℝ)) ^ 5 * Vx) := hsum1
      _ ≤ (d : ℝ) ^ E * (C4 * ((1 + (Bc c0 K : ℝ)) ^ 5 * (d : ℝ) ^ ((5 * R : ℝ))) *
            ((d : ℝ) ^ (-(R : ℝ) / (5 * c0)) * Vx ^ ((4 : ℝ) / 5))) := by
          gcongr
      _ = C4 * (1 + (Bc c0 K : ℝ)) ^ 5 *
            ((d : ℝ) ^ E * (d : ℝ) ^ ((5 * R : ℝ)) * (d : ℝ) ^ (-(R : ℝ) / (5 * c0))) *
            Vx ^ ((4 : ℝ) / 5) := by ring
      _ ≤ C4 * (1 + (Bc c0 K : ℝ)) ^ 5 * 1 * Vx ^ ((4 : ℝ) / 5) := by
          gcongr
      _ = C4 * (1 + (Bc c0 K : ℝ)) ^ 5 * Vx ^ ((4 : ℝ) / 5) := by ring
  -- Part (1b): Markov + (P6a) + `RowOK.bplus`
  have h1b : ∑ u ∈ rtPre G a₀ x t, ((d : ℝ)⁻¹) ^ t * (if P1b u then 1 else 0) ≤
      Cb * (43 + (Bc c0 K : ℝ)) ^ 6 * Vx ^ ((4 : ℝ) / 5) := by
    have hsum1b : ∑ u ∈ rtPre G a₀ x t, ((d : ℝ)⁻¹) ^ t * (if P1b u then 1 else 0) ≤
        (d : ℝ) ^ (1000 * R) * SCCutsPre.bPlus G d O a₀ x (jHor d R + t) := by
      by_cases ht0 : t = 0
      · have hrt0 : rtPre G a₀ x t = {[x]} := by rw [ht0]; exact rtPre_zero G hrow.dart
        have hpow0 : ((d : ℝ)⁻¹) ^ t = 1 := by rw [ht0, pow_zero]
        have hadd0 : jHor d R + t = jHor d R := by omega
        rw [hrt0, Finset.sum_singleton, hpow0, one_mul, hadd0]
        by_cases h : P1b [x]
        · rw [if_pos h]
          have hgt : ((d : ℝ)⁻¹) ^ (1000 * R) < SCCutsPre.bPlus G d O a₀ x (jHor d R) := by
            have h2 := h.2
            simp only [ht0, decide_true, ↓reduceIte, prd, vtx, List.getD_cons_zero] at h2
            exact lt_of_not_ge h2
          have hmul := mul_le_mul_of_nonneg_left hgt.le (pow_nonneg hd0.le (1000 * R))
          have hinv : (d : ℝ) ^ (1000 * R) * ((d : ℝ)⁻¹) ^ (1000 * R) = 1 := by
            rw [← mul_pow, mul_inv_cancel₀ hd0.ne', one_pow]
          rwa [hinv] at hmul
        · rw [if_neg h]
          exact mul_nonneg (pow_nonneg hd0.le _) (bPlus_nonneg G hd hdeg O hrow.dart _)
      · have ht1 : 1 ≤ t := by omega
        have hmarkov : ∀ u ∈ rtPre G a₀ x t,
            ((d : ℝ)⁻¹) ^ t * (if P1b u then 1 else 0) ≤
            (d : ℝ) ^ (1000 * R) * (if u ∈ SCCutsPre.survivors G O a₀ x t then
              ((d : ℝ)⁻¹) ^ t *
                SCCutsPre.bDart G d O (u.dropLast.getLastD x) (u.getLastD x) (jHor d R) else 0) := by
          intro u hu
          by_cases h : P1b u
          · rw [if_pos h]
            have hsurv := (okBef_chkPre_and_survivor G hc0 hR1 hθ hrow.dart hkn hu h.1).2
            rw [if_pos hsurv, ← mul_assoc, mul_comm ((d : ℝ) ^ (1000 * R)), mul_assoc]
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have hgt : ((d : ℝ)⁻¹) ^ (1000 * R) <
                SCCutsPre.bDart G d O (u.dropLast.getLastD x) (u.getLastD x) (jHor d R) := by
              have h2 := h.2
              simp only [ht0, decide_false, Bool.false_eq_true, ↓reduceIte] at h2
              rw [prd_eq_dropLast_getLastD G ht1 hu, vtx_eq_getLastD G hu] at h2
              exact lt_of_not_ge h2
            have hmul := mul_le_mul_of_nonneg_left hgt.le (pow_nonneg hd0.le (1000 * R))
            have hinv : (d : ℝ) ^ (1000 * R) * ((d : ℝ)⁻¹) ^ (1000 * R) = 1 := by
              rw [← mul_pow, mul_inv_cancel₀ hd0.ne', one_pow]
            rwa [hinv] at hmul
          · rw [if_neg h, mul_zero]
            refine mul_nonneg (pow_nonneg hd0.le _) ?_
            split_ifs with hs
            · refine mul_nonneg (by positivity) ?_
              have hadj := prd_adj_vtx G hrow.dart hu
              rw [prd_eq_dropLast_getLastD G ht1 hu, vtx_eq_getLastD G hu] at hadj
              exact bDart_nonneg G hd hdeg O hadj _
            · exact le_rfl
        have hsurv_sub : SCCutsPre.survivors G O a₀ x t ⊆ rtPre G a₀ x t := by
          intro u hu; simp only [SCCutsPre.survivors, rtPre, mem_filter] at hu ⊢
          exact ⟨hu.1, hu.2.1, hu.2.2.1⟩
        calc ∑ u ∈ rtPre G a₀ x t, ((d : ℝ)⁻¹) ^ t * (if P1b u then 1 else 0)
            ≤ ∑ u ∈ rtPre G a₀ x t, (d : ℝ) ^ (1000 * R) *
                (if u ∈ SCCutsPre.survivors G O a₀ x t then
                  ((d : ℝ)⁻¹) ^ t *
                    SCCutsPre.bDart G d O (u.dropLast.getLastD x) (u.getLastD x) (jHor d R)
                else 0) := Finset.sum_le_sum hmarkov
          _ = (d : ℝ) ^ (1000 * R) * ∑ u ∈ (rtPre G a₀ x t).filter (· ∈ SCCutsPre.survivors G O a₀ x t),
                ((d : ℝ)⁻¹) ^ t *
                  SCCutsPre.bDart G d O (u.dropLast.getLastD x) (u.getLastD x) (jHor d R) := by
              rw [← Finset.mul_sum, Finset.sum_filter]
          _ = (d : ℝ) ^ (1000 * R) * ∑ u ∈ SCCutsPre.survivors G O a₀ x t,
                ((d : ℝ)⁻¹) ^ t *
                  SCCutsPre.bDart G d O (u.dropLast.getLastD x) (u.getLastD x) (jHor d R) := by
              rw [Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 hsurv_sub]
          _ ≤ (d : ℝ) ^ (1000 * R) * SCCutsPre.bPlus G d O a₀ x (jHor d R + t) :=
              mul_le_mul_of_nonneg_left (hP6a O a₀ x (jHor d R) t hrow.dart ht1) (pow_nonneg hd0.le _)
    have hJt_bd : 1 + ((jHor d R + t : ℕ) : ℝ) ≤ (43 + (Bc c0 K : ℝ)) * (d : ℝ) ^ R := by
      have hj := jHor_le hd hR1
      have ht_r : (t : ℝ) ≤ (Bc c0 K : ℝ) * (R : ℝ) := by exact_mod_cast ht_le
      have h1 : (Bc c0 K : ℝ) * (R : ℝ) ≤ (Bc c0 K : ℝ) * (d : ℝ) ^ R :=
        mul_le_mul_of_nonneg_left hRd (Nat.cast_nonneg _)
      push_cast; linarith
    have hpow6 : (1 + ((jHor d R + t : ℕ) : ℝ)) ^ 6 ≤
        (43 + (Bc c0 K : ℝ)) ^ 6 * (d : ℝ) ^ ((6 * R : ℝ)) := by
      calc (1 + ((jHor d R + t : ℕ) : ℝ)) ^ 6
          ≤ ((43 + (Bc c0 K : ℝ)) * (d : ℝ) ^ R) ^ 6 := pow_le_pow_left₀ (by positivity) hJt_bd 6
        _ = (43 + (Bc c0 K : ℝ)) ^ 6 * ((d : ℝ) ^ R) ^ 6 := mul_pow _ _ _
        _ = (43 + (Bc c0 K : ℝ)) ^ 6 * (d : ℝ) ^ ((6 * R : ℝ)) := by
            rw [← pow_mul (d : ℝ) R 6, ← Real.rpow_natCast (d : ℝ) (R * 6),
              show ((R * 6 : ℕ) : ℝ) = 6 * (R : ℝ) by push_cast; ring]
    have hexp : (d : ℝ) ^ (1000 * R) * (d : ℝ) ^ ((6 * R : ℝ)) *
        (d : ℝ) ^ (-(R : ℝ) / (5 * c0)) ≤ 1 := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hd0, ← Real.rpow_add hd0]
      refine Real.rpow_le_one_of_one_le_of_nonpos hd1 ?_
      have hc0inv : (6000 : ℝ) ≤ c0⁻¹ := (le_inv_comm₀ (by norm_num) hc0).2 (by linarith)
      have heq : ((1000 * R : ℕ) : ℝ) + 6 * (R : ℝ) + -(R : ℝ) / (5 * c0) =
          (1006 - c0⁻¹ / 5) * (R : ℝ) := by push_cast; field_simp; ring
      rw [heq]
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg R)
    calc ∑ u ∈ rtPre G a₀ x t, ((d : ℝ)⁻¹) ^ t * (if P1b u then 1 else 0)
        ≤ (d : ℝ) ^ (1000 * R) * SCCutsPre.bPlus G d O a₀ x (jHor d R + t) := hsum1b
      _ ≤ (d : ℝ) ^ (1000 * R) * (Cb * (1 + ((jHor d R + t : ℕ) : ℝ)) ^ 6 * Vx) :=
          mul_le_mul_of_nonneg_left (hrow.bplus (jHor d R + t)) (pow_nonneg hd0.le _)
      _ ≤ (d : ℝ) ^ (1000 * R) * (Cb * ((43 + (Bc c0 K : ℝ)) ^ 6 * (d : ℝ) ^ ((6 * R : ℝ))) *
            ((d : ℝ) ^ (-(R : ℝ) / (5 * c0)) * Vx ^ ((4 : ℝ) / 5))) := by gcongr
      _ = Cb * (43 + (Bc c0 K : ℝ)) ^ 6 *
            ((d : ℝ) ^ (1000 * R) * (d : ℝ) ^ ((6 * R : ℝ)) * (d : ℝ) ^ (-(R : ℝ) / (5 * c0))) *
            Vx ^ ((4 : ℝ) / 5) := by ring
      _ ≤ Cb * (43 + (Bc c0 K : ℝ)) ^ 6 * 1 * Vx ^ ((4 : ℝ) / 5) := by gcongr
      _ = Cb * (43 + (Bc c0 K : ℝ)) ^ 6 * Vx ^ ((4 : ℝ) / 5) := by ring
  -- Part (2): `not_chkFwd_implies_card_ext_le` + `bad_rtPre_mass_le_bPlus` + `RowOK.bplus`
  have h2 : ∑ u ∈ rtPre G a₀ x t, ((d : ℝ)⁻¹) ^ t * (if P2 u then 1 else 0) ≤
      Cb * (d : ℝ) ^ 2 * (9 + (Bc c0 K : ℝ)) ^ 6 * Vx ^ ((4 : ℝ) / 5) := by
    let S := (rtPre G a₀ x t).filter P2
    have hsum_eq : ∑ u ∈ rtPre G a₀ x t, ((d : ℝ)⁻¹) ^ t * (if P2 u then 1 else 0) =
        (S.card : ℝ) * ((d : ℝ)⁻¹) ^ t := by
      calc ∑ u ∈ rtPre G a₀ x t, ((d : ℝ)⁻¹) ^ t * (if P2 u then 1 else 0)
          = ∑ u ∈ rtPre G a₀ x t, (if P2 u then ((d : ℝ)⁻¹) ^ t else 0) :=
            Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring
        _ = ∑ _u ∈ S, ((d : ℝ)⁻¹) ^ t := (Finset.sum_filter _ _).symm
        _ = (S.card : ℝ) * ((d : ℝ)⁻¹) ^ t := by simp
    rw [hsum_eq]
    have hbad : ∀ u ∈ S,
        ((rtPre G a₀ x (t + (6 * R + 2))).filter (fun w => u <+: w)).card ≤ d ^ (6 * R + 2) - 1 := by
      intro u hu
      obtain ⟨hrt, hok, hj1, hnfwd⟩ := mem_filter.1 hu
      exact not_chkFwd_implies_card_ext_le G hd hdeg hP4c hc0 hc0s hR2 hRh0 hθ hrow.W_nn hrow.dart
        hkn hrt hok hj1 hnfwd
    have hmass := bad_rtPre_mass_le_bPlus G hd hdeg O hrow.dart t (6 * R + 2) S
      (Finset.filter_subset _ _) hbad
    have harg_bd : 1 + ((t + (6 * R + 2) : ℕ) : ℝ) ≤ (9 + (Bc c0 K : ℝ)) * (d : ℝ) ^ R := by
      have ht_r : (t : ℝ) ≤ (Bc c0 K : ℝ) * (R : ℝ) := by exact_mod_cast ht_le
      have h1 : (Bc c0 K : ℝ) * (R : ℝ) ≤ (Bc c0 K : ℝ) * (d : ℝ) ^ R :=
        mul_le_mul_of_nonneg_left hRd (Nat.cast_nonneg _)
      push_cast; linarith
    have hpow6 : (1 + ((t + (6 * R + 2) : ℕ) : ℝ)) ^ 6 ≤
        (9 + (Bc c0 K : ℝ)) ^ 6 * (d : ℝ) ^ ((6 * R : ℝ)) := by
      calc (1 + ((t + (6 * R + 2) : ℕ) : ℝ)) ^ 6
          ≤ ((9 + (Bc c0 K : ℝ)) * (d : ℝ) ^ R) ^ 6 := pow_le_pow_left₀ (by positivity) harg_bd 6
        _ = (9 + (Bc c0 K : ℝ)) ^ 6 * ((d : ℝ) ^ R) ^ 6 := mul_pow _ _ _
        _ = (9 + (Bc c0 K : ℝ)) ^ 6 * (d : ℝ) ^ ((6 * R : ℝ)) := by
            rw [← pow_mul (d : ℝ) R 6, ← Real.rpow_natCast (d : ℝ) (R * 6),
              show ((R * 6 : ℕ) : ℝ) = 6 * (R : ℝ) by push_cast; ring]
    have hexp : (d : ℝ) ^ (6 * R) * (d : ℝ) ^ ((6 * R : ℝ)) *
        (d : ℝ) ^ (-(R : ℝ) / (5 * c0)) ≤ 1 := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hd0, ← Real.rpow_add hd0]
      refine Real.rpow_le_one_of_one_le_of_nonpos hd1 ?_
      have hc0inv : (6000 : ℝ) ≤ c0⁻¹ := (le_inv_comm₀ (by norm_num) hc0).2 (by linarith)
      have heq : ((6 * R : ℕ) : ℝ) + 6 * (R : ℝ) + -(R : ℝ) / (5 * c0) =
          (12 - c0⁻¹ / 5) * (R : ℝ) := by push_cast; field_simp; ring
      rw [heq]
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg R)
    calc (S.card : ℝ) * ((d : ℝ)⁻¹) ^ t
        ≤ (d : ℝ) ^ (6 * R + 2) * SCCutsPre.bPlus G d O a₀ x (t + (6 * R + 2)) := hmass
      _ ≤ (d : ℝ) ^ (6 * R + 2) * (Cb * (1 + ((t + (6 * R + 2) : ℕ) : ℝ)) ^ 6 * Vx) :=
          mul_le_mul_of_nonneg_left (hrow.bplus (t + (6 * R + 2))) (pow_nonneg hd0.le _)
      _ = (d : ℝ) ^ 2 * (d : ℝ) ^ (6 * R) * (Cb * (1 + ((t + (6 * R + 2) : ℕ) : ℝ)) ^ 6 * Vx) := by
          rw [pow_add]; ring
      _ ≤ (d : ℝ) ^ 2 * (d : ℝ) ^ (6 * R) *
            (Cb * ((9 + (Bc c0 K : ℝ)) ^ 6 * (d : ℝ) ^ ((6 * R : ℝ))) *
              ((d : ℝ) ^ (-(R : ℝ) / (5 * c0)) * Vx ^ ((4 : ℝ) / 5))) := by gcongr
      _ = Cb * (d : ℝ) ^ 2 * (9 + (Bc c0 K : ℝ)) ^ 6 *
            ((d : ℝ) ^ (6 * R) * (d : ℝ) ^ ((6 * R : ℝ)) * (d : ℝ) ^ (-(R : ℝ) / (5 * c0))) *
            Vx ^ ((4 : ℝ) / 5) := by ring
      _ ≤ Cb * (d : ℝ) ^ 2 * (9 + (Bc c0 K : ℝ)) ^ 6 * 1 * Vx ^ ((4 : ℝ) / 5) := by gcongr
      _ = Cb * (d : ℝ) ^ 2 * (9 + (Bc c0 K : ℝ)) ^ 6 * Vx ^ ((4 : ℝ) / 5) := by ring
  have ht := hsplit.trans (add_le_add (add_le_add h1a h1b) h2)
  rw [← add_mul, ← add_mul] at ht
  exact ht

lemma failMass_triv_le {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d : ℕ} (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1)
    {c0 : ℝ} (hc0 : 0 < c0) {K R : ℕ} (hR : 1 ≤ R) {W : V → ℝ} {O : Finset V}
    {a₀ x : V} (hax : G.Adj a₀ x) {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R) :
    failMass G d c0 W O R θ a₀ x ≤ (K * nbMax c0 + 1 : ℝ) := by
  classical
  rw [failMass_eq_sum]
  have hd0 : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hterm : ∀ k ∈ range (nBat R θ + 1),
      ∑ u ∈ rtPre G a₀ x (batAt R θ k).start,
        ((d : ℝ)⁻¹) ^ (batAt R θ k).start *
          (if okBef G d c0 W O R θ a₀ x u k ∧ ¬ chkAt G d c0 W O R θ a₀ x u k then 1 else 0) ≤ 1 := by
    intro k _
    set t := (batAt R θ k).start
    calc ∑ u ∈ rtPre G a₀ x t, ((d : ℝ)⁻¹) ^ t *
          (if okBef G d c0 W O R θ a₀ x u k ∧ ¬ chkAt G d c0 W O R θ a₀ x u k then 1 else 0)
        ≤ ∑ _u ∈ rtPre G a₀ x t, ((d : ℝ)⁻¹) ^ t := by
          refine Finset.sum_le_sum fun u _ => ?_
          split_ifs
          · simp
          · rw [mul_zero]; positivity
      _ = ((rtPre G a₀ x t).card : ℝ) * ((d : ℝ)⁻¹) ^ t := by simp
      _ ≤ (d : ℝ) ^ t * ((d : ℝ)⁻¹) ^ t := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact_mod_cast card_rtPre_le G hdeg hax t
      _ = 1 := by rw [← mul_pow, mul_inv_cancel₀ hd0.ne', one_pow]
  calc ∑ k ∈ range (nBat R θ + 1), ∑ u ∈ rtPre G a₀ x (batAt R θ k).start, _
      ≤ ∑ _k ∈ range (nBat R θ + 1), (1 : ℝ) := Finset.sum_le_sum hterm
    _ = ((nBat R θ + 1 : ℕ) : ℝ) := by simp
    _ ≤ (K * nbMax c0 + 1 : ℝ) := by
        have hnb := nBat_le hc0 hR hθ
        exact_mod_cast (by omega : nBat R θ + 1 ≤ K * nbMax c0 + 1)

lemma avgPar_le_of_forall {c0 : ℝ} {K R : ℕ} {F : RPar K (nbMax c0) → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hF : ∀ θ ∈ parSet c0 K R, F θ ≤ M) : avgPar c0 K R F ≤ M := by
  unfold avgPar
  by_cases hem : (parSet c0 K R).card = 0
  · rw [hem]; simp [hM]
  · have hpos : (0 : ℝ) < ((parSet c0 K R).card : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero hem)
    calc ((parSet c0 K R).card : ℝ)⁻¹ * ∑ θ ∈ parSet c0 K R, F θ
        ≤ ((parSet c0 K R).card : ℝ)⁻¹ * ∑ _θ ∈ parSet c0 K R, M :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hF) (inv_nonneg.2 hpos.le)
      _ = ((parSet c0 K R).card : ℝ)⁻¹ * (((parSet c0 K R).card : ℝ) * M) := by simp
      _ = M := inv_mul_cancel_left₀ hpos.ne' M

end j2_aux

/-- **[J2]** (`proof/batches.md:28-38`, `SCBatchesNodes.lean:25`). -/
theorem j2_proof {d : ℕ} (hd : 2 ≤ d) (hP4 : SCCutsPre.P4Stmt d) (hP6 : SCCutsPre.P6Stmt d) :
    J2Stmt d := by
  classical
  obtain ⟨C4, h0_P4, hC4, HP4⟩ := hP4
  obtain ⟨_, _, HP6⟩ := hP6
  intro lamLo Cb hlo hCb
  refine ⟨1 / 6000, by norm_num, fun c0 hc0 hc0s K => ?_⟩
  set R0 : ℕ := max 2 h0_P4 with hR0_def
  set C_hi : ℝ := ((K * nbMax c0 + 1 : ℕ) : ℝ) *
    (C4 * (1 + (Bc c0 K : ℝ)) ^ 5 + Cb * (43 + (Bc c0 K : ℝ)) ^ 6 +
      Cb * (d : ℝ) ^ 2 * (9 + (Bc c0 K : ℝ)) ^ 6)
  set C_lo : ℝ := ((K * nbMax c0 + 1 : ℕ) : ℝ) * (d : ℝ) ^ ((8 / 5 : ℝ) * (R0 : ℝ) / c0)
  have hC_hi : 0 ≤ C_hi := by positivity
  have hC_lo : 0 ≤ C_lo := by positivity
  refine ⟨max C_hi C_lo, le_max_of_le_left hC_hi, ?_⟩
  intro V _ _ G _ hdeg lam O W a₀ x hrow
  have hP4G := HP4 V G hdeg
  have hP6G := HP6 V G hdeg
  set R := Rsc G d c0 W x with hR_def
  set Vx := SCCutsPre.Vc G d W x with hVx_def
  have hVpos : 0 < Vx := (j2_aux.Vc_pos_le_one G hd hdeg hrow.W_nn x).1
  have hR1 : 1 ≤ R := j2_aux.Rsc_pos G d c0 W x
  have hd0 : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 1 ≤ d)
  refine j2_aux.avgPar_le_of_forall (mul_nonneg (le_max_of_le_left hC_hi) (Real.rpow_nonneg hVpos.le _))
    fun θ hθ => ?_
  by_cases hRge : R0 ≤ R
  · have hR2 : 2 ≤ R := (le_max_left 2 h0_P4).trans hRge
    have hRh0 : h0_P4 ≤ R := (le_max_right 2 h0_P4).trans hRge
    rw [j2_aux.failMass_eq_sum]
    set M := (C4 * (1 + (Bc c0 K : ℝ)) ^ 5 + Cb * (43 + (Bc c0 K : ℝ)) ^ 6 +
      Cb * (d : ℝ) ^ 2 * (9 + (Bc c0 K : ℝ)) ^ 6) * Vx ^ ((4 : ℝ) / 5)
    have hM0 : 0 ≤ M := mul_nonneg (by positivity) (Real.rpow_nonneg hVpos.le _)
    have hsum : ∑ k ∈ range (nBat R θ + 1), ∑ u ∈ rtPre G a₀ x (batAt R θ k).start,
          ((d : ℝ)⁻¹) ^ (batAt R θ k).start *
            (if okBef G d c0 W O R θ a₀ x u k ∧ ¬ chkAt G d c0 W O R θ a₀ x u k then 1 else 0) ≤
        ((K * nbMax c0 + 1 : ℕ) : ℝ) * M := by
      calc ∑ k ∈ range (nBat R θ + 1), _
          ≤ ∑ _k ∈ range (nBat R θ + 1), M :=
            Finset.sum_le_sum fun k hk =>
              j2_aux.checkpoint_fail_le hd hC4 G hdeg hP4G.2.1 hP4G.2.2 hP6G.1 hlo hCb hc0 hc0s
                hrow hR2 hRh0 hθ (Nat.lt_succ_iff.1 (mem_range.1 hk))
        _ = ((nBat R θ + 1 : ℕ) : ℝ) * M := by simp
        _ ≤ ((K * nbMax c0 + 1 : ℕ) : ℝ) * M := by
            refine mul_le_mul_of_nonneg_right ?_ hM0
            have hnb := j2_aux.nBat_le hc0 hR1 hθ
            exact_mod_cast (by omega : nBat R θ + 1 ≤ K * nbMax c0 + 1)
    calc ∑ k ∈ range (nBat R θ + 1), _
        ≤ ((K * nbMax c0 + 1 : ℕ) : ℝ) * M := hsum
      _ = C_hi * Vx ^ ((4 : ℝ) / 5) := by dsimp [C_hi, M]; ring
      _ ≤ max C_hi C_lo * Vx ^ ((4 : ℝ) / 5) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hVpos.le _)
  · have hRle : R ≤ R0 := by omega
    have hlow : (d : ℝ) ^ (-(2 * (R0 : ℝ)) / c0) < Vx := by
      have h1 := j2_aux.scale_lower_Rsc G hd hdeg hc0 hrow.W_nn x
      have h2 : (d : ℝ) ^ (-(2 * (R0 : ℝ)) / c0) ≤ (d : ℝ) ^ (-(2 * (R : ℝ)) / c0) := by
        refine Real.rpow_le_rpow_of_exponent_le hd1 ?_
        have hRr : (R : ℝ) ≤ (R0 : ℝ) := by exact_mod_cast hRle
        exact div_le_div_of_nonneg_right (by linarith) hc0.le
      exact lt_of_le_of_lt h2 h1
    have hlow45 : (d : ℝ) ^ (-((8 / 5 : ℝ) * (R0 : ℝ) / c0)) ≤ Vx ^ ((4 : ℝ) / 5) := by
      calc (d : ℝ) ^ (-((8 / 5 : ℝ) * (R0 : ℝ) / c0))
          = (d : ℝ) ^ ((-(2 * (R0 : ℝ)) / c0) * ((4 : ℝ) / 5)) := by congr 1; ring
        _ = ((d : ℝ) ^ (-(2 * (R0 : ℝ)) / c0)) ^ ((4 : ℝ) / 5) := Real.rpow_mul hd0.le _ _
        _ ≤ Vx ^ ((4 : ℝ) / 5) :=
            Real.rpow_le_rpow (Real.rpow_pos_of_pos hd0 _).le hlow.le (by norm_num)
    have h1le : 1 ≤ (d : ℝ) ^ ((8 / 5 : ℝ) * (R0 : ℝ) / c0) * Vx ^ ((4 : ℝ) / 5) := by
      have hmul := mul_le_mul_of_nonneg_left hlow45
        (Real.rpow_pos_of_pos hd0 ((8 / 5 : ℝ) * (R0 : ℝ) / c0)).le
      rwa [← Real.rpow_add hd0, add_neg_cancel, Real.rpow_zero] at hmul
    have htriv := j2_aux.failMass_triv_le G hd hdeg hc0 hR1 (W := W) (O := O) hrow.dart hθ
    calc failMass G d c0 W O R θ a₀ x
        ≤ ((K * nbMax c0 + 1 : ℕ) : ℝ) := by simpa using htriv
      _ = ((K * nbMax c0 + 1 : ℕ) : ℝ) * 1 := (mul_one _).symm
      _ ≤ ((K * nbMax c0 + 1 : ℕ) : ℝ) *
            ((d : ℝ) ^ ((8 / 5 : ℝ) * (R0 : ℝ) / c0) * Vx ^ ((4 : ℝ) / 5)) :=
          mul_le_mul_of_nonneg_left h1le (Nat.cast_nonneg _)
      _ = C_lo * Vx ^ ((4 : ℝ) / 5) := by dsimp [C_lo]; ring
      _ ≤ max C_hi C_lo * Vx ^ ((4 : ℝ) / 5) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hVpos.le _)

end CritFPTAS.SCBatches.N

#print axioms CritFPTAS.SCBatches.N.j2_proof
