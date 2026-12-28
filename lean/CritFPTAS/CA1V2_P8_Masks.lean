import CritFPTAS.CA1V2_P8_Rows
import CritFPTAS.SCShortFinal

/-!
# CA-1 v2, P8. Threshold decisions in the high orders

The mixed differences at zero can inspect arbitrary subsets. A term in
the high part with nonzero coefficient, on the other hand, has genuine
thresholds in [1/2,1]. Encode the two physical roles separately so
that the sum defining the mass is exactly the Z1 weight.
-/
noncomputable section
namespace CritFPTAS.CA1V2J.P8
open Finset MeasureTheory AH ReadoutAsm CA2 SC.Phi
set_option maxHeartbeats 1200000

open SCShort SC.Proj D8
variable {d m : ℕ}

private lemma cdf_zero {ρ : ℝ → ℝ} (h : ThDensOK ρ) {r : ℝ} (hr : r < 1/2) :
    thCDF ρ r = 0 := by
  unfold thCDF
  rw [← integral_indicator measurableSet_Iic]
  have he : (Set.Iic r).indicator ρ = 0 := by
    ext t
    by_cases ht : t ∈ Set.Iic r
    · rw [Set.indicator_of_mem ht]
      exact of_not_not fun hn => (not_lt_of_ge (h.2.2.1 t hn).1) (lt_of_le_of_lt ht hr)
    · exact Set.indicator_of_notMem ht _
  simp [he]

private lemma tail_zero {ρ : ℝ → ℝ} (h : ThDensOK ρ) {r : ℝ} (hr : 1 ≤ r) :
    thTail ρ r = 0 := by
  have h1 := h.2.2.2
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero] at h1
  all_goals try exact fun t ht => of_not_not fun hn => ht (h.2.2.1 t hn)
  unfold thTail thCDF
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero, h1,sub_self]
  intro t ht
  exact of_not_not fun hn => ht (le_trans (h.2.2.1 t hn).2 hr)

variable (L : Plan d) (p : Par) (x : Instc d) (a : Request x) (D : Labels x) (B : Mask d)

def threshold (z : Pos (d-1)) : ℝ := if z ∈ B then 1/2 else 1

lemma thresholds : ThOK (threshold B) := by
  intro z
  unfold threshold
  split <;> norm_num

def mass (z : Pos (d-1)) := ∑ j ∈ D, massAt L x a z j

lemma mask_iff (hr : ThDensOK L.block.thDens) (hD : stoppedProb L x a D B ≠ 0)
    (z : Pos (d-1)) (hz : z ∈ roots L x a) :
    z ∈ B ↔ threshold B z ≤ mass L x a D z := by
  have h : (if z ∈ B then thCDF L.block.thDens (mass L x a D z)
      else thTail L.block.thDens (mass L x a D z)) ≠ 0 := prod_ne_zero_iff.mp hD z hz
  unfold threshold
  split
  · next hi =>
    rw [if_pos hi] at h
    exact iff_of_true hi (le_of_not_gt fun hl => h (cdf_zero hr hl))
  · next hi =>
    rw [if_neg hi] at h
    exact iff_of_false hi (fun hl => h (tail_zero hr hl))

private lemma masks_congr {n : ℕ} (l b : ℕ) (T : Probe2Layout.PTree n)
    (W θ W' θ' : Pos n → ℝ)
    (hc : ∀ z ∈ regRootsT0 l b T, θ z ≤ W z ↔ θ' z ≤ W' z) :
    stoppedFn l b T W θ = stoppedFn l b T W' θ' := by
  classical
  have h : stopSet l b T W θ = stopSet l b T W' θ' := by
    ext z
    unfold stopSet
    rw [mem_filter,mem_filter]
    unfold isReached
    by_cases hz : z ∈ regRootsT0 l b T
    · have hl (y) (hy : y ∈ regRootsT0 l b T) : W y < θ y ↔ W' y < θ' y :=
        lt_iff_not_ge.trans ((not_congr (hc y hy)).trans lt_iff_not_ge.symm)
      rw [hc z hz]
      exact and_congr_right fun _ => and_congr_left fun _ =>
        and_congr_right fun _ => forall_congr' fun y =>
          forall_congr' fun hy => forall_congr' fun _ => forall_congr' fun _ => hl y hy
    · simp [hz]
  unfold stoppedFn
  simp only [h]

lemma mask_eq (hr : ThDensOK L.block.thDens) (hD : stoppedProb L x a D B ≠ 0) :
    stopped L x a B = stoppedFn L.block.Lblk L.block.bblk (T0D (tree x a))
      (mass L x a D) (threshold B) := by
  apply masks_congr
  intro z hz
  rw [← mask_iff L x a D B hr hD z hz]
  by_cases h : z ∈ B <;> simp [h]

def indices : Finset ℕ := D.image (fun i => (Fintype.equivFin (Label x) i).val)

def test (z : Pos (d-1)) (n : ℕ) : Prop :=
  ∃ j : Label x, (Fintype.equivFin (Label x) j).val = n ∧
    Nat.pair (ConcreteC.vEnc j.1) j.2.val ∉ exempt x a ∧ witness L x a z j.1

private lemma test_iff (z : Pos (d-1)) (j : Label x) :
    test L x a z (Fintype.equivFin (Label x) j).val ↔
    Nat.pair (ConcreteC.vEnc j.1) j.2.val ∉ exempt x a ∧ witness L x a z j.1 := by
  constructor
  · rintro ⟨j',hj,he⟩
    rwa [(Fintype.equivFin (Label x)).injective (Fin.ext hj)] at he
  · exact fun h => ⟨j,rfl,h⟩

lemma mass_eq : mass L x a D =
    z1W d L.block.Blast (decay L) (T0D (tree x a)) (indices x D) (fun _ => 1) (test L x a) := by
  classical
  funext z
  unfold mass z1W indices
  rw [Finset.sum_comm (s := subPos (T0D (tree x a)) z)]
  rw [Finset.sum_image,Finset.mul_sum]
  · refine sum_congr rfl fun j _ => ?_
    unfold massAt
    split
    · next he => simp [test_iff,he]
    · next he => simp [z1W,test_iff,he]
  · exact fun i _ j _ e => (Fintype.equivFin (Label x)).injective (Fin.ext e)

lemma plan_decay (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) :
    0 < decay (plan hd Q ε h) ∧ decay (plan hd Q ε h) < 1 := by
  have hl := ConcreteCA1.L.log_pos_of_two_le hd
  have hg : (4 : ℝ) ≤ D0.stopSlope hd := by exact_mod_cast D0.stopSlope_ge hd
  have hc : 1 ≤ 64 * (ConcreteCA1.L.CmT : ℝ) * (D0.stopSlope hd : ℝ) := by
    norm_num [ConcreteCA1.L.CmT]
    linarith
  have he : D0.early hd ε ≤ Real.log d :=
    le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (div_le_self hl.le hc))
  change 0 < D0.beta hd ε / (4 * Real.log d) ∧ D0.beta hd ε / (4 * Real.log d) < 1
  exact ⟨div_pos (D0.beta_pos hd h) (by positivity),
    (div_lt_one (by positivity)).mpr ((le_trans (min_le_left _ _) he).trans_lt (by linarith))⟩

def below (f : Stops d) (v : Pos (d-1)) :=
  (roots L x a).filter fun y => f y = true ∧ v <+: y

lemma support_bound (hd : 2 ≤ d) (hdec : 0 < decay L ∧ decay L < 1)
    (hr : ThDensOK L.block.thDens) (hD : stoppedProb L x a D B ≠ 0)
    (z : Pos (d-1)) (hz : z ∈ roots L x a) (hB : z ∉ B) :
    ∑ y ∈ below L x a (stopped L x a B) z,
      (d : ℝ) ^ (-(1 - decay L) * ((y.length - z.length : ℕ) : ℝ)) ≤ 2 := by
  classical
  let K := L.block
  let T := T0D (tree x a)
  let W := mass L x a D
  have hd' : 2 ≤ d-1+1 := by omega
  have hex : d-1+1 = d := by omega
  have hW : W = z1W (d-1+1) K.Blast (decay L) T (indices x D) (fun _ => 1)
      (test L x a) := by rw [hex]; exact mass_eq L x a D
  have h3 := z3_dom (d-1) K.Blast K.Lblk K.bblk (decay L) hdec.1 hdec.2 hd'
    T (indices x D) (fun _ => 1) (test L x a) (threshold B) (thresholds B) (by
      intro _ _; norm_num)
  dsimp only at h3
  rw [← hW] at h3
  have hv : W z < threshold B z :=
    lt_of_not_ge fun h => hB ((mask_iff L x a D B hr hD z hz).mpr h)
  have he : below L x a (stopped L x a B) z =
      (stopSet K.Lblk K.bblk T W (threshold B)).filter (fun y => z <+: y) := by
    rw [mask_eq L x a D B hr hD]
    ext y
    simp [below,stoppedFn,stopSet,roots,W,T,K,and_assoc]
  rw [he]
  have h := h3.2.2.2.1 z hz hv
  rw [show ((d-1+1 : ℕ) : ℝ) = (d : ℝ) by exact_mod_cast hex] at h
  exact h

-- The regular-root characterization from SCShortN_z5_disk_ind.
open Probe2Layout
private lemma mem_regRootsT0_iff {n L b : ℕ} (T0 : PTree n) (v : Pos n) :
    v ∈ regRootsT0 L b T0 ↔ (v, PieceKind.regular) ∈ SC.Phi.Layout2.layoutT0 L b T0 := by
  simp only [regRootsT0, List.mem_toFinset, List.mem_map, List.mem_filter, beq_iff_eq]
  constructor
  · rintro ⟨⟨p, k⟩, ⟨hmem, rfl⟩, rfl⟩; exact hmem
  · intro h; exact ⟨(v, .regular), ⟨h, rfl⟩, rfl⟩

private lemma isRegOf_iff_reached_lt {n L b : ℕ} (T0 : PTree n) (W θ : Pos n → ℝ) (v : Pos n) :
    isRegOf L b T0 (stoppedFn L b T0 W θ) v = true ↔
      v ∈ regRootsT0 L b T0 ∧ isReached L b T0 W θ v ∧ W v < θ v := by
  classical
  set stopped := stoppedFn L b T0 W θ
  set S := stopSet L b T0 W θ
  set lay := SC.Phi.Layout2.layoutT0 L b T0
  have hst_iff : ∀ u, stopped u = true ↔ u ∈ S := fun u => by
    simp [stopped, stoppedFn, S]
  unfold isRegOf SC.Phi.Layout2.inheritLayout
  simp only [decide_eq_true_eq, List.mem_map, List.mem_filter, Bool.not_eq_true',
    List.any_eq_false, Bool.and_eq_true, decide_eq_true_eq, not_and]
  constructor
  · rintro ⟨⟨p, k⟩, ⟨hmem, hfilt⟩, hmap⟩
    have hns_p : stopped p = false := by
      cases hsp : stopped p
      · rfl
      · rw [hsp] at hmap; simp at hmap
    rw [hns_p] at hmap
    simp only [Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hmap
    rcases hmap with ⟨hpv, rfl⟩
    subst p
    have hvreg : v ∈ regRootsT0 L b T0 := (mem_regRootsT0_iff T0 v).mpr hmem
    have hreach : isReached L b T0 W θ v := by
      refine ⟨hvreg, ?_⟩
      -- Show no strict ancestor regular root has θ u ≤ W u by strong induction on u.length
      suffices hall : ∀ m : ℕ, ∀ u ∈ regRootsT0 L b T0, u.length = m → u <+: v → u ≠ v → W u < θ u from
        fun u hu hpre hne => hall u.length u hu rfl hpre hne
      intro m
      induction m using Nat.strong_induction_on with
      | _ m ih =>
        intro u hu hulen hpre hne
        by_contra hge
        push Not at hge
        have hureach : isReached L b T0 W θ u := by
          refine ⟨hu, fun u' hu' hpre' hne' => ?_⟩
          have hlt : u'.length < u.length := by
            have hle := hpre'.length_le
            rcases lt_or_eq_of_le hle with h | heq
            · exact h
            · exfalso
              obtain ⟨t, ht⟩ := hpre'
              have ht0 : t = [] := List.eq_nil_of_length_eq_zero (by
                have := congrArg List.length ht; simp at this; omega)
              exact hne' (by simpa [ht0] using ht)
          exact ih u'.length (by omega) u' hu' rfl (hpre'.trans hpre) (fun heq => by
            subst heq
            have := hpre.length_le; omega)
        have huS : u ∈ S := Finset.mem_filter.mpr ⟨hu, hureach, hge⟩
        have hstu : stopped u = true := (hst_iff u).mpr huS
        have hume : (u, PieceKind.regular) ∈ lay := (mem_regRootsT0_iff T0 u).mp hu
        exact hfilt (u, PieceKind.regular) hume ⟨hstu, hpre⟩ hne
    have hWlt : W v < θ v := by
      by_contra hge
      push Not at hge
      have hvS : v ∈ S := Finset.mem_filter.mpr ⟨hvreg, hreach, hge⟩
      have := (hst_iff v).mpr hvS
      rw [hns_p] at this
      exact Bool.false_ne_true this
    exact ⟨hvreg, hreach, hWlt⟩
  · rintro ⟨hvreg, hreach, hWlt⟩
    have hvmem : (v, PieceKind.regular) ∈ lay := (mem_regRootsT0_iff T0 v).mp hvreg
    have hns_v : stopped v = false := by
      cases hsv : stopped v
      · rfl
      · have hvS : v ∈ S := (hst_iff v).mp hsv
        have hge : θ v ≤ W v := (Finset.mem_filter.mp hvS).2.2
        linarith
    refine ⟨(v, .regular), ⟨hvmem, ?_⟩, ?_⟩
    · intro r _ hr hne
      have hrS : r.1 ∈ S := (hst_iff r.1).mp hr.1
      have hrreg : r.1 ∈ regRootsT0 L b T0 := (Finset.mem_filter.mp hrS).1
      have hrge : θ r.1 ≤ W r.1 := (Finset.mem_filter.mp hrS).2.2
      have hrlt : W r.1 < θ r.1 := hreach.2 r.1 hrreg hr.2 hne
      linarith
    · simp [hns_v]

def Sparse (f : Stops d) : Prop :=
  ∀ z, isRegOf L.block.Lblk L.block.bblk (T0D (tree x a)) f z = true →
    ∑ y ∈ below L x a f z,
      (d : ℝ) ^ (-(1 - decay L) * ((y.length - z.length : ℕ) : ℝ)) ≤ 2

lemma sparse_stopped (hd : 2 ≤ d) (hdec : 0 < decay L ∧ decay L < 1)
    (hr : ThDensOK L.block.thDens) (hD : stoppedProb L x a D B ≠ 0) :
    Sparse L x a (D8.stopped L x a B) := by
  intro z hz
  rw [mask_eq L x a D B hr hD, isRegOf_iff_reached_lt] at hz
  exact support_bound L x a D B hd hdec hr hD z hz.1
    (fun h => hz.2.2.not_ge ((mask_iff L x a D B hr hD z hz.1).mp h))

lemma effective_of_sparse (hd : 2 ≤ d) (hdec : 0 < decay L ∧ decay L < 1)
    (hr : ThDensOK L.block.thDens) {v : ℂ}
    (hg : ∀ a : Request x, possible L x a → ∀ B ∈ (roots L x a).powerset,
      Sparse L x a (D8.stopped L x a B) →
      Good L p x (tree x a) (D8.stopped L x a B) v) :
    EffectiveAt L p x v :=
  fun a ha D B hB hD => hg a ha B hB (sparse_stopped L x a D B hd hdec hr hD)

end CritFPTAS.CA1V2J.P8
end
