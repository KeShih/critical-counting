import CriticalCounting.HardCore.Geometry.G5
import CriticalCounting.HardCore.Walk.Visits.G1
import CriticalCounting.HardCore.Walk.HeatProof.Main

/-!
# One stopped-law event for (G4) and the common windows of (G5)

From the exact Geometry.G4Claim, the same exceptional event pays for
every prefix and every tolerance. The partition is common to all target
vertices; only the centre of its short window can depend on the target.
No additional probability estimate or endpoint conditioning is used.

Integration notes (review). `stopped_windows_of_G4` takes d >= 2 and `Geometry.G4Claim d` as hypotheses. `Walk/AppendixC.appendixC_windows` supplies G4Claim through `PreSlot.G4_of_green` and `StoppedG4.G4_of_profile` (Cb = 2), which makes the composed statement unconditional for d >= 2. The handoff's reference to `G4Claim_of_degree` is stale: no declaration by that name exists in the owner tree. Cb, H and B are chosen before A, and kappa before G, L and q. The exceptional event is the G4Claim event itself, with its own decider, so it costs exp(-AL) once. Outside it, `WindowReady` holds for every prefix `(word q l).take m` and every eps > 0, so the prefix length can be chosen after the final word is seen. Prefixes inherit the profile and dyadic lag tests deterministically (`profile_take_le`, `pairSum_take_le`). For each prefix and each eps the module chooses its own partition; it does not claim one partition across prefixes or across tolerances. The partition is common to all y, and only the centre c depends on y and the interval. The window {i in I : |i-c| <= b} has at most 2b+1 indices. The far mass is the summed form sum_i greenN(y, N_i) <= eps, which counts neighbourhoods with multiplicity and implies the paper's G(y, N_{I\D}) <= eps0. `windowCost` is an explicit upper bound on the number K of intervals, not a running-time cost; the project has no cost model. Its value is K <= 1 + P*beta*[256H(d+1)t^3/(d eps^2) + 8/eps^2 + 128H(d+1)(d+2)(2b+1)t/(d eps^3)] with t = floor(log2 n)+1. This is O_d(P L^4 (1+1/eps)^3), which is polynomial in L but not literally the paper's 'P intervals' with eps0^{-1} = P. D.2 does not use the count. Not formalized: the (G5) 'Consequently' clause used in D.2 (Statements.lean note (7)). That clause says: if J is a subinterval of I and G(y,N_J) >= a > 4*eps0, then G_{<=R}(y,N_J) >= a/2 with R = ceil(4(2b0+1)(d+2)H/a). It follows from conjunct (iii) of `WindowReady` and the per-label heat tail.

Contributed through the Dot helper handoff resumed-forecast-20261213/hc-stopped-g5 (sha256 7cfc5f82...); rechecked here.
-/

noncomputable section
open Finset Real
open scoped Classical
set_option linter.unusedSectionVars false

namespace CriticalCounting.HardCore.Geometry
open CriticalCounting.HardCore.Walk

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {d : ℕ}

private lemma nbAt_prefix (G : SimpleGraph V) [DecidableRel G.Adj] (w : List V)
    {i m : ℕ} (hi : i ∈ range (w.take m).length) :
    nbAt G (w.take m) i = nbAt G w i := by
  have him : i < m := (mem_range.1 hi).trans_le (List.length_take_le m w)
  rw [nbAt, nbAt, List.getElem?_take_of_lt him]

/-- Keep all closed-neighbourhood multiplicities of the actual prefix. -/
theorem profile_take_le (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ)
    (w : List V) (m : ℕ) (y : V) : profile G d (w.take m) y ≤ profile G d w y := by
  unfold profile
  calc
    _ = ∑ i ∈ range (w.take m).length, greenN G d y (nbAt G w i) :=
      sum_congr rfl fun _ hi => by rw [nbAt_prefix G w hi]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (List.length_take_le' m w))
      fun _ _ _ => sum_nonneg fun _ _ => green_nonneg _ _

/-- A prefix removes pairs only; the cap and strict lag test do not change. -/
theorem pairSum_take_le (G : SimpleGraph V) [DecidableRel G.Adj] (d b R : ℕ)
    (w : List V) (m : ℕ) : pairSum G d b R (w.take m) ≤ pairSum G d b R w := by
  rw [pairSum_eq_pairI, pairSum_eq_pairI]
  refine le_trans ?_ (pairI_mono_set w b R (range_subset_range.2 (List.length_take_le' m w)))
  unfold pairI
  apply le_of_eq
  refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
  simp only [nbAt_prefix G w hi, nbAt_prefix G w hj]

private lemma scale_mem {n k : ℕ} (hk : 2^k ≤ 4*n) : k ∈ range (n+3) := by
  rw [mem_range]
  by_contra! h
  have hpow := Nat.pow_le_pow_right (by norm_num : 0 < 2) h
  rw [pow_add, show 2^3 = (8:ℕ) by norm_num] at hpow
  have := @Nat.lt_two_pow_self n
  omega

private lemma window_size (J : Finset ℕ) (b c : ℕ) :
    (J.filter (fun i => ¬Far b c i)).card ≤ 2*b+1 := by
  have he : J.filter (fun i => ¬Far b c i) ⊆ Icc (c-b) (c+b) := by
    intro i hi
    have h := (mem_filter.1 hi).2
    unfold Far at h
    rw [mem_Icc]
    omega
  exact (card_le_card he).trans (by rw [Nat.card_Icc]; omega)

/-- k₀ is eliminated using a dyad in [1+R,2(1+R)]. No lower bound on
the size of the finite graph relative to R is needed. -/
def windowCost (d n b : ℕ) (H β P ε : ℝ) : ℝ :=
  let t := (Nat.log 2 n : ℝ)+1
  1 + P*β * (256*H*((d:ℝ)+1)/d * t^3 * (ε⁻¹)^2 + 8*(ε⁻¹)^2 +
    128*H*((d:ℝ)+1)*((d:ℝ)+2)/d * (2*(b:ℝ)+1) * t * (ε⁻¹)^3)

private def scaleFloor (d n b : ℕ) (H ε : ℝ) : ℝ :=
  8 * (2*(b:ℝ)+1) * ((d:ℝ)+2) * ((d:ℝ)+1) * H / (g5s n ε * d)

private lemma cost_identity (d n b : ℕ) (H β P ε : ℝ) :
    ((Nat.log 2 n : ℝ)+1) * P /
        (g5s n ε ^ 2 * d / (64 * H * ((d:ℝ)+1) * β)) +
      P * (2*(1+scaleFloor d n b H ε)) / (ε^2/(4*β)) + 1 =
      windowCost d n b H β P ε := by
  unfold windowCost scaleFloor g5s
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv, ← inv_pow]
  ring

/-- Both the original profile and dyadic tests hold. The partition
endpoints a are chosen before the vertex y, not separately at each y. -/
def WindowReady (G : SimpleGraph V) [DecidableRel G.Adj] (d b : ℕ) (H β P : ℝ)
    (w : List V) : Prop :=
  (∀ y, profile G d w y ≤ P) ∧
  (∀ k : ℕ, 2^k ≤ 4*Fintype.card V → pairSum G d b (4*2^k) w ≤ P*2^k) ∧
  ∀ ε : ℝ, 0 < ε → ∃ (K : ℕ) (a : ℕ → ℕ),
    (K : ℝ) ≤ windowCost d (Fintype.card V) b H β P ε ∧
    a 0 = 0 ∧ a K = w.length ∧ (∀ k < K, a k < a (k+1)) ∧
    ∀ k < K, ∀ y, ∃ c,
      ((Ico (a k) (a (k+1))).filter (fun i => ¬Far b c i)).card ≤ 2*b+1 ∧
      ∑ i ∈ (Ico (a k) (a (k+1))).filter (fun i => Far b c i),
        greenN G d y (nbAt G w i) ≤ ε

/-- Uniform in the prefix and in ε. In particular, the same inequalities
apply if the prefix length is chosen after seeing the whole stopped word. -/
theorem windows_of_tests (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d+1)
    {H β P : ℝ} (hH : 0 < H) (hβ : 0 < β) (hP : 0 ≤ P)
    (hpt : ∀ r x y, greenJ G d r x y ≤ H / ((r:ℝ)+1)^2)
    (hrow : ∀ x, ∑ y, green G d x y ^ 2 ≤ β)
    {w : List V} {b : ℕ} (hp : ∀ y, profile G d w y ≤ P)
    (ht : ∀ k ∈ range (Fintype.card V+3), 2^k ≤ 4*Fintype.card V →
      pairSum G d b (4*2^k) w ≤ P*2^k) (m : ℕ) :
    WindowReady G d b H β P (w.take m) := by
  have hg : ∀ k : ℕ, 2^k ≤ 4*Fintype.card V →
      pairSum G d b (4*2^k) (w.take m) ≤ P*2^k := fun k hk =>
    (pairSum_take_le G d b (4*2^k) w m).trans (ht k (scale_mem hk) hk)
  refine ⟨fun y => (profile_take_le G d w m y).trans (hp y), hg, ?_⟩
  intro ε hε
  let n := Fintype.card V
  let R := scaleFloor d n b H ε
  have hR : 0 ≤ R := by unfold R scaleFloor g5s; positivity
  obtain ⟨j, hj, hj'⟩ := exists_nat_pow_near
    (show 1 ≤ 1+R by linarith) (by norm_num : (1:ℝ)<2)
  have hh : R ≤ (2:ℝ)^(j+2-1) := by
    rw [show j+2-1 = j+1 by omega]
    linarith
  have hh' : (2:ℝ)^(j+2-1) ≤ 2*(1+R) := by
    rw [show j+2-1 = j+1 by omega, pow_succ]
    linarith
  obtain ⟨K, a, hK, ha, ha', hinc, hcent⟩ :=
    G5 hd hdeg hH hpt hrow hβ (w.take m) b hP hε
      (k0 := j+2) (by omega) hh hg
  refine ⟨K, a, hK.trans ?_, ha, ha', hinc, ?_⟩
  · rw [← cost_identity]
    exact add_le_add (add_le_add le_rfl
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hh' hP) (by positivity))) le_rfl
  · intro k hk y
    obtain ⟨c, hc⟩ := hcent k hk y
    exact ⟨c, window_size _ b c, hc⟩

/-- The same stopped-law exception handles all prefixes, all dyadic
scales, all target vertices and every positive tolerance. The witness
E is precisely the event bounded by G4Claim, with its original decider. -/
theorem stopped_windows_of_G4 {d : ℕ} (hd : 2 ≤ d) (hg4 : G4Claim d) :
    ∃ Cb H B : ℝ, 0 < Cb ∧ 0 < H ∧ 0 < B ∧
    ∀ A : ℝ, 1 ≤ A → ∃ κ : ℕ, ∀ (W : Type) [Fintype W] [DecidableEq W]
      (G : SimpleGraph W) [DecidableRel G.Adj], (∀ v, G.degree v ≤ d+1) →
      ∀ L : ℝ, 2 + log (Fintype.card W + 2) ≤ L →
      ∀ q ∈ SP G, ∃ (E : List W → Prop) (dec : DecidablePred E),
        @runProb W _ _ G _ d q E dec ≤ exp (-(A*L)) ∧
        ∀ l, ¬E l → ∀ m, WindowReady G d ⌈Cb * L⌉₊ H
          (B * log (2*Fintype.card W)) (L^κ) ((word q l).take m) := by
  obtain ⟨Cb, hCb, h4⟩ := hg4
  let M := (3 : ℝ) * exp 12 * (1 + 2 / (1 / (16 * (4 * (d : ℝ) + 5))))
  let H := g1Const d M 242
  let B := 2 * M ^ 2 * ((d : ℝ) + 2)
  have hH : 0 < H := by unfold H g1Const; positivity
  have hB : 0 < B := by unfold B M; positivity
  refine ⟨Cb, H, B, hCb, hH, hB, ?_⟩
  intro A hA
  obtain ⟨κ, hκ⟩ := h4 A hA
  refine ⟨κ, ?_⟩
  intro W _ _ G _ hdeg L hL q hq
  have hn : 1 ≤ Fintype.card W := by
    obtain ⟨x, _, _⟩ := List.exists_cons_of_ne_nil (ne_nil_of_mem_SP hq)
    exact Fintype.card_pos_iff.2 ⟨x⟩
  have hn' : (1:ℝ) ≤ Fintype.card W := by exact_mod_cast hn
  have hβ : 0 < B * log (2*Fintype.card W) :=
    mul_pos hB (log_pos (by linarith))
  have hP : 0 ≤ L^κ := pow_nonneg (by
    linarith [log_nonneg (by linarith : (1:ℝ) ≤ Fintype.card W + 2)]) _
  have hG₁ := (Visits.G1_of_heat hd hdeg (C := 242) (by norm_num)
    (HeatProof.heatBound_regular_242 hd (cube_degree hdeg))).2
  refine ⟨_, _, hκ W G hdeg L hL q hq, ?_⟩
  intro l hl m
  refine windows_of_tests (by omega : 1 ≤ d) hdeg hH hβ hP hG₁.1 hG₁.2 ?_ ?_ m
  · exact fun y => le_of_not_gt fun h => hl (Or.inl ⟨y, h⟩)
  · exact fun k hk hk' => le_of_not_gt fun h => hl (Or.inr ⟨k, hk, hk', h⟩)

end CriticalCounting.HardCore.Geometry
