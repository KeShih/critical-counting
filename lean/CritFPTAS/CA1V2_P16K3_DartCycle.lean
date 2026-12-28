import CritFPTAS.CA1V2_P16K3_DartPin
import CritFPTAS.CA1V2_P16K3_DartSeries
import CritFPTAS.CA1V2_P16K3_G6Weighted

/-! The closing matrix edge of an orbit marked by an output dart gives
a pair for the total mass, and either endpoint for the two pin estimates.
Other edges of the orbit need only their conditional row estimates. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.Arrow
open Finset Function AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words P16 altAgy altAgy.W2
open P16K2Skeptic.DartCX ArrowForest ConcreteC
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
variable {d m k : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
    (p : Par) (x : Instc d) (w : Word d x.t)
    (η : D6.Sample (plan hd Q ε h) p x) (M : Fin (x.t+1) → ℝ)
    (G : Finset (Finset (CanonPart d x.t))) (q : ℝ)
    (D : Finset (CanonPart d x.t)) (cost : CanonPart d x.t → ℕ) (a : CanonPart d x.t → ℝ)
local notation "L₀" => (plan hd Q ε h)
local notation "V₀" => (dartWeight hd Q ε h p x w η M q a)
local notation "S₀" => (dartSlice hd Q ε h x w G D cost)
local notation "F₀" => (outSum hd Q ε h p x w η M G q D cost a)
local notation "J₀" => (inSum hd Q ε h p x w η M G q D cost a)

def dartCycles (k : ℕ) (l : DartLabel) := univ.biUnion (S₀ k l)

def outCycles (k : ℕ) (l : DartLabel) (z : D8.Dart x) (b : Key x) :=
  (S₀ k l z).filter fun u => ∃ c,
    PortMatch L₀ x w z (u (Fin.last k)) (u 0) l.outLen l.inLen b c

def inCycles (k : ℕ) (l : DartLabel) (z : D8.Dart x) (b : Key x) :=
  (S₀ k l z).filter fun u => ∃ c,
    PortMatch L₀ x w z (u (Fin.last k)) (u 0) l.outLen l.inLen c b

local notation "Y₀" => (dartCycles hd Q ε h x w G D cost)
local notation "P₀" => (outCycles hd Q ε h x w G D cost)
local notation "P₁" => (inCycles hd Q ε h x w G D cost)

theorem dartCycles_matrix
    (hG : ∀ B ∈ G, ∃ c, Context L₀ p x w c ∧ isOpt L₀ p x c ∧
      Cluster.Closed adj (records L₀ p c) B ∧ Cluster.Linked adj B)
    {l : DartLabel} {u : Fin (k+1) → CanonPart d x.t} (hu : u ∈ Y₀ k l) :
    0 < k ∧ Spine G k 0 u ∧ (∀ i, channel (u i) .mat) ∧
    ∃ z b c, PortMatch L₀ x w z (u (Fin.last k)) (u 0) l.outLen l.inLen b c := by
  obtain ⟨z,_,hu⟩ := mem_biUnion.mp hu
  obtain ⟨hu,_,hp⟩ := mem_filter.mp hu
  obtain ⟨_,_,hz,hs⟩ := mem_filter.mp hu
  obtain ⟨_,hk,hmat,_⟩ := hs.matrix hG hz
  exact ⟨hk,hs,hmat,z,hp⟩


def activeCycles (S : Finset (Fin (k+1) → CanonPart d x.t)) :=
  S.filter fun u => ∀ i, major hd Q ε h p x w η M (u i) ≠ 0

local notation "Live₀" => (activeCycles hd Q ε h p x w η M)
local notation "X₀" => (fun k l => Live₀ (Y₀ k l))

theorem active_sum (S : Finset (Fin (k+1) → CanonPart d x.t)) :
    (∑ u ∈ S, ∏ i, V₀ (u i)) = ∑ u ∈ Live₀ S, ∏ i, V₀ (u i) := by
  refine (sum_subset (filter_subset _ _) ?_).symm
  intro u hu hn
  have hh : ¬ ∀ i, major hd Q ε h p x w η M (u i) ≠ 0 :=
    fun hs => hn (mem_filter.mpr ⟨hu,hs⟩)
  push Not at hh
  obtain ⟨i,hi⟩ := hh
  exact prod_eq_zero (mem_univ i) (by simp [dartWeight,hi])

section Sums
variable (hG : ∀ B ∈ G, ∃ c, Context (plan hd Q ε h) p x w c ∧ isOpt (plan hd Q ε h) p x c ∧
      Cluster.Closed adj (records (plan hd Q ε h) p c) B ∧ Cluster.Linked adj B)
    (hm : ∀ i, 0 < M i) (hq : 1 ≤ q)
    (l : DartLabel) (f g : CanonPart d x.t → ℝ) (C R c : ℝ)
    (hf : ∀ t, 0 ≤ f t) (hg : ∀ t, 0 ≤ g t) (hC : 0 ≤ C) (hR : 0 ≤ R)
    (hfg : ∀ u ∈ activeCycles hd Q ε h p x w η M (dartCycles hd Q ε h x w G D cost k l), ∀ i,
      dartWeight hd Q ε h p x w η M q a (u i) ^ 2 * Real.exp (2*c*(cost (u i) : ℝ)) ≤ f (u i) * g (u i))
    (hfwd : ∀ i, ∀ t, ∑ b ∈ G6.after (activeCycles hd Q ε h p x w η M (dartCycles hd Q ε h x w G D cost k l)) i (step 0 i) t, f b ≤ C)
    (hbwd : ∀ i, ∀ t, ∑ b ∈ G6.after (activeCycles hd Q ε h p x w η M (dartCycles hd Q ε h x w G D cost k l)) (step 0 i) i t, g b ≤ R)

include hm hq hf hg hC hR hfg hfwd hbwd

include hG in
theorem dartCycles_l1 (hc : 0 ≤ c) :
    (∑ u ∈ X₀ k l, ∏ i, V₀ (u i)) ≤
    (∑ t ∈ (X₀ k l).image (fun u => (u (Fin.last k),u 0)), V₀ t.1 * V₀ t.2) *
      Real.sqrt (C ^ (k-1) * R ^ (k-1)) := by
  by_cases hs : (X₀ k l).Nonempty
  · obtain ⟨u,hu⟩ := hs
    have hk := (dartCycles_matrix hd Q ε h p x w G D cost hG (mem_filter.mp hu).1).1
    have hn : Fin.last k ≠ (0 : Fin (k+1)) := by
      intro he
      exact hk.ne' (by simpa using congrArg Fin.val he)
    have ht := G6.weighted_pair (X₀ k l) V₀ f g
      (dartWeight_nonneg hd Q ε h p x w η M q a hm hq) hf hg _ (G6.step_crosses k) C R hC hR
      (fun j _ e => e ▸ hfwd j) (fun j _ e => e ▸ hbwd j) hn (fun u hu i =>
        le_trans (le_mul_of_one_le_right (sq_nonneg _) (Real.one_le_exp_iff.mpr
          (show 0 ≤ 2*c*(cost (u i) : ℝ) by positivity))) (hfg u hu i))
    simpa [show k+1-2 = k-1 by omega] using ht
  rw [not_nonempty_iff_eq_empty.mp hs]
  simp

theorem dartCycles_pin {z : D8.Dart x} {T : Finset (Fin (k+1) → CanonPart d x.t)}
    (ht : T ⊆ Live₀ (S₀ k l z)) (i : Fin (k+1)) (t : ℕ)
    (hi : ∀ u ∈ T, cost (u i) = t) :
    (∑ u ∈ T, ∏ j, V₀ (u j)) ≤
    (∑ b ∈ T.image (fun u => u i), V₀ b) * Real.sqrt (C ^ k * R ^ k) *
      Real.exp (-c * ((l.total - t : ℕ) : ℝ)) := by
  have hy : T ⊆ X₀ k l := fun u hu => mem_filter.mpr
    ⟨mem_biUnion.mpr ⟨z,mem_univ z,(mem_filter.mp (ht hu)).1⟩,(mem_filter.mp (ht hu)).2⟩
  have ht' (u) (hu : u ∈ T) : (∑ j, cost (u j)) - cost (u i) = l.total - t :=
    congrArg₂ Nat.sub (congrArg DartLabel.total (mem_filter.mp (mem_filter.mp (ht hu)).1).2.1) (hi u hu)
  have hp := G6.weighted_pin (X₀ k l) V₀ f g
    (dartWeight_nonneg hd Q ε h p x w η M q a hm hq) hf hg _ (G6.step_crosses k) C R hC hR
    (fun j _ e => e ▸ hfwd j) (fun j _ e => e ▸ hbwd j)
    hy i cost (l.total - t) c ht' hfg
  simpa using hp

end Sums

/-- The output-dart part of the load on actual optional blocks.
All remaining estimates concern a single row, two adjacent rows, or
a scalar branch. -/
theorem psiLoad_cycle
    (R : CanonPart d x.t → CanonPart d x.t → Prop)
    (hw : x.P.live w) (hm : ∀ i, 0 < M i) (hq : 1 ≤ q)
    (hG : ∀ B ∈ G, ∃ c, Context L₀ p x w c ∧ isOpt L₀ p x c ∧
      Cluster.Closed adj (records L₀ p c) B ∧ Cluster.Linked adj B)
    (hR : ∀ B ∈ G, ∀ u ∈ B, ∀ v ∈ B, Parent u v → Scalar u → R u v)
    (hload : ∀ v, ∑ u ∈ D.filter (fun u => R u v), V₀ u ≤ a v)
    (hD : ∀ B ∈ G, B ⊆ D)
    (A B Z : ℕ → DartLabel → ℝ) (c : ℝ) (hc : 0 ≤ c)
    (f g : ℕ → DartLabel → CanonPart d x.t → ℝ) (C H : ℕ → DartLabel → ℝ)
    (hA : ∀ k ∈ range D.card, ∀ l ∈ dartLabels x D cost k, 0 ≤ A k l)
    (hB : ∀ k ∈ range D.card, ∀ l ∈ dartLabels x D cost k, 0 ≤ B k l)
    (hf : ∀ k ∈ range D.card, ∀ l ∈ dartLabels x D cost k, ∀ t, 0 ≤ f k l t)
    (hg : ∀ k ∈ range D.card, ∀ l ∈ dartLabels x D cost k, ∀ t, 0 ≤ g k l t)
    (hC : ∀ k ∈ range D.card, ∀ l ∈ dartLabels x D cost k, 0 ≤ C k l)
    (hH : ∀ k ∈ range D.card, ∀ l ∈ dartLabels x D cost k, 0 ≤ H k l)
    (hfg : ∀ k ∈ range D.card, ∀ l ∈ dartLabels x D cost k,
      ∀ u ∈ X₀ k l, ∀ i,
        V₀ (u i) ^ 2 * Real.exp (2*c*(cost (u i) : ℝ)) ≤ f k l (u i) * g k l (u i))
    (hfwd : ∀ k ∈ range D.card, ∀ l ∈ dartLabels x D cost k,
      ∀ i, ∀ t, ∑ b ∈ G6.after (X₀ k l) i (step 0 i) t, f k l b ≤ C k l)
    (hbwd : ∀ k ∈ range D.card, ∀ l ∈ dartLabels x D cost k,
      ∀ i, ∀ t, ∑ b ∈ G6.after (X₀ k l) (step 0 i) i t, g k l b ≤ H k l)
    (hZ : ∀ k ∈ range D.card, ∀ l ∈ dartLabels x D cost k,
      (∑ t ∈ (X₀ k l).image (fun u => (u (Fin.last k),u 0)), V₀ t.1 * V₀ t.2) *
        Real.sqrt (C k l ^ (k-1) * H k l ^ (k-1)) ≤ Z k l)
    (h1 : ∀ k ∈ range D.card, ∀ l ∈ dartLabels x D cost k,
      ∀ z, ∀ b ∈ inKeys x w l.outLen z, (d : ℝ)^l.outLen *
        (∑ t ∈ (Live₀ (P₀ k l z b)).image (fun u => u 0), V₀ t) *
          Real.sqrt (C k l ^ k * H k l ^ k) ≤ A k l)
    (h2 : ∀ k ∈ range D.card, ∀ l ∈ dartLabels x D cost k,
      ∀ z, ∀ b ∈ inKeys x w l.inLen z, (d : ℝ)^l.inLen *
        (∑ t ∈ (Live₀ (P₁ k l z b)).image (fun u => u (Fin.last k)), V₀ t) *
          Real.sqrt (C k l ^ k * H k l ^ k) ≤ B k l) :
    (∑ z, psiLoad hd Q ε h x G (major hd Q ε h p x w η M) q (Sum.inr z) ^ 2) ≤
      (∑ k ∈ range D.card, ∑ l ∈ dartLabels x D cost k,
        Real.sqrt (Real.sqrt (inPrice d l.outLen * (A k l * Z k l) *
          (inPrice d l.inLen * (B k l * Z k l))) * Real.exp (-c * l.total / 2))) ^ 2 := by
  refine psiLoad_pin hd Q ε h p x w η M G q D cost a R hw hm hq hG hR hload hD
    A B Z c hc hA hB ?_ ?_ ?_
  · intro k hk l hl
    change (∑u ∈ Y₀ k l, ∏ i, V₀ (u i)) ≤ _
    rw [active_sum hd Q ε h p x w η M q a (Y₀ k l)]
    exact (dartCycles_l1 hd Q ε h p x w η M G q D cost a hG hm hq l (f k l) (g k l)
      (C k l) (H k l) c (hf k hk l hl) (hg k hk l hl) (hC k hk l hl) (hH k hk l hl)
      (hfg k hk l hl) (hfwd k hk l hl) (hbwd k hk l hl) hc).trans (hZ k hk l hl)
  · intro k hk l hl z b hb
    have hp := dartCycles_pin hd Q ε h p x w η M G q D cost a hm hq l (f k l) (g k l)
      (C k l) (H k l) c (hf k hk l hl) (hg k hk l hl) (hC k hk l hl) (hH k hk l hl)
      (hfg k hk l hl) (hfwd k hk l hl) (hbwd k hk l hl)
      (z := z) (T := Live₀ (P₀ k l z b))
      (fun u hu => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hu).1).1,(mem_filter.mp hu).2⟩) 0 l.outCost
      (fun u hu => congrArg DartLabel.outCost
        (mem_filter.mp (mem_filter.mp (mem_filter.mp hu).1).1).2.1)
    change (d : ℝ)^l.outLen * (∑ u ∈ P₀ k l z b, ∏ i, V₀ (u i)) ≤ _
    rw [active_sum hd Q ε h p x w η M q a (P₀ k l z b)]
    refine (mul_le_mul_of_nonneg_left hp (by positivity)).trans ?_
    rw [← mul_assoc,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (h1 k hk l hl z b hb) (Real.exp_pos _).le
  · intro k hk l hl z b hb
    have hp := dartCycles_pin hd Q ε h p x w η M G q D cost a hm hq l (f k l) (g k l)
      (C k l) (H k l) c (hf k hk l hl) (hg k hk l hl) (hC k hk l hl) (hH k hk l hl)
      (hfg k hk l hl) (hfwd k hk l hl) (hbwd k hk l hl)
      (z := z) (T := Live₀ (P₁ k l z b))
      (fun u hu => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hu).1).1,(mem_filter.mp hu).2⟩) (Fin.last k) l.inCost
      (fun u hu => congrArg DartLabel.inCost
        (mem_filter.mp (mem_filter.mp (mem_filter.mp hu).1).1).2.1)
    change (d : ℝ)^l.inLen * (∑ u ∈ P₁ k l z b, ∏ i, V₀ (u i)) ≤ _
    rw [active_sum hd Q ε h p x w η M q a (P₁ k l z b)]
    refine (mul_le_mul_of_nonneg_left hp (by positivity)).trans ?_
    rw [← mul_assoc,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (h2 k hk l hl z b hb) (Real.exp_pos _).le

end CritFPTAS.CA1V2J.P16.P16K3.Arrow
end
