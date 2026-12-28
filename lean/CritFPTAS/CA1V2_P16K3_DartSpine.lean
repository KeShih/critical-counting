import CritFPTAS.CA1V2_P16K3_DartKeys
import CritFPTAS.CA1V2_P16K3_DartCost
import CritFPTAS.CA1V2_P16K3_ArrowSpineBlock
import CritFPTAS.CA1V2_P16K3_ArrowLoad

/-! Marking an output dart forces a matrix cycle whose closing edge carries
the mark. The first and last records supply the two capped arms. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.Arrow
open Finset Function AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words P16 altAgy altAgy.W2
open P16K2Skeptic.DartCX ArrowForest ConcreteC
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
variable {d m k : ℕ}

def dartMark (x : Instc d) (z : D8.Dart x) (v : CanonPart d x.t) : Prop :=
  z ∈ matDartsRow x v.core

section Cycle
variable {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t}
    {G : Finset (Finset (CanonPart d x.t))} {r : Fin (k+1)}
    {u : Fin (k+1) → CanonPart d x.t} {z : D8.Dart x}

theorem Spine.matrix (hs : Spine G k r u)
    (hG : ∀ B ∈ G, ∃ c, Context L p x w c ∧ isOpt L p x c ∧
      Cluster.Closed adj (records L p c) B ∧ Cluster.Linked adj B)
    (hz : dartMark x z (u 0)) :
    r = 0 ∧ 0 < k ∧ (∀ i, channel (u i) .mat) ∧ Carries x z (u (Fin.last k)) (u 0) := by
  obtain ⟨B,hB,hu⟩ := hs.block
  obtain ⟨c,hc,ho,hb,_⟩ := hG B hB
  obtain ⟨e,he,heq⟩ := mem_outPort.mp hz
  have hm : channel (u 0) .mat := ⟨e,he⟩
  have hsc : ¬ Scalar (u 0) := by
    rintro (h|h) <;> cases hc.channel_unique ho (hb.1 (hu 0)) hm h
  have hr : r = 0 := by
    by_contra hn
    exact hsc (hs.path 0 (lt_of_le_of_ne (Fin.zero_le _) (Ne.symm hn)))
  subst r
  rcases hs.cycle with ⟨_,h⟩|h|⟨hk,h⟩
  · cases hc.channel_unique ho (hb.1 (hu 0)) hm h
  · exact (hsc (h 0 le_rfl)).elim
  have hm' (i : Fin (k+1)) : channel (u i) .mat := h i (Fin.zero_le _)
  obtain ⟨f,hf⟩ := hm' (Fin.last k)
  have hp := hs.edge (Fin.last k)
  simp [ArrowForest.step] at hp
  obtain ⟨_,g,hg,hfg,hq,_⟩ :=
    hc.matrix_link ho (hb.1 (hu _)) (hb.1 (hu _)) hp hf
  have hge := hc.end_unique ho (hb.1 (hu 0)) hg he
  subst g
  exact ⟨rfl,by simpa [Fin.lt_def] using hk,hm',hp,f,e,hf,he,hfg,hq.trans heq,heq⟩

theorem Spine.dart_mass (hs : Spine G k r u) (cost : CanonPart d x.t → ℕ)
    (hG : ∀ B ∈ G, ∃ c, Context L p x w c ∧ isOpt L p x c ∧
      Cluster.Closed adj (records L p c) B ∧ Cluster.Linked adj B)
    (hz : dartMark x z (u 0)) :
    cost (u 0) + cost (u (Fin.last k)) ≤ ∑ i, cost (u i) := by
  have hk := (hs.matrix hG hz).2.1
  have hn : (0 : Fin (k+1)) ≠ Fin.last k := by
    intro he
    exact hk.ne (by simpa using congrArg Fin.val he)
  have hsub : ({0,Fin.last k} : Finset (Fin (k+1))) ⊆ univ := subset_univ _
  simpa only [sum_insert (show (0 : Fin (k+1)) ∉ ({Fin.last k} : Finset _) by simp [hn]),sum_singleton]
    using sum_le_sum_of_subset_of_nonneg (f := fun i => cost (u i)) hsub
      (fun _ _ _ => Nat.zero_le _)

end Cycle

variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
    (p : Par) (x : Instc d) (w : Word d x.t)
    (η : D6.Sample (plan hd Q ε h) p x) (M : Fin (x.t+1) → ℝ)
    (G : Finset (Finset (CanonPart d x.t))) (q : ℝ)

local notation "L₀" => (plan hd Q ε h)
local notation "U₀" => (major hd Q ε h p x w η M)

theorem major_active {v : CanonPart d x.t} (hv : U₀ v ≠ 0)
    {e : D4.Inc d} (he : e ∈ D4.rows v.core.recd) :
    unitFixedRow L₀ p x w hd η (v.core.recd, e) ≠ 0 := by
  intro hz
  have hm : (v.core.recd,e) ∈ P7.ordered x [v.core] :=
    List.mem_flatMap.mpr ⟨_,List.mem_singleton_self _,List.mem_map_of_mem he⟩
  apply hv
  rw [major_eq,List.prod_eq_zero (List.mem_map.mpr ⟨_,hm,by simp [rowMajor,hz]⟩),mul_zero,zero_mul]

def dartWeight (a : CanonPart d x.t → ℝ) (v : CanonPart d x.t) :=
  U₀ v * q ^ (sites L₀ v).card * Real.exp (a v)

local notation "V₀" => (dartWeight hd Q ε h p x w η M q)

theorem dartWeight_nonneg (a : CanonPart d x.t → ℝ) (hm : ∀ i, 0 < M i)
    (hq : 1 ≤ q) (v : CanonPart d x.t) : 0 ≤ V₀ a v :=
  mul_nonneg (mul_nonneg (major_nonneg hd Q ε h p x w η M hm v)
    (pow_nonneg (zero_le_one.trans hq) _)) (Real.exp_pos _).le

theorem psiLoad_dart (D : Finset (CanonPart d x.t))
    (R : CanonPart d x.t → CanonPart d x.t → Prop) (a : CanonPart d x.t → ℝ)
    (hm : ∀ i, 0 < M i) (hq : 1 ≤ q)
    (hG : ∀ B ∈ G, ∃ c, Context L₀ p x w c ∧ isOpt L₀ p x c ∧
      Cluster.Closed adj (records L₀ p c) B ∧ Cluster.Linked adj B)
    (hR : ∀ B ∈ G, ∀ u ∈ B, ∀ v ∈ B, Parent u v → Scalar u → R u v)
    (hload : ∀ v, ∑ u ∈ D.filter (fun u => R u v), V₀ a u ≤ a v)
    (hD : ∀ B ∈ G, B ⊆ D) (z : D8.Dart x) :
    psiLoad hd Q ε h x G U₀ q (Sum.inr z) ≤
      ∑ k ∈ range D.card, ∑ u ∈ menu D (dartMark x z) (Spine G) k 0, ∏ i, V₀ a (u i) := by
  have hn := major_nonneg hd Q ε h p x w η M hm
  apply (psiLoad_le hd Q ε h x G U₀ q hn hq (Sum.inr z)).trans
  have he (u : CanonPart d x.t) : Sum.inr z ∈ extended L₀ x u ↔ dartMark x z u := by
    simp [extended,sites',dartMark]
  simp_rw [he]
  refine (spine_sum D G R (fun v => U₀ v * q ^ (sites L₀ v).card) a (dartMark x z) hG hR
    (fun u _ => mul_nonneg (hn u) (pow_nonneg (zero_le_one.trans hq) _)) hload hD).trans ?_
  refine sum_le_sum fun k _ => ?_
  refine (sum_eq_single_of_mem 0 (mem_univ _) ?_).le
  intro r _ hr
  refine sum_eq_zero fun u hu => ?_
  obtain ⟨_,_,hz,hs⟩ := mem_filter.mp hu
  exact (hr (hs.matrix hG hz).1).elim

/-- Incidences used by the two column estimates. The first key is the full
output arm and the second is a simple input prefix. -/
def PortMatch (L : Plan d) (x : Instc d) (w : Word d x.t) (z : D8.Dart x)
    (u v : CanonPart d x.t) (r s : ℕ) (a b : Key x) : Prop :=
  a ∈ keys x w r ∧ b ∈ keys x w s ∧ a ∈ inKeys x w r z ∧ b ∈ inKeys x w s z ∧
  meeting x w (L.block.Dc+1) a b ∧
  ∃ f e, MatrixEnd u f ∧ MatrixEnd v e ∧ f.2.rcv = some e.2.rid ∧
    inPort x f = z ∧ outPort x e = z ∧ a.1 = e.1.pos ∧ b.1 = f.1.pos ∧
    D4.mainLeg e.1 = a.2.map vEnc ∧ b.2.map vEnc <+: D4.testLeg f.1 ∧
    P22.K.A2.CX.lastSite x (D4.testLeg f.1) = b.2.getLast?.getD x.P.root

theorem Spine.dart_keys (a : CanonPart d x.t → ℝ) (hw : x.P.live w)
    (hG : ∀ B ∈ G, ∃ c, Context L₀ p x w c ∧ isOpt L₀ p x c ∧
      Cluster.Closed adj (records L₀ p c) B ∧ Cluster.Linked adj B)
    {z : D8.Dart x} {u : Fin (k+1) → CanonPart d x.t}
    (hs : Spine G k 0 u) (hz : dartMark x z (u 0))
    (hn : (∏ i, V₀ a (u i)) ≠ 0) :
    ∃ r ∈ range (Fintype.card x.V), ∃ s ∈ range (Fintype.card x.V),
      ∃ b c, PortMatch L₀ x w z (u (Fin.last k)) (u 0) r s b c := by
  obtain ⟨B,hB,hu⟩ := hs.block
  obtain ⟨c,hc,ho,hb,_⟩ := hG B hB
  obtain ⟨hp,f,e,hf,he,hfe,hi,hout⟩ := (hs.matrix hG hz).2.2.2
  have hn' (i) : U₀ (u i) ≠ 0 := by
    intro hz'
    apply hn
    exact prod_eq_zero (mem_univ i) (by simp [dartWeight,hz'])
  obtain ⟨r,hr,s,hs',b,hb',d,hd',hi₁,hi₂,hm,rest⟩ :=
    hc.contact_keys hd η (le_trans (by decide : 1 ≤ 4) (D0.stopSlope_ge hd)) rfl ho hw
      (hb.1 (hu (Fin.last k))) (hb.1 (hu 0)) hp hf he hout
      (major_active hd Q ε h p x w η M (hn' _) hf.1.1)
      (major_active hd Q ε h p x w η M (hn' _) he.1.1)
  exact ⟨r,hr,s,hs',b,d,hb',hd',hi₁,hi₂,hm,f,e,hf,he,hfe,hi,hout,rest⟩

structure DartLabel where
  total : ℕ
  outCost : ℕ
  inCost : ℕ
  outLen : ℕ
  inLen : ℕ

def dartLabel (cost : CanonPart d x.t → ℕ) (u : Fin (k+1) → CanonPart d x.t)
    (r s : ℕ) : DartLabel :=
  ⟨∑ i, cost (u i),cost (u 0),cost (u (Fin.last k)),r,s⟩

variable (D : Finset (CanonPart d x.t)) (cost : CanonPart d x.t → ℕ)

def dartLabels (k : ℕ) : Finset DartLabel :=
  ((Fintype.piFinset fun _ : Fin (k+1) => D).biUnion fun u =>
    ((range (Fintype.card x.V)) ×ˢ (range (Fintype.card x.V))).image fun rs =>
      dartLabel x cost u rs.1 rs.2).filter fun l => l.outCost + l.inCost ≤ l.total

def dartSlice (k : ℕ) (l : DartLabel) (z : D8.Dart x) :=
  (menu D (dartMark x z) (Spine G) k 0).filter fun u =>
    dartLabel x cost u l.outLen l.inLen = l ∧
    ∃ b c, PortMatch L₀ x w z (u (Fin.last k)) (u 0) l.outLen l.inLen b c

/-- A finite cover may count the same path more than once. -/
theorem sum_cover {ι α : Type*} (S : Finset ι) (K : Finset α)
    (W : ι → ℝ) (T : α → Finset ι)
    (hW : ∀ i, 0 ≤ W i) (hT : ∀ i ∈ S, W i ≠ 0 → ∃ a ∈ K, i ∈ T a) :
    ∑ i ∈ S, W i ≤ ∑ a ∈ K, ∑ i ∈ T a, W i := by
  classical
  calc
    _ = ∑ i ∈ S.filter (fun i => W i ≠ 0), W i := by
      rw [sum_filter]
      refine sum_congr rfl fun i _ => ?_
      split
      · rfl
      exact (not_not.mp (by assumption))
    _ ≤ ∑ i ∈ K.biUnion T, W i := by
      apply sum_le_sum_of_subset_of_nonneg _ (fun i _ _ => hW i)
      exact fun i hi => mem_biUnion.mpr (hT i (mem_filter.mp hi).1 (mem_filter.mp hi).2)
    _ ≤ _ := SCArms.N.geo_cnt_sum_biUnion_le _ T W hW

local notation "S₀" => (dartSlice hd Q ε h x w G D cost)

theorem psiLoad_dart_slices
    (R : CanonPart d x.t → CanonPart d x.t → Prop) (a : CanonPart d x.t → ℝ)
    (hw : x.P.live w) (hm : ∀ i, 0 < M i) (hq : 1 ≤ q)
    (hG : ∀ B ∈ G, ∃ c, Context L₀ p x w c ∧ isOpt L₀ p x c ∧
      Cluster.Closed adj (records L₀ p c) B ∧ Cluster.Linked adj B)
    (hR : ∀ B ∈ G, ∀ u ∈ B, ∀ v ∈ B, Parent u v → Scalar u → R u v)
    (hload : ∀ v, ∑ u ∈ D.filter (fun u => R u v), V₀ a u ≤ a v)
    (hD : ∀ B ∈ G, B ⊆ D) (z : D8.Dart x) :
    psiLoad hd Q ε h x G U₀ q (Sum.inr z) ≤
      ∑ k ∈ range D.card, ∑ l ∈ dartLabels x D cost k,
        ∑ u ∈ S₀ k l z, ∏ i, V₀ a (u i) := by
  refine (psiLoad_dart hd Q ε h p x w η M G q D R a hm hq hG hR hload hD z).trans ?_
  refine sum_le_sum fun k _ => sum_cover _ _ _ (fun l => S₀ k l z)
    (fun u => prod_nonneg fun i _ => dartWeight_nonneg hd Q ε h p x w η M q a hm hq (u i)) ?_
  intro u hu hn
  obtain ⟨hd',_,hz,hs⟩ := mem_filter.mp hu
  obtain ⟨r,hr,s,hs',b,c,hbc⟩ := Spine.dart_keys hd Q ε h p x w η M G q a hw hG hs hz hn
  exact ⟨dartLabel x cost u r s,
    mem_filter.mpr ⟨mem_biUnion.mpr ⟨u,hd',mem_image.mpr
      ⟨(r,s),mem_product.mpr ⟨hr,hs'⟩,rfl⟩⟩,hs.dart_mass cost hG hz⟩,
    mem_filter.mpr ⟨hu,rfl,b,c,hbc⟩⟩

variable (a : CanonPart d x.t → ℝ)
def dartSum (k : ℕ) (l : DartLabel) (z : D8.Dart x) :=
  ∑ u ∈ S₀ k l z, ∏ i, V₀ a (u i)

def outSum (k : ℕ) (l : DartLabel) (z : D8.Dart x) (b : Key x) :=
  ∑ u ∈ (S₀ k l z).filter (fun u => ∃ c,
    PortMatch L₀ x w z (u (Fin.last k)) (u 0) l.outLen l.inLen b c), ∏ i, V₀ a (u i)

def inSum (k : ℕ) (l : DartLabel) (z : D8.Dart x) (c : Key x) :=
  ∑ u ∈ (S₀ k l z).filter (fun u => ∃ b,
    PortMatch L₀ x w z (u (Fin.last k)) (u 0) l.outLen l.inLen b c), ∏ i, V₀ a (u i)

local notation "F₀" => (outSum hd Q ε h p x w η M G q D cost a)
local notation "J₀" => (inSum hd Q ε h p x w η M G q D cost a)
local notation "T₀" => (dartSum hd Q ε h p x w η M G q D cost a)

/-- Reduction to the two fixed-arm square estimates. Both apply to the
same cycle family, with the same length and cost labels. -/
theorem dartSum_sq (hw : x.P.live w) (hm : ∀ i, 0 < M i) (hq : 1 ≤ q)
    {l : DartLabel} (hl : l ∈ dartLabels x D cost k)
    {A B c : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hc : 0 ≤ c)
    (h1 : (d : ℝ)^l.outLen * (∑ z, ∑ b ∈ inKeys x w l.outLen z, F₀ k l z b ^ 2) ≤
      A * Real.exp (-c * ((l.total - l.outCost : ℕ) : ℝ)))
    (h2 : (d : ℝ)^l.inLen * (∑ z, ∑ b ∈ inKeys x w l.inLen z, J₀ k l z b ^ 2) ≤
      B * Real.exp (-c * ((l.total - l.inCost : ℕ) : ℝ))) :
    ∑ z, T₀ k l z ^ 2 ≤ Real.sqrt (inPrice d l.outLen * A * (inPrice d l.inLen * B)) *
      Real.exp (-c * l.total / 2) := by
  have hw' (u : Fin (k+1) → CanonPart d x.t) : 0 ≤ ∏ i, V₀ a (u i) :=
    prod_nonneg fun i _ => dartWeight_nonneg hd Q ε h p x w η M q a hm hq (u i)
  refine dart_columns hd x w hw univ (T₀ k l) l.outLen l.inLen (F₀ k l) (J₀ k l)
    (fun z _ => sum_nonneg fun u _ => hw' u) ?_ ?_ hA hB hc (mem_filter.mp hl).2 h1 h2
  · intro z _
    unfold dartSum outSum
    refine sum_cover _ _ _ _ hw' ?_
    intro u hu _
    obtain ⟨_,b,c,hbc⟩ := (mem_filter.mp hu).2
    exact ⟨b,hbc.2.2.1,mem_filter.mpr ⟨hu,c,hbc⟩⟩
  · intro z _
    unfold dartSum inSum
    refine sum_cover _ _ _ _ hw' ?_
    intro u hu _
    obtain ⟨_,b,c,hbc⟩ := (mem_filter.mp hu).2
    exact ⟨c,hbc.2.2.2.1,mem_filter.mpr ⟨hu,b,hbc⟩⟩

/-- All output-dart loads, summed over the actual common archive. -/
theorem psiLoad_inr
    (R : CanonPart d x.t → CanonPart d x.t → Prop)
    (hw : x.P.live w) (hm : ∀ i, 0 < M i) (hq : 1 ≤ q)
    (hG : ∀ B ∈ G, ∃ c, Context L₀ p x w c ∧ isOpt L₀ p x c ∧
      Cluster.Closed adj (records L₀ p c) B ∧ Cluster.Linked adj B)
    (hR : ∀ B ∈ G, ∀ u ∈ B, ∀ v ∈ B, Parent u v → Scalar u → R u v)
    (hload : ∀ v, ∑ u ∈ D.filter (fun u => R u v), V₀ a u ≤ a v)
    (hD : ∀ B ∈ G, B ⊆ D)
    (A B : ℕ → DartLabel → ℝ) (c : ℝ) (hc : 0 ≤ c)
    (hA : ∀ k ∈ range D.card, ∀ l ∈ dartLabels x D cost k, 0 ≤ A k l)
    (hB : ∀ k ∈ range D.card, ∀ l ∈ dartLabels x D cost k, 0 ≤ B k l)
    (h1 : ∀ k ∈ range D.card, ∀ l ∈ dartLabels x D cost k,
      (d : ℝ)^l.outLen * (∑ z, ∑ b ∈ inKeys x w l.outLen z, F₀ k l z b ^ 2) ≤
        A k l * Real.exp (-c * ((l.total - l.outCost : ℕ) : ℝ)))
    (h2 : ∀ k ∈ range D.card, ∀ l ∈ dartLabels x D cost k,
      (d : ℝ)^l.inLen * (∑ z, ∑ b ∈ inKeys x w l.inLen z, J₀ k l z b ^ 2) ≤
        B k l * Real.exp (-c * ((l.total - l.inCost : ℕ) : ℝ))) :
    ∑ z, psiLoad hd Q ε h x G U₀ q (Sum.inr z) ^ 2 ≤
      (∑ k ∈ range D.card, ∑ l ∈ dartLabels x D cost k,
        Real.sqrt (Real.sqrt (inPrice d l.outLen * A k l * (inPrice d l.inLen * B k l)) *
          Real.exp (-c * l.total / 2))) ^ 2 := by
  let C (k : ℕ) (l : DartLabel) :=
    Real.sqrt (Real.sqrt (inPrice d l.outLen * A k l * (inPrice d l.inLen * B k l)) *
      Real.exp (-c * l.total / 2))
  have hp (k : ℕ) (hk : k ∈ range D.card) :
      ∑ z, (∑ l ∈ dartLabels x D cost k, T₀ k l z) ^ 2 ≤
        (∑ l ∈ dartLabels x D cost k, C k l) ^ 2 * 1 := by
    refine combine _ _ (T₀ k) (C k) zero_le_one (fun _ _ => Real.sqrt_nonneg _) ?_
    intro l hl
    unfold C
    rw [mul_one,Real.sq_sqrt (by positivity)]
    exact dartSum_sq hd Q ε h p x w η M G q D cost a hw hm hq hl
      (hA k hk l hl) (hB k hk l hl) hc (h1 k hk l hl) (h2 k hk l hl)
  have ht := combine (range D.card) univ (fun k z => ∑ l ∈ dartLabels x D cost k, T₀ k l z)
    (fun k => ∑ l ∈ dartLabels x D cost k, C k l) zero_le_one
    (fun _ _ => sum_nonneg fun _ _ => Real.sqrt_nonneg _) hp
  rw [mul_one] at ht
  refine le_trans (sum_le_sum fun z _ => pow_le_pow_left₀
    (psiLoad_nonneg hd Q ε h x G U₀ q (major_nonneg hd Q ε h p x w η M hm) hq (Sum.inr z))
    (psiLoad_dart_slices hd Q ε h p x w η M G q D cost R a hw hm hq hG hR hload hD z) 2) ht

end CritFPTAS.CA1V2J.P16.P16K3.Arrow
end
