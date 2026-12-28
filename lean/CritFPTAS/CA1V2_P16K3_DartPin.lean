import CritFPTAS.CA1V2_P16K3_DartSpine

/-! With the costs and arm lengths fixed, both projections onto an endpoint
key have multiplicity one per cycle. Their total masses therefore agree. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.Arrow
open Finset Function AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words P16 altAgy altAgy.W2
open P16K2Skeptic.DartCX ArrowForest ConcreteC
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
variable {d m k : ℕ}

theorem PortMatch.unique {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t}
    {G : Finset (Finset (CanonPart d x.t))} {z z' : D8.Dart x}
    {u : Fin (k+1) → CanonPart d x.t} {r s : ℕ} {a b a' b' : Key x}
    (ha : PortMatch L x w z (u (Fin.last k)) (u 0) r s a b)
    (hb : PortMatch L x w z' (u (Fin.last k)) (u 0) r s a' b')
    (hs : Spine G k 0 u)
    (hG : ∀ B ∈ G, ∃ c, Context L p x w c ∧ isOpt L p x c ∧
      Cluster.Closed adj (records L p c) B ∧ Cluster.Linked adj B) :
    z = z' ∧ a = a' ∧ b = b' := by
  obtain ⟨B,hB,hu⟩ := hs.block
  obtain ⟨c,hc,ho,hsub,_⟩ := hG B hB
  obtain ⟨_,hk,_,_,_,f,e,hf,he,_,_,hz,hi,hj,hm,hp,_⟩ := ha
  obtain ⟨_,hk',_,_,_,f',e',hf',he',_,_,hz',hi',hj',hm',hp',_⟩ := hb
  have hfe := hc.end_unique ho (hsub.1 (hu _)) hf hf'
  have hee := hc.end_unique ho (hsub.1 (hu _)) he he'
  subst f'
  subst e'
  have hin : Function.Injective (List.map (vEnc : x.V → ℕ)) :=
    List.map_injective_iff.mpr (fun _ _ h => P7K.S1.Geo.vEnc_inj x h)
  refine ⟨hz.symm.trans hz',Sigma.ext (hi.trans hi'.symm) (heq_of_eq (hin (hm.symm.trans hm'))),
    Sigma.ext (hj.trans hj'.symm) (heq_of_eq (hin ?_))⟩
  have hp₀ := List.prefix_iff_eq_take.mp hp
  have hp₁ := List.prefix_iff_eq_take.mp hp'
  rw [List.length_map,(key_spec hk).2.2] at hp₀
  rw [List.length_map,(key_spec hk').2.2] at hp₁
  exact hp₀.trans hp₁.symm

theorem sum_unique_key {ι α : Type*} (S : Finset ι) (T : Finset α)
    (W : ι → ℝ) (R : ι → α → Prop)
    (h : ∀ i ∈ S, ∃! a, a ∈ T ∧ R i a) :
    ∑ a ∈ T, ∑ i ∈ S.filter (fun i => R i a), W i = ∑ i ∈ S, W i := by
  simp_rw [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  obtain ⟨b,⟨hb,hr⟩,he⟩ := h i hi
  refine (sum_eq_single_of_mem b hb ?_).trans (if_pos hr)
  intro a ha hne
  exact if_neg (fun hra => hne (he a ⟨ha,hra⟩))

variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
    (p : Par) (x : Instc d) (w : Word d x.t)
    (η : D6.Sample (plan hd Q ε h) p x) (M : Fin (x.t+1) → ℝ)
    (G : Finset (Finset (CanonPart d x.t))) (q : ℝ)
    (D : Finset (CanonPart d x.t)) (cost : CanonPart d x.t → ℕ) (a : CanonPart d x.t → ℝ)
local notation "L₀" => (plan hd Q ε h)
local notation "V₀" => (dartWeight hd Q ε h p x w η M q a)
local notation "S₀" => (dartSlice hd Q ε h x w G D cost)
local notation "F₀" => (outSum hd Q ε h p x w η M G q D cost a)
local notation "J₀" => (inSum hd Q ε h p x w η M G q D cost a)
local notation "T₀" => (dartSum hd Q ε h p x w η M G q D cost a)

theorem dartSum_marginals
    (hG : ∀ B ∈ G, ∃ c, Context L₀ p x w c ∧ isOpt L₀ p x c ∧
      Cluster.Closed adj (records L₀ p c) B ∧ Cluster.Linked adj B)
    (k : ℕ) (l : DartLabel) (z : D8.Dart x) :
    (∑ b ∈ inKeys x w l.outLen z, F₀ k l z b) = T₀ k l z ∧
    (∑ c ∈ inKeys x w l.inLen z, J₀ k l z c) = T₀ k l z := by
  constructor
  · unfold dartSum outSum
    refine sum_unique_key (S₀ k l z) (inKeys x w l.outLen z)
      (fun u => ∏ i, V₀ (u i)) (fun u b => ∃ c,
      PortMatch L₀ x w z (u (Fin.last k)) (u 0) l.outLen l.inLen b c) ?_
    intro u hu
    obtain ⟨hu,_,b,c,hbc⟩ := mem_filter.mp hu
    refine ⟨b,⟨hbc.2.2.1,c,hbc⟩,?_⟩
    rintro b' ⟨_,c',h'⟩
    exact (PortMatch.unique (u := u) h' hbc (mem_filter.mp hu).2.2.2 hG).2.1
  · unfold dartSum inSum
    refine sum_unique_key (S₀ k l z) (inKeys x w l.inLen z)
      (fun u => ∏ i, V₀ (u i)) (fun u c => ∃ b,
      PortMatch L₀ x w z (u (Fin.last k)) (u 0) l.outLen l.inLen b c) ?_
    intro u hu
    obtain ⟨hu,_,b,c,hbc⟩ := mem_filter.mp hu
    refine ⟨c,⟨hbc.2.2.2.1,b,hbc⟩,?_⟩
    rintro c' ⟨_,b',h'⟩
    exact (PortMatch.unique (u := u) h' hbc (mem_filter.mp hu).2.2.2 hG).2.2

theorem dartSum_total
    (hG : ∀ B ∈ G, ∃ c, Context L₀ p x w c ∧ isOpt L₀ p x c ∧
      Cluster.Closed adj (records L₀ p c) B ∧ Cluster.Linked adj B)
    (k : ℕ) (l : DartLabel) :
    (∑ z, T₀ k l z) = ∑ u ∈ univ.biUnion (S₀ k l), ∏ i, V₀ (u i) := by
  have hdj : (↑(univ : Finset (D8.Dart x)) : Set (D8.Dart x)).PairwiseDisjoint (S₀ k l) := by
    intro z _ z' _ hne
    refine disjoint_left.mpr fun u hu hu' => ?_
    obtain ⟨hu,_,b,c,hbc⟩ := mem_filter.mp hu
    obtain ⟨_,_,b',c',h'⟩ := mem_filter.mp hu'
    exact hne (PortMatch.unique hbc h' (mem_filter.mp hu).2.2.2 hG).1
  exact (sum_biUnion hdj).symm

theorem column_of_pin {ι α : Type*} (S : Finset ι) (T : ι → Finset α)
    (W : ι → α → ℝ) (F : ι → ℝ) {d B C : ℝ} (hB : 0 ≤ B)
    (hW : ∀ i ∈ S, ∀ a ∈ T i, 0 ≤ W i a)
    (hpin : ∀ i ∈ S, ∀ a ∈ T i, d * W i a ≤ B)
    (heq : ∀ i ∈ S, ∑ a ∈ T i, W i a = F i) (hC : ∑ i ∈ S, F i ≤ C) :
    d * (∑ i ∈ S, ∑ a ∈ T i, W i a ^ 2) ≤ B * C := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hC hB)
  rw [mul_sum,mul_sum]
  refine sum_le_sum fun i hi => ?_
  rw [← heq i hi,mul_sum,mul_sum]
  refine sum_le_sum fun a ha => ?_
  rw [sq,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hpin i hi a ha) (hW i hi a ha)

/-- The unintegrated estimates for a cycle require the same total mass,
regardless of which endpoint is fixed. -/
theorem psiLoad_pin
    (R : CanonPart d x.t → CanonPart d x.t → Prop)
    (hw : x.P.live w) (hm : ∀ i, 0 < M i) (hq : 1 ≤ q)
    (hG : ∀ B ∈ G, ∃ c, Context L₀ p x w c ∧ isOpt L₀ p x c ∧
      Cluster.Closed adj (records L₀ p c) B ∧ Cluster.Linked adj B)
    (hR : ∀ B ∈ G, ∀ u ∈ B, ∀ v ∈ B, Parent u v → Scalar u → R u v)
    (hload : ∀ v, ∑ u ∈ D.filter (fun u => R u v), V₀ u ≤ a v)
    (hD : ∀ B ∈ G, B ⊆ D)
    (A B Z : ℕ → DartLabel → ℝ) (c : ℝ) (hc : 0 ≤ c)
    (hA : ∀ k ∈ range D.card, ∀ l ∈ dartLabels x D cost k, 0 ≤ A k l)
    (hB : ∀ k ∈ range D.card, ∀ l ∈ dartLabels x D cost k, 0 ≤ B k l)
    (hZ : ∀ k ∈ range D.card, ∀ l ∈ dartLabels x D cost k,
      (∑ u ∈ univ.biUnion (S₀ k l), ∏ i, V₀ (u i)) ≤ Z k l)
    (h1 : ∀ k ∈ range D.card, ∀ l ∈ dartLabels x D cost k,
      ∀ z, ∀ b ∈ inKeys x w l.outLen z, (d : ℝ)^l.outLen * F₀ k l z b ≤
        A k l * Real.exp (-c * ((l.total - l.outCost : ℕ) : ℝ)))
    (h2 : ∀ k ∈ range D.card, ∀ l ∈ dartLabels x D cost k,
      ∀ z, ∀ b ∈ inKeys x w l.inLen z, (d : ℝ)^l.inLen * J₀ k l z b ≤
        B k l * Real.exp (-c * ((l.total - l.inCost : ℕ) : ℝ))) :
    (∑ z, psiLoad hd Q ε h x G (major hd Q ε h p x w η M) q (Sum.inr z) ^ 2) ≤
      (∑ k ∈ range D.card, ∑ l ∈ dartLabels x D cost k,
        Real.sqrt (Real.sqrt (inPrice d l.outLen * (A k l * Z k l) *
          (inPrice d l.inLen * (B k l * Z k l))) * Real.exp (-c * l.total / 2))) ^ 2 := by
  have hn (k : ℕ) (u : Fin (k+1) → CanonPart d x.t) : 0 ≤ ∏ i, V₀ (u i) :=
    prod_nonneg fun i _ => dartWeight_nonneg hd Q ε h p x w η M q a hm hq (u i)
  have hz (k : ℕ) (hk : k ∈ range D.card) (l : DartLabel) (hl : l ∈ dartLabels x D cost k) :
      0 ≤ Z k l := (sum_nonneg fun u _ => hn k u).trans (hZ k hk l hl)
  have hsum (k : ℕ) (hk : k ∈ range D.card) (l : DartLabel) (hl : l ∈ dartLabels x D cost k) :
      ∑ z, T₀ k l z ≤ Z k l :=
    (dartSum_total hd Q ε h p x w η M G q D cost a hG k l).le.trans (hZ k hk l hl)
  have he := dartSum_marginals hd Q ε h p x w η M G q D cost a hG
  refine psiLoad_inr hd Q ε h p x w η M G q D cost a R hw hm hq hG hR hload hD
    (fun k l => A k l * Z k l) (fun k l => B k l * Z k l) c hc
    (fun k hk l hl => mul_nonneg (hA k hk l hl) (hz k hk l hl))
    (fun k hk l hl => mul_nonneg (hB k hk l hl) (hz k hk l hl)) ?_ ?_
  · intro k hk l hl
    rw [mul_right_comm (A k l)]
    exact column_of_pin univ (inKeys x w l.outLen) (F₀ k l) (T₀ k l)
      (mul_nonneg (hA k hk l hl) (Real.exp_pos _).le)
      (fun _ _ _ _ => sum_nonneg fun u _ => hn k u)
      (fun z _ => h1 k hk l hl z) (fun z _ => (he k l z).1) (hsum k hk l hl)
  · intro k hk l hl
    rw [mul_right_comm (B k l)]
    exact column_of_pin univ (inKeys x w l.inLen) (J₀ k l) (T₀ k l)
      (mul_nonneg (hB k hk l hl) (Real.exp_pos _).le)
      (fun _ _ _ _ => sum_nonneg fun u _ => hn k u)
      (fun z _ => h2 k hk l hl z) (fun z _ => (he k l z).2) (hsum k hk l hl)

end CritFPTAS.CA1V2J.P16.P16K3.Arrow
end
