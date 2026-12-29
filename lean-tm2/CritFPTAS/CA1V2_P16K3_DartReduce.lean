import CritFPTAS.CA1V2_P16K3_DartRaw

/-! Row and pair bounds on the projected matrix cycles. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.Arrow
open Finset Function AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words P16 altAgy altAgy.W2
open P16K2Skeptic.DartCX ArrowForest ConcreteC P7K.S2w MatJoint
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
variable {d m k t : ℕ}


section Column
variable (hd : 2 ≤ d) (x : Instc d) (w : Word d x.t) (D : Finset (D4.Inc d))
include hd in
/-- A keywise estimate on one side gives a uniform conditional sum by
the capped column estimate, even if some records have multiple keys. -/
theorem raw_column (hw : x.P.live w) (T : Finset (D4.Inc d))
    (K : Key x → D4.Inc d → Prop) (v : D4.Inc d → ℝ) (B : ℕ → ℝ)
    (hv : ∀ t, 0 ≤ v t) (hb : ∀ r, 0 ≤ B r)
    (ht : T.Nonempty → ∃ z, ∀ t ∈ T,
      ∃ r ∈ range (Fintype.card x.V), ∃ b ∈ inKeys x w r z,
        b ∈ keys x w r ∧ t ∈ D ∧ K b t)
    (hk : ∀ r ∈ range (Fintype.card x.V), ∀ b ∈ keys x w r,
      (∑ t ∈ D.filter (K b), v t) ≤ B r * nominal d r) :
    (∑ t ∈ T, v t) ≤ ∑ r ∈ range (Fintype.card x.V), B r * inPrice d r := by
  by_cases hn : T.Nonempty
  · obtain ⟨z,hz⟩ := ht hn
    let T' (r : ℕ) := D.filter fun t =>
      ∃ b ∈ inKeys x w r z, b ∈ keys x w r ∧ K b t
    refine (sum_cover T (range (Fintype.card x.V)) v T' hv ?_).trans ?_
    · intro t ht _
      obtain ⟨r,hr,b,hb,hb',hd,hk⟩ := hz t ht
      exact ⟨r,hr,mem_filter.mpr ⟨hd,b,hb,hb',hk⟩⟩
    refine sum_le_sum fun r hr => ?_
    let S := (inKeys x w r z).filter fun b => b ∈ keys x w r
    refine (sum_cover (T' r) S v (fun b => D.filter (K b)) hv ?_).trans ?_
    · intro t ht _
      obtain ⟨hd,b,hb,hb',hk⟩ := mem_filter.mp ht
      exact ⟨b,mem_filter.mpr ⟨hb,hb'⟩,mem_filter.mpr ⟨hd,hk⟩⟩
    refine (sum_le_sum (fun b hb => hk r hr b (mem_filter.mp hb).2)).trans ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left ((sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun _ _ _ => nominal_nn _ _)).trans (in_column hd x w hw r z)) (hb r)
  rw [not_nonempty_iff_eq_empty.mp hn,sum_empty]
  exact sum_nonneg fun r _ => mul_nonneg (hb r) (inPrice_nn _ _)

include hd in
theorem raw_pair (hw : x.P.live w) (N r s : ℕ)
    (S : Finset (D4.Inc d × D4.Inc d))
    (D₁ D₂ : Finset (D4.Inc d))
    (v : D4.Inc d → ℝ) (hv : ∀ t, 0 ≤ v t)
    (A B : ℝ) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hS : ∀ t ∈ S, ∃ a ∈ keys x w r, ∃ b ∈ keys x w s, meeting x w N a b ∧
      t.1 ∈ D₁ ∧ t.2 ∈ D₂ ∧ matPrefix x true a t.2 ∧ matPrefix x false b t.1)
    (hout : ∀ a ∈ keys x w r, (∑ t ∈ D₂.filter (matPrefix x true a), v t) ≤ A * nominal d r)
    (hin : ∀ b ∈ keys x w s, (∑ t ∈ D₁.filter (matPrefix x false b), v t) ≤ B * nominal d s) :
    (∑ p ∈ S, v p.1 * v p.2) ≤ A * B * (countPrice d N r s * graphZ x w) := by
  let H (ab : Key x × Key x) :=
    if meeting x w N ab.1 ab.2 then
      D₁.filter (matPrefix x false ab.2) ×ˢ D₂.filter (matPrefix x true ab.1)
    else ∅
  refine (sum_cover S (keys x w r ×ˢ keys x w s) (fun p => v p.1 * v p.2) H
    (fun t => mul_nonneg (hv _) (hv _)) ?_).trans ?_
  · intro t ht _
    obtain ⟨a,ha,b,hb,hm,h₁,h₂,ho,hi⟩ := hS t ht
    refine ⟨(a,b),mem_product.mpr ⟨ha,hb⟩,?_⟩
    unfold H
    rw [if_pos hm]
    exact mem_product.mpr ⟨mem_filter.mpr ⟨h₁,hi⟩,mem_filter.mpr ⟨h₂,ho⟩⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (pair_count hd x w hw N r s) (mul_nonneg ha hb))
  rw [sum_product,mul_sum]
  refine sum_le_sum fun a ha' => ?_
  rw [mul_sum]
  refine sum_le_sum fun b hb' => ?_
  by_cases hm : meeting x w N a b
  · simp only [H,if_pos hm,sum_product,← mul_sum,← sum_mul]
    rw [mul_mul_mul_comm A B,mul_comm]
    exact mul_le_mul (hout a ha') (hin b hb') (sum_nonneg fun _ _ => hv _)
      (mul_nonneg ha (nominal_nn _ _))
  simp [H,hm]

end Column

variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
    (p : Par) (x : Instc d) (w : Word d x.t)
    (η : D6.Sample (plan hd Q ε h) p x) (M : Fin (x.t+1) → ℝ)
    (G : Finset (Finset (CanonPart d x.t))) (q : ℝ)
    (D : Finset (CanonPart d x.t)) (a : CanonPart d x.t → ℝ)
local notation "L₀" => (plan hd Q ε h)
local notation "V₀" => (dartWeight hd Q ε h p x w η M q a)
local notation "K₀" => (fun u : CanonPart d x.t => matLength (matCode u))
local notation "Live₀" => (activeCycles hd Q ε h p x w η M)
local notation "X₀" => (fun k l => Live₀ (dartCycles hd Q ε h x w G D K₀ k l))

local notation "T₀" => (matMenu hd Q ε h x w D)


local notation "Y₀" => (fun k l => Finset.image matVector (X₀ k l))
local notation "P₀" => (outCycles hd Q ε h x w G D K₀)
local notation "P₁" => (inCycles hd Q ε h x w G D K₀)
theorem raw_label_pair (hw : x.P.live w)
    (hG : ∀ B ∈ G, ∃ c, Context L₀ p x w c ∧ isOpt L₀ p x c ∧
      Cluster.Closed adj (records L₀ p c) B ∧ Cluster.Linked adj B)
    (l : DartLabel) (v : D4.Inc d → ℝ) (hv : ∀ t, 0 ≤ v t)
    (A B : ℝ) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hout : ∀ a ∈ keys x w l.outLen,
      (∑ t ∈ ((T₀).filter fun t => matLength t = l.outCost).filter (matPrefix x true a), v t) ≤
        A * nominal d l.outLen)
    (hin : ∀ b ∈ keys x w l.inLen,
      (∑ t ∈ ((T₀).filter fun t => matLength t = l.inCost).filter (matPrefix x false b), v t) ≤
        B * nominal d l.inLen) :
    (∑ t ∈ (Y₀ k l).image (fun u => (u (Fin.last k),u 0)), v t.1 * v t.2) ≤
      A * B * (countPrice d ((L₀).block.Dc+1) l.outLen l.inLen * graphZ x w) := by
  refine raw_pair hd x w hw _ _ _ _ _ _ v hv A B ha hb ?_ hout hin
  intro t ht
  obtain ⟨y,hy,rfl⟩ := mem_image.mp ht
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hy
  obtain ⟨_,_,hS⟩ := mem_biUnion.mp (mem_filter.mp hu).1
  obtain ⟨_,hl,a,b,hp⟩ := mem_filter.mp hS
  have hm (j) := (raw_active hd Q ε h p x w η M G D hG hu j).2
  exact ⟨a,hp.1,b,hp.2.1,hp.2.2.2.2.1,
    mem_filter.mpr ⟨(hm _).1,congrArg DartLabel.inCost hl⟩,
    mem_filter.mpr ⟨(hm _).1,congrArg DartLabel.outCost hl⟩,
    (mat_main (hm _).2.2 hp.rows.1).1,mat_test (hm _).2.2 hp.rows.2⟩

theorem raw_label_out (hG : ∀ B ∈ G, ∃ c, Context L₀ p x w c ∧ isOpt L₀ p x c ∧
      Cluster.Closed adj (records L₀ p c) B ∧ Cluster.Linked adj B)
    (l : DartLabel) (z : D8.Dart x) (b : Key x)
    (v : D4.Inc d → ℝ) (hv : ∀ t, 0 ≤ v t)
    (A : ℝ) (ha : 0 ≤ A)
    (hout : ∀ a ∈ keys x w l.outLen,
      (∑ t ∈ ((T₀).filter fun t => matLength t = l.outCost).filter (matPrefix x true a), v t) ≤
        A * nominal d l.outLen) :
    (d : ℝ)^l.outLen * (∑ t ∈ ((Live₀ (P₀ k l z b)).image matVector).image (fun u => u 0), v t) ≤ A := by
  by_cases hb : b ∈ keys x w l.outLen
  · refine nominal_sum hd _ _ _ v hv A ?_ (hout b hb)
    intro t ht
    obtain ⟨y,hy,rfl⟩ := mem_image.mp ht
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hy
    obtain ⟨hs,c,hp⟩ := mem_filter.mp (mem_filter.mp hu).1
    have hx : u ∈ X₀ k l := mem_filter.mpr
      ⟨mem_biUnion.mpr ⟨z,mem_univ _,hs⟩,(mem_filter.mp hu).2⟩
    have hm := (raw_active hd Q ε h p x w η M G D hG hx 0).2
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hm.1,congrArg DartLabel.outCost
      (mem_filter.mp hs).2.1⟩,(mat_main hm.2.2 hp.rows.1).1⟩
  have he : P₀ k l z b = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun u hu => ?_
    obtain ⟨_,_,hp⟩ := mem_filter.mp hu
    exact hb hp.1
  simpa [he,activeCycles] using ha

theorem raw_label_in (hG : ∀ B ∈ G, ∃ c, Context L₀ p x w c ∧ isOpt L₀ p x c ∧
      Cluster.Closed adj (records L₀ p c) B ∧ Cluster.Linked adj B)
    (l : DartLabel) (z : D8.Dart x) (b : Key x)
    (v : D4.Inc d → ℝ) (hv : ∀ t, 0 ≤ v t)
    (B : ℝ) (hb : 0 ≤ B)
    (hin : ∀ a ∈ keys x w l.inLen,
      (∑ t ∈ ((T₀).filter fun t => matLength t = l.inCost).filter (matPrefix x false a), v t) ≤
        B * nominal d l.inLen) :
    (d : ℝ)^l.inLen * (∑ t ∈ ((Live₀ (P₁ k l z b)).image matVector).image (fun u => u (Fin.last k)), v t) ≤ B := by
  by_cases hc : b ∈ keys x w l.inLen
  · refine nominal_sum hd _ _ _ v hv B ?_ (hin b hc)
    intro t ht
    obtain ⟨y,hy,rfl⟩ := mem_image.mp ht
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hy
    obtain ⟨hs,c,hp⟩ := mem_filter.mp (mem_filter.mp hu).1
    have hx : u ∈ X₀ k l := mem_filter.mpr
      ⟨mem_biUnion.mpr ⟨z,mem_univ _,hs⟩,(mem_filter.mp hu).2⟩
    have hm := (raw_active hd Q ε h p x w η M G D hG hx (Fin.last k)).2
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hm.1,congrArg DartLabel.inCost
      (mem_filter.mp hs).2.1⟩,mat_test hm.2.2 hp.rows.2⟩
  have he : P₁ k l z b = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun u hu => ?_
    obtain ⟨_,_,hp⟩ := mem_filter.mp hu
    exact hc hp.2.1
  simpa [he,activeCycles] using hb

end CritFPTAS.CA1V2J.P16.P16K3.Arrow
end
