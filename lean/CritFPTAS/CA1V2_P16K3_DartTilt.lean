import CritFPTAS.CA1V2_P16K3_DartReduce

/-! Directional bounds for a whole projected cycle, or a cycle with one fixed port. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.Arrow
open Finset Function AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words P16 altAgy altAgy.W2
open P16K2Skeptic.DartCX ArrowForest ConcreteC P7K.S2w MatJoint
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
variable {d m k t : ℕ}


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

local notation "S₀" => (dartSlice hd Q ε h x w G D K₀)
local notation "X₁" => (fun k l => dartCycles hd Q ε h x w G D K₀ k l)
section Sums
variable (hG : ∀ B ∈ G, ∃ c, Context (plan hd Q ε h) p x w c ∧ isOpt (plan hd Q ε h) p x c ∧
      Cluster.Closed adj (records (plan hd Q ε h) p c) B ∧ Cluster.Linked adj B)
    (hm : ∀ i, 0 < M i) (hq : 1 ≤ q)
    (v : D4.Inc d → ℝ) (hv : ∀ t, 0 ≤ v t)
    (hrow : ∀ e ∈ matMenu hd Q ε h x w D, ∀ j,
      (∑ u ∈ D.filter (fun u => Terminal u.core.recd (matRestore j e)),
        dartWeight hd Q ε h p x w η M q a u) ≤ v e)
    (l : DartLabel) (f g : D4.Inc d → ℝ) (C R c : ℝ)
    (hf : ∀ t, 0 ≤ f t) (hg : ∀ t, 0 ≤ g t) (hC : 0 ≤ C) (hR : 0 ≤ R)
    (hfg : ∀ e, v e ^ 2 * Real.exp (2*c*(matLength e : ℝ)) ≤ f e * g e)
    (hfwd : ∀ i, ∀ t, ∑ b ∈ G6.after ((activeCycles hd Q ε h p x w η M (dartCycles hd Q ε h x w G D
      (fun u => matLength (matCode u)) k l)).image matVector) i (step 0 i) t, f b ≤ C)
    (hbwd : ∀ i, ∀ t, ∑ b ∈ G6.after ((activeCycles hd Q ε h p x w η M (dartCycles hd Q ε h x w G D
      (fun u => matLength (matCode u)) k l)).image matVector) (step 0 i) i t, g b ≤ R)

include hG hm hq hv hrow hf hg hC hR hfg hfwd hbwd

theorem raw_cycle_l1 (hc : 0 ≤ c) :
    (∑ u ∈ X₀ k l, ∏ i, V₀ (u i)) ≤
    (∑ t ∈ (Y₀ k l).image (fun u => (u (Fin.last k),u 0)), v t.1 * v t.2) *
      Real.sqrt (C ^ (k-1) * R ^ (k-1)) := by
  refine (raw_project hd Q ε h p x w η M G q D a hG hm hq v hrow
    (Subset.refl (X₀ k l))).trans ?_
  by_cases hs : (X₀ k l).Nonempty
  · obtain ⟨u,hu⟩ := hs
    have hk := (dartCycles_matrix hd Q ε h p x w G D K₀ hG (mem_filter.mp hu).1).1
    have hn : Fin.last k ≠ (0 : Fin (k+1)) := by
      intro he
      exact hk.ne' (by simpa using congrArg Fin.val he)
    have ht := G6.weighted_pair (Y₀ k l) v f g hv hf hg _ (G6.step_crosses k) C R hC hR
      (fun j _ e => e ▸ hfwd j) (fun j _ e => e ▸ hbwd j) hn (fun u _ i =>
        le_trans (le_mul_of_one_le_right (sq_nonneg _) (Real.one_le_exp_iff.mpr
          (show 0 ≤ 2*c*(matLength (u i) : ℝ) by positivity))) (hfg (u i)))
    simpa [show k+1-2 = k-1 by omega] using ht
  rw [not_nonempty_iff_eq_empty.mp hs,image_empty,sum_empty]
  exact mul_nonneg (sum_nonneg fun _ _ => mul_nonneg (hv _) (hv _)) (Real.sqrt_nonneg _)

theorem raw_cycle_pin {z : D8.Dart x} {T : Finset (Fin (k+1) → CanonPart d x.t)}
    (ht : T ⊆ Live₀ (S₀ k l z)) (i : Fin (k+1)) (t : ℕ)
    (hi : ∀ u ∈ T, matLength (matCode (u i)) = t) :
    (∑ u ∈ T, ∏ j, V₀ (u j)) ≤
    (∑ b ∈ (T.image matVector).image (fun u => u i), v b) * Real.sqrt (C ^ k * R ^ k) *
      Real.exp (-c * ((l.total - t : ℕ) : ℝ)) := by
  have hy : T ⊆ X₀ k l := fun u hu => mem_filter.mpr
    ⟨mem_biUnion.mpr ⟨z,mem_univ z,(mem_filter.mp (ht hu)).1⟩,(mem_filter.mp (ht hu)).2⟩
  refine (raw_project hd Q ε h p x w η M G q D a hG hm hq v hrow hy).trans ?_
  have ht' (y) (hY : y ∈ T.image matVector) :
      (∑ j, matLength (y j)) - matLength (y i) = l.total - t := by
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hY
    exact congrArg₂ Nat.sub (congrArg DartLabel.total
      (mem_filter.mp (mem_filter.mp (ht hu)).1).2.1) (hi u hu)
  have hp := G6.weighted_pin (Y₀ k l) v f g hv hf hg _ (G6.step_crosses k) C R hC hR
    (fun j _ e => e ▸ hfwd j) (fun j _ e => e ▸ hbwd j)
    (image_subset_image hy) i matLength (l.total - t) c ht' (fun _ _ _ => hfg _)
  simpa using hp

end Sums


theorem psiLoad_raw
    (R : CanonPart d x.t → CanonPart d x.t → Prop)
    (hw : x.P.live w) (hm : ∀ i, 0 < M i) (hq : 1 ≤ q)
    (hG : ∀ B ∈ G, ∃ c, Context L₀ p x w c ∧ isOpt L₀ p x c ∧
      Cluster.Closed adj (records L₀ p c) B ∧ Cluster.Linked adj B)
    (hR : ∀ B ∈ G, ∀ u ∈ B, ∀ v ∈ B, Parent u v → Scalar u → R u v)
    (hload : ∀ v, ∑ u ∈ D.filter (fun u => R u v), V₀ u ≤ a v)
    (hD : ∀ B ∈ G, B ⊆ D)
    (P β c ρ τ : ℝ) (hp : 0 ≤ P) (hb : 0 ≤ β) (hρ : 0 < ρ)
    (ht : 0 ≤ τ) (ht' : τ < 1) (hgap : 2*β ≤ c/2 - 2*ρ)
    (v : D4.Inc d → ℝ) (hv : ∀ t, 0 ≤ v t)
    (hrow : ∀ e ∈ T₀, ∀ j,
      (∑ u ∈ D.filter (fun u => Terminal u.core.recd (matRestore j e)), V₀ u) ≤ v e)
    (f : Bool → D4.Inc d → ℝ) (U : ℕ → ℝ) (C : ℝ)
    (hf : ∀ out t, 0 ≤ f out t) (hU : ∀ r, 0 ≤ U r)
    (hC : (∑ r ∈ range (Fintype.card x.V), U r * inPrice d r) ≤ C)
    (hcap : C * C ≤ τ ^ 4)
    (hfg : ∀ t, v t ^ 2 * Real.exp (2*c*(matLength t : ℝ)) ≤ f true t * f false t)
    (hwide : ∀ out r, ∀ b ∈ keys x w r,
      (∑ t ∈ (T₀).filter (matWide x out b), f out t) ≤ U r * nominal d r)
    (hfix : ∀ out n r, ∀ b ∈ keys x w r,
      (∑ t ∈ ((T₀).filter fun t => matLength t = n).filter (matPrefix x out b), v t) ≤
        P * Real.exp (β * n) * nominal d r) :
    (∑ z, psiLoad hd Q ε h x G (major hd Q ε h p x w η M) q (Sum.inr z) ^ 2) ≤
      dartRate d ((L₀).block.Dc+1) P τ ρ * graphZ x w := by
  let N := (L₀).block.Dc + 1
  let W (n : ℕ) := P * Real.exp (β * n)
  let cap (k : ℕ) := Real.sqrt (C ^ k * C ^ k)
  let Z (k : ℕ) (l : DartLabel) := W l.outCost * W l.inCost *
    (countPrice d N l.outLen l.inLen * graphZ x w) * cap (k-1)
  let U₀ := Real.sqrt (P ^ 3 * countPrice d N 0 0 * graphZ x w)
  have hc := (sum_nonneg fun r _ => mul_nonneg (hU r) (inPrice_nn d r)).trans hC

  have hz := graphZ_nn hd x w
  have hw' (n) : 0 ≤ W n := mul_nonneg hp (Real.exp_pos _).le
  have hcap' (k) : 0 ≤ cap k := Real.sqrt_nonneg _
  have hZ (k) (l) : 0 ≤ Z k l :=
    mul_nonneg (mul_nonneg (mul_nonneg (hw' _) (hw' _))
      (mul_nonneg (countPrice_nn _ _ _ _) hz)) (hcap' _)
  have hs (k) (_ : k ∈ range D.card) (l) (hl : l ∈ dartLabels x D K₀ k) :
      l.outCost + l.inCost ≤ l.total := (mem_filter.mp hl).2

  have hwide' (out) (r) (_ : r ∈ range (Fintype.card x.V)) := hwide out r
  have hfwd (k : ℕ) (l : DartLabel) (i : Fin (k+1)) (t : D4.Inc d) :
      (∑ b ∈ G6.after (Y₀ k l) i (step 0 i) t, f true b) ≤ C :=
    (raw_column hd x w T₀ hw _ (matWide x true) _ U (hf true) hU
      (fun _ => ⟨_,(raw_after hd Q ε h p x w η M G D hG hw l i t).1⟩) (hwide' true)).trans hC
  have hbwd (k : ℕ) (l : DartLabel) (i : Fin (k+1)) (t : D4.Inc d) :
      (∑ b ∈ G6.after (Y₀ k l) (step 0 i) i t, f false b) ≤ C :=
    (raw_column hd x w T₀ hw _ (matWide x false) _ U (hf false) hU
      (fun _ => ⟨_,(raw_after hd Q ε h p x w η M G D hG hw l i t).2⟩) (hwide' false)).trans hC
  refine (psiLoad_pin hd Q ε h p x w η M G q D K₀ a R hw hm hq hG hR hload hD
    (fun k l => W l.outCost * cap k) (fun k l => W l.inCost * cap k) Z c (by linarith)
    (fun _ _ _ _ => mul_nonneg (hw' _) (hcap' _))
    (fun _ _ _ _ => mul_nonneg (hw' _) (hcap' _)) ?_ ?_ ?_).trans ?_
  · intro k hk l hl
    change (∑u ∈ X₁ k l, ∏ i, V₀ (u i)) ≤ _
    rw [active_sum hd Q ε h p x w η M q a (X₁ k l)]
    refine (raw_cycle_l1 hd Q ε h p x w η M G q D a hG hm hq v hv hrow l (f true) (f false)
      C C c (hf true) (hf false) hc hc
      hfg (hfwd k l) (hbwd k l) (by linarith)).trans ?_
    exact mul_le_mul_of_nonneg_right (raw_label_pair (k := k) hd Q ε h p x w η M G D
      hw hG l v hv _ _ (hw' _) (hw' _) (hfix true _ _) (hfix false _ _)) (hcap' _)
  · intro k hk l hl z b hb
    have hp := raw_cycle_pin hd Q ε h p x w η M G q D a hG hm hq v hv hrow l (f true) (f false)
      C C c (hf true) (hf false) hc hc
      hfg (hfwd k l) (hbwd k l)
      (z := z) (T := Live₀ (P₀ k l z b))
      (fun u hu => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hu).1).1,(mem_filter.mp hu).2⟩) 0 l.outCost
      (fun u hu => congrArg DartLabel.outCost
        (mem_filter.mp (mem_filter.mp (mem_filter.mp hu).1).1).2.1)
    change (d : ℝ)^l.outLen * (∑ u ∈ P₀ k l z b, ∏ i, V₀ (u i)) ≤ _
    rw [active_sum hd Q ε h p x w η M q a (P₀ k l z b)]
    refine (mul_le_mul_of_nonneg_left hp (by positivity)).trans ?_
    rw [← mul_assoc,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (raw_label_out (k := k) hd Q ε h p x w η M G D hG l z b v hv _ (hw' _) (hfix true _ _))
        (hcap' _)) (Real.exp_pos _).le
  · intro k hk l hl z b hb
    have hp := raw_cycle_pin hd Q ε h p x w η M G q D a hG hm hq v hv hrow l (f true) (f false)
      C C c (hf true) (hf false) hc hc
      hfg (hfwd k l) (hbwd k l)
      (z := z) (T := Live₀ (P₁ k l z b))
      (fun u hu => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hu).1).1,(mem_filter.mp hu).2⟩) (Fin.last k) l.inCost
      (fun u hu => congrArg DartLabel.inCost
        (mem_filter.mp (mem_filter.mp (mem_filter.mp hu).1).1).2.1)
    change (d : ℝ)^l.inLen * (∑ u ∈ P₁ k l z b, ∏ i, V₀ (u i)) ≤ _
    rw [active_sum hd Q ε h p x w η M q a (P₁ k l z b)]
    refine (mul_le_mul_of_nonneg_left hp (by positivity)).trans ?_
    rw [← mul_assoc,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (raw_label_in (k := k) hd Q ε h p x w η M G D hG l z b v hv _ (hw' _) (hfix false _ _))
        (hcap' _)) (Real.exp_pos _).le

  · refine (DartLabel.total_poly hd (dartLabels x D K₀) hs
      (fun k l => W l.outCost * cap k * Z k l) (fun k l => W l.inCost * cap k * Z k l)
      (c := c) (U := U₀) hρ (Real.sqrt_nonneg _) ht ht'
      (fun _ _ _ _ => mul_nonneg (mul_nonneg (hw' _) (hcap' _)) (hZ _ _)) ?_ ?_).trans_eq ?_
    · intro k hk l hl
      have hl' := hs k hk l hl
      exact l.price k hp hz hc hc ht ht' hcap hb hgap hl' l.outCost (by omega)
    · intro k hk l hl
      have hl' := hs k hk l hl
      exact l.price k hp hz hc hc ht ht' hcap hb hgap hl' l.inCost (by omega)
    · have hn := countPrice_nn d N 0 0
      unfold U₀ dartRate
      rw [mul_pow,mul_pow,mul_pow,Real.sq_sqrt (inPrice_nn _ _),Real.sq_sqrt (by positivity)]
      unfold N
      ring

end CritFPTAS.CA1V2J.P16.P16K3.Arrow
end
