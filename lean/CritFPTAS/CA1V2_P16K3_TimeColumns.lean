import CritFPTAS.CA1V2_P16K3_TimeGeo
import CritFPTAS.CA1V2_P16K3_G5

/-!
# Two directed column estimates and the receiving pivots of one arc

One endpoint lies in a fixed ball per incidence. For unshifted edges,
HExt pays the labels at this endpoint. A shifted receiver has length
zero and its displaced pivot is injective on the reachable set.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.TimeGeo
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words P16 P16K P16K2Skeptic.DartCX
open SC.Hrel SCGeom ConcreteCA1.L D0.Time
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 4096

variable {d D r s : ℕ} {K : ℝ} {x : Instc d} {w : Word d x.t}
  {Λ Γ : Type} [Fintype Λ] [Fintype Γ] {μ : Λ → ℝ} {ν : Γ → ℝ}
  {p : Λ → Fin x.t} {q : Γ → Fin x.t} {a : Λ → List x.V} {b : Γ → List x.V}
  {A : Λ → Γ → ℝ}
local notation "X₀" => (P2cx.backbone x w)
local notation "Z₀" => (graphZ x w)
local notation "C₀" => (1 + |K|)
local notation "K₀" => (g4 d D K)
local notation "H₀" => (dneg (Real.log d))
open GeomG37
local notation "G₁" => (CG1 d 2 (((d:ℝ)+1)/d))

private theorem bb_degree (x : Instc d) (w : Word d x.t) :
    ∀ u, (P2cx.backbone x w).G.degree u ≤ d + 1 := by
  intro u
  refine le_trans (le_of_eq ?_) (x.P.GS_degree_le u)
  exact congrArg (fun ft => @SimpleGraph.degree x.V x.P.GS u ft) (Subsingleton.elim _ _)

private theorem ball_base (hd : 2 ≤ d) (D : ℕ) (K : ℝ) :
    3 * (d:ℝ)^D * (1 + |K|) * max 1 G₁ ≤ g4 d D K := by
  have hd' : 2 ≤ (d:ℝ) := by exact_mod_cast hd
  refine le_trans ?_ (le_max_right _ _)
  refine mul_le_mul_of_nonneg_right ?_ (le_trans zero_le_one (le_max_left _ _))
  rw [pow_succ]
  calc
    _ = (1 + |K|) * (3 * (d:ℝ)^D) := by ring
    _ ≤ (1 + |K|) * ((4 * (d:ℝ)) * (d:ℝ)^D) := by
      gcongr
      linarith
    _ = _ := by ring

private theorem ball_pivot (hd : 2 ≤ d) (D : ℕ) (K : ℝ) :
    3 * (d:ℝ)^D * (1 + |K|) ≤ g4 d D K :=
  le_trans (le_mul_of_one_le_right (by positivity) (le_max_left _ _)) (ball_base hd D K)

private theorem Arms.column (hd : 2 ≤ d) (hw : (x.P.bareRun w).isSome)
    (ha : Arms x w K r p μ a) (z : x.V) :
    ∑ i ∈ univ.filter (fun i => (a i).getLast? = some z), μ i ≤
      C₀ * G₁ * H₀ (gammaT * r) := by
  have he := active_filter ha.nn (fun _ => 1) (fun i => (a i).getLast? = some z)
  simp only [mul_one] at he
  have hd' : 0 < (d:ℝ) := by exact_mod_cast (by omega : 0 < d)
  have h := arm_col_of_hext (Cm := CmT) (Cdisp := 2) (r := r) hd (by decide) X₀
    (bb_degree x w) (bb_of_live hw) (SCLevels.lv_n6 hd)
    (show 0 ≤ C₀ by positivity)
    (fun i : Live μ => (p i).val) (fun i => a i) (fun i => μ i)
    (fun i => i.property.le)
    (fun i => ⟨(ha.valid i i.property).1,(ha.valid i i.property).2.1⟩)
    (fun i => (ha.valid i i.property).2.2) ha.ext_live z
  rw [rpow_neg_eq_dneg hd'] at h
  exact he.symm.trans_le h

private theorem Arms.ball (hd : 2 ≤ d) (hw : (x.P.bareRun w).isSome)
    (ha : Arms x w K r p μ a) (z : x.V) (f : Λ → ℝ)
    (h : ∀ i, f i ≠ 0 → f i ≤ 1 ∧
      ∃ v, (a i).getLast? = some v ∧ (X₀).G.edist v z ≤ (D : ℕ∞)) :
    ∑ i, μ i * f i ≤ K₀ * H₀ (gammaT * r) := by
  let T := univ.filter (fun v => (X₀).G.edist v z ≤ (D : ℕ∞))
  have hc : (T.card:ℝ) ≤ 3 * (d:ℝ)^D := by
    exact_mod_cast GeomG2.card_ball_le (X₀).G hd (bb_degree x w) z D
  have f0 (v) (i) : 0 ≤ if (a i).getLast? = some v then μ i else 0 := by
    split
    · exact ha.nn i
    exact le_rfl
  have hg : 0 ≤ G₁ := by unfold CG1; positivity
  have hr := (dneg_pos (Real.log d) (gammaT * r)).le
  calc
    _ ≤ ∑ i, ∑ v ∈ T, if (a i).getLast? = some v then μ i else 0 := by
      refine sum_le_sum fun i _ => ?_
      by_cases hi : f i = 0
      · rw [hi,mul_zero]
        exact sum_nonneg (fun v _ => f0 v i)
      obtain ⟨h1,v,hv,hdv⟩ := h i hi
      refine (mul_le_of_le_one_right (ha.nn i) h1).trans ?_
      have hm : v ∈ T := mem_filter.mpr ⟨mem_univ _,hdv⟩
      exact (if_pos hv).symm.le.trans (single_le_sum (fun t _ => f0 t i) hm)
    _ = ∑ v ∈ T, ∑ i ∈ univ.filter (fun i => (a i).getLast? = some v), μ i := by
      rw [sum_comm]
      exact sum_congr rfl (fun v _ => (sum_filter _ _).symm)
    _ ≤ ∑ _v ∈ T, C₀ * G₁ * H₀ (gammaT * r) := sum_le_sum fun v _ => ha.column hd hw v
    _ ≤ 3 * (d:ℝ)^D * (C₀ * G₁ * H₀ (gammaT * r)) := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hc (by positivity)
    _ ≤ _ := by
      rw [← mul_assoc,← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ hr
      exact (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)).trans (ball_base hd D K)

omit [Fintype Γ] in
private theorem Direct.bound (hd : 2 ≤ d) (hw : (x.P.bareRun w).isSome)
    (ha : Arms x w K r p μ a) (h : Direct x w D p q μ ν A a b) (j : Γ) :
    ∑ i, μ i * A i j ≤ K₀ * H₀ (gammaT * r) := by
  refine ha.ball hd hw ((b j).getLastD x.P.root) (fun i => A i j) ?_
  intro i hi
  obtain ⟨_,_,h1,hd'⟩ := h i j hi
  obtain ⟨_,_,v,u,hv,hu,hvu⟩ := edist_last_of_relUn X₀ hd'
  rw [List.getLastD_eq_getLast?,hu]
  exact ⟨h1,v,hv,hvu⟩

theorem Arc.fwd (hd : 2 ≤ d) (hw : (x.P.bareRun w).isSome)
    (_hA : ∀ i j, 0 ≤ A i j) (h : Arc x w D K r s p q μ ν A) (j : Γ) :
    ∑ i, μ i * A i j ≤ K₀ * H₀ (gammaT * r) := by
  cases h with
  | un ha _ h => exact h.bound hd hw ha j
  | sh ha κ _ _ h _ =>
    refine ha.ball hd hw ((X₀).v (κ (q j))) (fun i => A i j) ?_
    intro i hi
    obtain ⟨_,_,h1,_,hs⟩ := h i j hi
    exact ⟨h1,(edist_last_of_g3Sh X₀ hs).2.2⟩

/-- The index set uses the undisturbed receiving pivot even for a
shifted contact. Count by the image of the receiving positions. -/
private def reachable (q : Γ → Fin x.t) (A : Λ → Γ → ℝ) (i : Λ) :=
  (univ.filter fun j => A i j ≠ 0).image q

omit [Fintype Λ] in
private theorem reach_count (hd : 2 ≤ d) (hw : (x.P.bareRun w).isSome)
    (i : Λ) (z : x.V) (κ : Fin x.t ↪ ℕ) (R : ℕ)
    (h : ∀ j, A i j ≠ 0 → κ (q j) ≤ x.t ∧
      (X₀).G.edist z ((X₀).v (κ (q j))) ≤ (R : ℕ∞)) :
    ((reachable q A i).card : ℝ) ≤ 3 * (d:ℝ)^R := by
  have hb := GeomG2.card_pivots_near (X₀).G hd (bb_degree x w) (bb_of_live hw) z R
  norm_cast
  refine le_trans ?_ hb
  refine card_le_card_of_injOn κ ?_ κ.injective.injOn
  intro k hk
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hk
  obtain ⟨hle,hnear⟩ := h j (mem_filter.mp hj).2
  exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hle),hnear⟩

omit [Fintype Λ] in
private theorem Shift.count (hd : 2 ≤ d) (hw : (x.P.bareRun w).isSome)
    {κ : Fin x.t ↪ ℕ} (h : Shift x w D p q μ ν A a κ) (i : Λ) :
    ((reachable q A i).card : ℝ) ≤ 3 * (d:ℝ)^D := by
  refine reach_count hd hw i ((a i).getLastD x.P.root) κ D ?_
  intro j hj
  obtain ⟨_,_,_,he,hg⟩ := h i j hj
  obtain ⟨_,_,z,hz,hz'⟩ := edist_last_of_g3Sh X₀ hg
  rw [List.getLastD_eq_getLast?,hz]
  exact ⟨he,hz'⟩

omit [Fintype Λ] in
private theorem Direct.count (hd : 2 ≤ d) (hw : (x.P.bareRun w).isSome)
    (hb : Arms x w K s q ν b) (h : Direct x w D p q μ ν A a b) (i : Λ) :
    ((reachable q A i).card : ℝ) ≤ 3 * (d:ℝ)^(D+s) := by
  let κ : Fin x.t ↪ ℕ := ⟨Fin.val, fun _ _ h => Fin.ext h⟩
  refine reach_count hd hw i ((a i).getLastD x.P.root) κ (D+s) ?_
  intro j hj
  obtain ⟨_,hν,_,hg⟩ := h i j hj
  obtain ⟨_,_,v,u,hv,hu,hvu⟩ := edist_last_of_relUn X₀ hg
  obtain ⟨hA,hl,_⟩ := hb.valid j hν
  have hs := edist_le_of_isChain hA.2.2.1 hA.1 hu
  rw [hl,Nat.add_sub_cancel,SimpleGraph.edist_comm] at hs
  rw [List.getLastD_eq_getLast?,hv,Nat.cast_add]
  exact ⟨(q j).isLt.le,SimpleGraph.edist_triangle.trans (add_le_add hvu hs)⟩

theorem Arc.bwd (hd : 2 ≤ d) (hw : (x.P.bareRun w).isSome)
    (_hA : ∀ i j, 0 ≤ A i j) (h : Arc x w D K r s p q μ ν A) (i : Λ) :
    ∑ j, A i j * ν j ≤ K₀ * H₀ (gammaT * s) := by
  cases h with
  | un _ hb h =>
    simpa only [mul_comm] using h.flip.bound hd hw hb i
  | sh _ _ hν hp h hs =>
    subst s
    simp [dneg]
    let T := reachable q A i
    let U := univ.filter (fun j => A i j ≠ 0)
    have hsub : U ⊆ univ := subset_univ _
    have hall : ∑ j, A i j * ν j = ∑ j ∈ U, A i j * ν j := by
      refine (sum_subset hsub ?_).symm
      intro j hj hn
      rw [show A i j = 0 by exact Classical.byContradiction fun hz => hn (mem_filter.mpr ⟨hj,hz⟩),
        zero_mul]
    rw [hall,← sum_fiberwise_of_maps_to (g := q) (s := U) (t := T)
      (fun j hj => mem_image_of_mem q hj)]
    refine le_trans (b := ∑ _k ∈ T, C₀) ?_ ?_
    · refine sum_le_sum fun k _ => le_trans ?_ (hp k)
      refine le_trans (b := ∑ j ∈ U.filter (fun j => q j = k), ν j) ?_ ?_
      · refine sum_le_sum fun j hj => mul_le_of_le_one_left (hν j) ?_
        exact (h i j (mem_filter.mp (mem_filter.mp hj).1).2).2.2.1
      · exact sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ hsub) (fun j _ _ => hν j)
    · rw [sum_const,nsmul_eq_mul]
      exact (mul_le_mul_of_nonneg_right (h.count hd hw i) (by positivity)).trans (ball_pivot hd D K)

theorem Arc.support (hd : 2 ≤ d) (hw : (x.P.bareRun w).isSome)
    (h : Arc x w D K r s p q μ ν A) :
    ∃ S : Λ → Finset (Fin x.t),
      (∀ i j, 0 < μ i → 0 < ν j → 0 < A i j → q j ∈ S i) ∧
      ∀ i, ((S i).card : ℝ) * H₀ (s:ℝ) ≤ K₀ := by
  refine ⟨reachable q A,fun i j _ _ hj =>
    mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,hj.ne'⟩),?_⟩
  intro i
  refine G5.card_dneg (by omega : 0 < d) ?_
  have hb : 3 * (d:ℝ)^D ≤ K₀ :=
    le_trans (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (abs_nonneg K)))
      (ball_pivot hd D K)
  cases h with
  | un _ ht h =>
    have hc := h.count hd hw ht i
    rw [pow_add,← mul_assoc] at hc
    exact hc.trans (mul_le_mul_of_nonneg_right hb (by positivity))
  | sh _ _ _ _ h hs =>
    rw [hs,pow_zero,mul_one]
    exact (h.count hd hw i).trans hb

end CritFPTAS.CA1V2J.P16.P16K3.TimeGeo
end
