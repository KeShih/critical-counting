import CritFPTAS.CA1V2_P16K3_ArrowTimeEmpty

/-!
# Time loads from root-pivot estimates

The radius tilt is charged only at the marked record. It allows the
geometric sum over spines to be taken at a fixed terminal pivot before
applying the time kernel. The tilt parameter is free.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.Arrow
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words P16 altAgy altAgy.W2
open P16K P16K.P3acx P16K2Skeptic.DartCX ArrowForest P7K NormCX.PredSq
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096
variable {d t m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)

local notation "L₀" => (plan hd Q ε h)

def timeRadius (u : CanonPart d t) : ℕ :=
  max (ETilt.pad hd ε u.core.recd.base)
    (((u.core.recd.base.rows.getLast?.bind RowD.alt).map Prod.fst).getD 0)

def pivotAt (j : Fin t) (u : CanonPart d t) : Prop := (node u).1 = j.val

def EmptySource (L : Plan d) (p : Par) (x : Instc d) (I : Part d x.t) : Prop :=
  ∃ B : D4.Block d, ∃ idx : P21.Slice.Grouped L p x ∅ [B],
    I.hist = D4.restrictTo L.block.g p.R (P21.Path.replayAt L p x ∅ idx.val) B

theorem Context.radius_eq {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t}
    {c : List (Part d x.t)} (hc : Context L p x w c) (ho : isOpt L p x c)
    {I : Part d x.t} (hI : I ∈ c) {q : D4.Inc d} (hq : Terminal I.recd q) :
    timeRadius hd ε (canonPart L p I) =
      max (ETilt.pad hd ε I.recd.base) ((q.1.alt.map Prod.fst).getD 0) := by
  obtain ⟨front,hf,y,hr,-⟩ :=
    split_rows (hc.decorate (List.ne_nil_of_mem hI)) hI (ho _ hI).1
  have hm := hq.1
  rw [hr] at hm
  rcases List.mem_append.mp hm with hm|hm
  · exact (hq.2 (S1.stop_of_front hf q hm)).elim
  obtain rfl := List.mem_singleton.mp hm
  have he : I.recd.base.rows.getLast? = some q.1 := by
    rw [← S3w.rows_fst (hc.wf _ hI).1,hr,List.map_append,List.map_singleton,
      List.getLast?_append_of_ne_nil _ (by simp)]
    rfl
  unfold timeRadius
  change max (ETilt.pad hd ε I.recd.base)
    (((I.recd.base.rows.getLast?.bind RowD.alt).map Prod.fst).getD 0) = _
  rw [he]
  rfl

theorem Context.mark_bound {p : Par} {x : Instc d} {w : Word d x.t}
    {c : List (Part d x.t)} (hc : Context L₀ p x w c) (ho : isOpt L₀ p x c)
    (hr : 1 ≤ p.R) (hs : ∀ I ∈ c, EmptySource L₀ p x I)
    {u : CanonPart d x.t} (hu : u ∈ records L₀ p c)
    (i : Fin (x.t+1)) (hi : TimeHit L₀ i u) :
    ∃ j : Fin x.t, pivotAt j u ∧ max (i.val-j.val) (j.val-i.val) ≤ timeRadius hd ε u := by
  obtain ⟨I,hI,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hu)
  obtain ⟨q,hq,-⟩ := hc.unique_terminal ho hI
  obtain ⟨B,idx,hidx⟩ := hs I hI
  obtain ⟨v,ht,hcd,-⟩ := hc.profile_data ho hI
  rw [hidx,S3w.restrict_terminal] at ht
  have hj : I.recd.base.tmark < x.t :=
    (empty_single_cd_pivots hd L₀ p x hr (two_le_plan_g hd Q ε h)
      idx.property.1 idx.property.2 ht hcd).2.1
  refine ⟨⟨_,hj⟩,rfl,?_⟩
  rw [hc.radius_eq hd ε ho hI hq]
  exact hc.empty_radius hd Q ε h ho hr hI (hs _ hI) hq i hi

/-- One marked pivot, including the cost of recovering its occupied time site. -/
def pivotSum (D : Finset (CanonPart d t)) (G : Finset (Finset (CanonPart d t)))
    (b : CanonPart d t → ℝ) (η : ℝ) (j : Fin t) : ℝ :=
  ∑ k ∈ range D.card, ∑ r : Fin (k+1),
    ∑ u ∈ menu D (pivotAt j) (Spine G) k r,
      Real.exp (η * (timeRadius hd ε (u 0) : ℝ)) * ∏ l, b (u l)

variable (p : Par) (x : Instc d) (w : Word d x.t)
  (D : Finset (CanonPart d x.t)) (G : Finset (Finset (CanonPart d x.t)))
  (R : CanonPart d x.t → CanonPart d x.t → Prop) (v a : CanonPart d x.t → ℝ) (q : ℝ)

local notation "b₀" => (fun u => (v u * q ^ (Finset.card (sites L₀ u))) * Real.exp (a u))

theorem psiLoad_time_sq
    (hr : 1 ≤ p.R)
    (hG : ∀ B ∈ G, ∃ c, Context L₀ p x w c ∧ isOpt L₀ p x c ∧
      Cluster.Closed adj (records L₀ p c) B ∧ Cluster.Linked adj B ∧
      ∀ I ∈ c, EmptySource L₀ p x I)
    (hR : ∀ B ∈ G, ∀ u ∈ B, ∀ z ∈ B, Parent u z → Scalar u → R u z)
    (hv : ∀ u, 0 ≤ v u) (hq : 1 ≤ q)
    (hload : ∀ y, ∑ u ∈ D.filter (fun u => R u y), b₀ u ≤ a y)
    (hD : ∀ B ∈ G, B ⊆ D)
    {η : ℝ} (hη : 0 < η) (W : Fin x.t → ℝ)
    (hW : ∀ j, pivotSum hd ε D G b₀ η j ≤ W j) :
    ∑ i : Fin (x.t+1), psiLoad hd Q ε h x G v q (.inl i) ^ 2 ≤
      (2 * (1 - Real.exp (-η))⁻¹) ^ 2 * ∑ j, W j ^ 2 := by
  have hG' : ∀ B ∈ G, ∃ c, Context L₀ p x w c ∧ isOpt L₀ p x c ∧
      Cluster.Closed adj (records L₀ p c) B ∧ Cluster.Linked adj B := by
    intro B hB
    obtain ⟨c,hc,ho,hb,hl,-⟩ := hG B hB
    exact ⟨c,hc,ho,hb,hl⟩
  have hb (u : CanonPart d x.t) : 0 ≤ b₀ u :=
    mul_nonneg (mul_nonneg (hv u) (pow_nonneg (zero_le_one.trans hq) _)) (Real.exp_pos _).le
  let Y (k : ℕ) (u : Fin (k+1) → CanonPart d x.t) := ∏ l, b₀ (u l)
  let A (k : ℕ) (u : Fin (k+1) → CanonPart d x.t) :=
    Real.exp (η * (timeRadius hd ε (u 0) : ℝ)) * Y k u
  have hy (k u) : 0 ≤ Y k u := prod_nonneg fun l _ => hb (u l)
  have ha (k u) : 0 ≤ A k u := mul_nonneg (Real.exp_pos _).le (hy k u)
  have hW0 (j : Fin x.t) : 0 ≤ W j := le_trans
    (sum_nonneg fun k _ => sum_nonneg fun _ _ => sum_nonneg fun u _ => ha k u) (hW j)
  let K := fun (i : Fin (x.t+1)) (j : Fin x.t) => NormCX.PredSq.kernel x η (.inl i) j
  have hK (i j) : 0 ≤ K i j := NormCX.PredSq.kernel_nn _ _ _ _
  have fibre (i : Fin (x.t+1)) (k : ℕ) (r : Fin (k+1)) :
      ∑ u ∈ menu D (TimeHit L₀ i) (Spine G) k r, Y k u ≤
        ∑ j : Fin x.t, ∑ u ∈ menu D (pivotAt j) (Spine G) k r, K i j * A k u := by
    let T := menu D (TimeHit L₀ i) (Spine G) k r
    refine le_trans (b := ∑ u ∈ T, ∑ j : Fin x.t,
      if pivotAt j (u 0) then K i j * A k u else 0) ?_ ?_
    · refine sum_le_sum fun u hu => ?_
      obtain ⟨-,_,hi,hsp⟩ := mem_filter.mp hu
      obtain ⟨B,hB,hm⟩ := hsp.block
      obtain ⟨c,hc,ho,hcB,-,hs⟩ := hG B hB
      obtain ⟨j,hj,hdist⟩ := hc.mark_bound hd Q ε h ho hr hs (hcB.1 (hm 0)) i hi
      have hnn (z : Fin x.t) (_ : z ∈ univ) :
          0 ≤ if pivotAt z (u 0) then K i z * A k u else 0 := by
        split <;> [exact mul_nonneg (hK i z) (ha k u); exact le_rfl]
      refine le_trans ?_ (single_le_sum hnn (mem_univ j))
      rw [if_pos hj]
      have hcost : 1 ≤ K i j * Real.exp (η * (timeRadius hd ε (u 0) : ℝ)) := by
        change 1 ≤ Real.exp (-η * (max (i.val - j.val) (j.val - i.val) : ℕ)) *
          Real.exp (η * (timeRadius hd ε (u 0) : ℝ))
        rw [← Real.exp_add,Real.one_le_exp_iff,neg_mul,neg_add_eq_sub]
        exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left (by exact_mod_cast hdist) hη.le)
      unfold A
      rw [← mul_assoc]
      exact le_mul_of_one_le_left (hy k u) hcost
    · rw [sum_comm]
      refine sum_le_sum fun j _ => ?_
      rw [← sum_filter]
      refine sum_le_sum_of_subset_of_nonneg ?_ (fun u _ _ => mul_nonneg (hK i j) (ha k u))
      intro u hu
      obtain ⟨hu,hj⟩ := mem_filter.mp hu
      obtain ⟨hd',hi,-,hsp⟩ := mem_filter.mp hu
      exact mem_filter.mpr ⟨hd',hi,hj,hsp⟩
  refine le_trans ?_ (NormCX.PredSq.kernel_sq x hη W hW0)
  rw [Fintype.sum_sum_type]
  refine le_trans ?_ (le_add_of_nonneg_right (sum_nonneg fun _ _ => sq_nonneg _))
  refine sum_le_sum fun i _ => pow_le_pow_left₀ (psiLoad_nonneg hd Q ε h x G v q hv hq _) ?_ 2
  refine (psiLoad_time_spines hd Q ε h p x w D G R v a q hG' hR hv hq hload hD i).trans ?_
  refine le_trans ?_ (sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hW j) (hK i j))
  unfold pivotSum
  simp_rw [mul_sum]
  rw [sum_comm (s := univ) (t := range D.card)]
  refine sum_le_sum fun k _ => ?_
  rw [sum_comm (s := (univ : Finset (Fin x.t))) (t := (univ : Finset (Fin (k+1))))]
  exact sum_le_sum fun r _ => fibre i k r

end CritFPTAS.CA1V2J.P16.P16K3.Arrow
