import CritFPTAS.CA1V2I
import CritFPTAS.CA1V2_P2
import CritFPTAS.SCWordsFinal
import CritFPTAS.SCProjFinal

/-!
# CA-1 v2, P3. Conditional identities of the replay tables

W4 and W5 (words.md:36–61). Apply the fixed solution at the current table.
Keep the two assignments separate. Formal leaf differences are computed
on the caterpillar. Only a pivot is integrated in the physical Gibbs law.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P3

open AH SC.Phi SC.Words SCAn.Poisson D3 Finset

variable {d : ℕ}

section Project

variable (hd : 2 ≤ d) (w : WWord d) (u : Table d)

/-- The unfixed pivots and leaves are split by their second coordinate. -/
def pivots (w : WWord d) :=
  (Cat.catFree d (width w) (pins w)).filter (fun v => v.2 = 0)

def leaves (w : WWord d) :=
  (Cat.catFree d (width w) (pins w)).filter (fun v => v.2 ≠ 0)

/-- Difference of the formal solution, with the occupied value first. -/
def flipDiff (v : Site) (I : Finset Site) :=
  let h := gExt (Cat.catGraph d (width w)) (solve w u v)
  h (insert v (I.erase v)) - h (I.erase v)

def leafValue (σ : Spins d) (y : Site) :=
  let I := σ.embed w
  yInc d (if (y.1, 0) ∈ I then 1 else 0) (if y ∈ I then 1 else 0) *
    projected w u y σ

def pivotValue (σ : Spins d) (v : Site) :=
  hcD (Cat.catGraph d (width w)) (Cat.catLam d) v (σ.embed w) *
    flipDiff w u v (σ.embed w)

include hd in
theorem zeroMean : Cat.MeanZero d (width w) (pins w)
    (fun I => restriction w u I - D3.mean w u) := by
  let I : Config w := ⟨∅,by
    rw [mem_indepSets_iff]
    exact ⟨empty_subset _, by simp [IsIndep]⟩⟩
  have hz : 0 < ∑ c : Config w, Cat.catWt d (width w) (pins w) c :=
    Finset.sum_pos (fun c _ =>
      hcWt_pos (Cat.catGraph d _) (fun v _ => Cat.catLam_pos hd v) c) ⟨I,mem_univ _⟩
  unfold Cat.MeanZero
  simp only [mul_sub, sum_sub_distrib, ← sum_mul]
  unfold D3.mean
  rw [mul_div_cancel₀ _ hz.ne', sub_self]

include hd in
theorem solved :
    (fun I => restriction w u I - D3.mean w u) =
      ∑ v ∈ Cat.catFree d (width w) (pins w),
        (solve w u v - Cat.catP d (width w) (pins w) v (solve w u v)) :=
  ((ConcreteCA1.L.w4C_spec hd).2 _ _ _ (zeroMean hd w u)).1

/-- Leaf-parent adjacency on both kinds of end leaf and the ordinary sides.
Adapted from ConcreteCA1L_W4.lean:416. -/
theorem catGraph_adj_parent {d m : ℕ} {x : ℕ × ℕ} (hx : x ∈ Cat.catSites d m) (hleaf : x.2 ≠ 0) :
    (Cat.catGraph d m).Adj (x.1, 0) x := by
  simp only [Cat.catGraph, SimpleGraph.fromRel_adj]
  refine ⟨fun h => hleaf (by rw [← h]), Or.inl ?_⟩
  obtain ⟨x1, x2⟩ := x
  simp only [Cat.catSites, mem_union, mem_product, mem_range] at hx
  simp only at hleaf
  unfold Cat.catRel
  rcases hx with ⟨h1, h2⟩ | h
  · exact ⟨rfl, h1, Or.inr (Or.inl ⟨rfl, show 1 ≤ x2 by omega, h2⟩)⟩
  · split_ifs at h with hm
    · simp only [mem_insert, mem_singleton, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨rfl, hm, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
      · exact ⟨rfl, show m - 1 < m by omega,
          Or.inr (Or.inr (Or.inr ⟨show m - 1 + 1 = m by omega, rfl⟩))⟩
    · simp at h

theorem projected_omits {y : Site} (hy : y.2 ≠ 0) {σ τ : Spins d}
    (he : (σ.embed w).erase y = (τ.embed w).erase y) :
    projected w u y σ = projected w u y τ := by
  have hne : ((y.1,0) : Site) ≠ y := fun e => hy (by rw [← e])
  have hp : (y.1,0) ∈ σ.embed w ↔ (y.1,0) ∈ τ.embed w := by
    simpa [mem_erase,hne] using congrArg (fun s : Finset Site => (y.1,0) ∈ s) he
  have hi : insert y (σ.embed w) = insert y (τ.embed w) := by
    have aux (s : Finset Site) : insert y (s.erase y) = insert y s := by
      ext x
      by_cases hx : x = y <;> simp [hx]
    simpa only [aux] using congrArg (insert y) he
  simp only [projected,hp,hi,he]

include hd in
theorem leaf_update {σ : Spins d} {I : Config w} (hI : σ.embed w = I.val)
    {y : Site} (hy : y ∈ leaves w) :
    solve w u y I - Cat.catP d (width w) (pins w) y (solve w u y) I = leafValue w u σ y := by
  obtain ⟨hmem,hne⟩ := mem_filter.mp hy
  rw [catP_leaf hd hmem hne]
  by_cases hp : (y.1,0) ∈ I.val
  · have hn : y ∉ I.val := fun h =>
      ((mem_indepSets_iff _).mp I.property).2 _ hp _ h
        (catGraph_adj_parent (mem_sdiff.mp hmem).1 hne)
    simp [leafValue,hI,hp,hn,yInc]
  · simp [leafValue,projected,hI,hp]

include hd in
theorem pivot_update {σ : Spins d} {I : Config w} (hI : σ.embed w = I.val)
    {v : Site} (hv : v ∈ pivots w) :
    solve w u v I - Cat.catP d (width w) (pins w) v (solve w u v) I = pivotValue w u σ v := by
  have e := hc_flip (Cat.catGraph d (width w))
    (fun y _ => Cat.catLam_pos hd y) (mem_filter.mp hv).1 (solve w u v) I
  simpa only [pivotValue,flipDiff,hI,RCLike.ofReal_real_eq_id,id_eq,Cat.catP,Cat.catWt] using e

include hd in
theorem project_formal {σ : Spins d} {I : Config w} (hI : σ.embed w = I.val) :
    restriction w u I = D3.mean w u + (∑ v ∈ pivots w, pivotValue w u σ v) +
      ∑ y ∈ leaves w, leafValue w u σ y := by
  have e := congrFun (solved hd w u) I
  rw [Finset.sum_apply, ← sum_filter_add_sum_filter_not _ (fun v : Site => v.2 = 0)] at e
  simp only [Pi.sub_apply] at e
  change _ = (∑ v ∈ pivots w, (solve w u v I - Cat.catP d (width w) (pins w) v (solve w u v) I)) +
    ∑ y ∈ leaves w, (solve w u y I - Cat.catP d (width w) (pins w) y (solve w u y) I) at e
  rw [Finset.sum_congr rfl (fun v hv => pivot_update hd w u hI hv),
      Finset.sum_congr rfl (fun y hy => leaf_update hd w u hI hy)] at e
  exact (sub_eq_iff_eq_add'.mp e).trans (add_assoc _ _ _).symm

end Project

section Gibbs

variable {V : Type} [DecidableEq V]
variable (hd : 2 ≤ d) (P : DirectedProblem V d)

/-- The true law on the graph, before summing over the side permutations. -/
def expect (f : Finset V → ℝ) := ∑ I ∈ indepSets P.G P.S, gibbsW P I * f I

include hd in
theorem flip_zero {z : V} (hz : z ∈ P.S) (F : Finset V → ℝ)
    (hF : ∀ I, F (insert z I) = F (I.erase z)) :
    expect P (fun I => hcD P.G (fun _ => lamc d) z I * F I) = 0 := by
  have he := SC.Proj.vanish_center P.G (fun _ _ => lamc_pos hd) hz F hF
  simp only [RCLike.ofReal_real_eq_id,id_eq] at he
  unfold expect
  rw [Finset.sum_subtype _ (by simp : ∀ I, I ∈ indepSets P.G P.S ↔ I ∈ indepSets P.G P.S)]
  refine Eq.trans ?_ (show (CritFPTAS.Z P.G (lamc d) P.S)⁻¹ *
    ∑ I : hcΩ P.G P.S, hcWt P.G P.S (fun _ => lamc d) I *
      hcD P.G (fun _ => lamc d) z I.val * F I.val = 0 by rw [he,mul_zero])
  rw [Finset.mul_sum]
  refine sum_congr rfl fun I _ => ?_
  simp only [gibbsW,hcWt,prod_const]
  ring


/-- All conditions are on geometry and the support of the test function.
No equality of graph and formal measures is assumed. -/
structure Embeds (P : DirectedProblem V d) (w : WWord d) (u : Table d)
    (A : Finset V → ℝ) (σ : Finset V → Spins d) (z : Site → V) : Prop where
  free : ∀ v ∈ pivots w, z v ∈ P.S
  test : ∀ v ∈ pivots w, ∀ I, A (insert (z v) I) = A (I.erase (z v))
  rest : ∀ v ∈ pivots w, ∀ I,
    ((σ (insert (z v) I)).embed w).erase v = ((σ (I.erase (z v))).embed w).erase v
  feasible : ∀ I ∈ indepSets P.G P.S, A I ≠ 0 →
    (σ I).embed w ∈ indepSets (Cat.catGraph d (width w)) (Cat.catFree d (width w) (pins w))
  reads : ∀ I ∈ indepSets P.G P.S, A I ≠ 0 →
    u (formal d w.s (width w) ((σ I).embed w)) = u (σ I)
  spin : ∀ v ∈ pivots w, ∀ I ∈ indepSets P.G P.S, A I ≠ 0 →
    (v ∈ (σ I).embed w ↔ z v ∈ I)
  neighbors : ∀ v ∈ pivots w, ∀ I ∈ indepSets P.G P.S, A I ≠ 0 →
    ((∀ y ∈ (σ I).embed w, ¬ (Cat.catGraph d (width w)).Adj v y) ↔
     (∀ b ∈ I, ¬ P.G.Adj (z v) b))

variable {P} {w : WWord d} {u : Table d} {A : Finset V → ℝ}
  {σ : Finset V → Spins d} {z : Site → V}

include hd in
theorem pivot_zero (hc : Embeds P w u A σ z) {v : Site} (hv : v ∈ pivots w) :
    expect P (fun I => A I * pivotValue w u (σ I) v) = 0 := by
  let F := fun I => A I * flipDiff w u v ((σ I).embed w)
  have hF : ∀ I, F (insert (z v) I) = F (I.erase (z v)) := by
    intro I
    simp only [F,flipDiff,hc.test v hv I,hc.rest v hv I]
  refine Eq.trans ?_ (flip_zero hd P (hc.free v hv) F hF)
  refine sum_congr rfl fun I hI => ?_
  by_cases ha : A I = 0
  · simp [F,ha]
  · simp only [pivotValue,F,hcD,Cat.catLam,(mem_filter.mp hv).2,if_true,
      hc.spin v hv I hI ha,hc.neighbors v hv I hI ha]
    ring

include hd in
theorem project_gibbs (hc : Embeds P w u A σ z) :
    expect P (fun I => A I * u (σ I)) =
    expect P (fun I => A I * (D3.mean w u + ∑ y ∈ leaves w, leafValue w u (σ I) y)) := by
  have hzero : (∑ v ∈ pivots w, expect P (fun I => A I * pivotValue w u (σ I) v)) = 0 :=
    sum_eq_zero fun _ hv => pivot_zero hd hc hv
  unfold expect at hzero ⊢
  rw [sum_comm] at hzero
  rw [← sub_eq_zero]
  refine Eq.trans ?_ hzero
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun I hI => ?_
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  by_cases ha : A I = 0
  · simp [ha]
  let c : Config w := ⟨(σ I).embed w, hc.feasible I hI ha⟩
  have e : u (σ I) = restriction w u c := (hc.reads I hI ha).symm
  dsimp only
  rw [e, project_formal hd w u (σ := σ I) (I := c) rfl]
  ring


/- A difference whose unnormalized two-filling sum vanishes. The occupied
filling is evaluated algebraically even in a blocked neighborhood. -/
include hd in
theorem two_fill_zero {z : V} (hz : z ∈ P.S) (F : Finset V → ℝ)
    (hF : ∀ I ∈ indepSets P.G P.S,
      F (I.erase z) + lamc d *
        (if ∀ b ∈ I, ¬ P.G.Adj z b then F (insert z I) else 0) = 0) :
    expect P F = 0 := by
  let diff (I : Finset V) := F (insert z I) - F (I.erase z)
  have ho (I : Finset V) : diff (insert z I) = diff (I.erase z) := by
    have hi : insert z (I.erase z) = insert z I := by
      ext x
      by_cases hx : x = z <;> simp [hx]
    simp [diff,hi]
  refine Eq.trans ?_ (flip_zero hd P hz diff ho)
  refine sum_congr rfl fun I hI => congrArg (fun r => gibbsW P I * r) ?_
  dsimp only [hcD,diff]
  have hl := hF I hI
  have hp : 0 < 1 + lamc d := add_pos one_pos (lamc_pos hd)
  by_cases hb : ∀ b ∈ I, ¬ P.G.Adj z b
  · rw [if_pos hb] at hl ⊢
    by_cases hzI : z ∈ I
    · rw [if_pos hzI,insert_eq_of_mem hzI]
      rw [insert_eq_of_mem hzI] at hl
      field_simp
      linarith
    · rw [if_neg hzI,erase_eq_of_notMem hzI]
      rw [erase_eq_of_notMem hzI] at hl
      field_simp
      linarith
  · have hzI : z ∉ I := fun h => hb (fun y hy => ((mem_indepSets_iff _).mp hI).2 _ h _ hy)
    simp [hb,hzI] at hl ⊢
    exact hl

end Gibbs

/-! ## W8 success. Adapt the centered expansion in ConcreteCA1L_W8.lean:55–128. -/
section Success


/-- The (W8) unnormalized conditional sum at `V_u = 1`, side spins `s`, `σ_y = 1 − V_y` (`proof/words.md:95`). -/
def w8Sum (d : ℕ) (s : Fin (d - 1) → ℝ) (Vy : ℝ) : ℝ :=
  pd d - qd d * lamc d * Vy * ∏ z, (1 - s z) +
    thetaW d * (1 + (rhoW d - 1) * ∏ z, (1 - s z)) * (pd d - (1 - Vy))

/-- The (W8) coefficient `c_B(V_y)` of `∏_{z∈B}(p−σ_z)` in `w8Sum` (`proof/words.md:89–97`). -/
def cBT (d : ℕ) (B : Finset (Fin (d - 1))) (Vy : ℝ) : ℝ :=
  (if B = ∅ then pd d + thetaW d * (pd d - (1 - Vy)) else 0) +
    qd d ^ (d - 1 - B.card) * (thetaW d * (rhoW d - 1) * (pd d - (1 - Vy)) - qd d * lamc d * Vy)

theorem qd_eq_one_sub_pd {d : ℕ} (hd : 1 ≤ d) : qd d = 1 - pd d := by
  have h : (d : ℝ) ≠ 0 := by positivity
  unfold qd pd; field_simp

/-- **(W8-1a) The expansion identity** in products of `p − σ_z` (`proof/words.md:97`). -/
theorem cB_expand {d : ℕ} (hd : 1 ≤ d) (s : Fin (d - 1) → ℝ) (Vy : ℝ) :
    w8Sum d s Vy = ∑ B ∈ (univ : Finset (Fin (d - 1))).powerset, cBT d B Vy * ∏ z ∈ B, (pd d - s z) := by
  have hq := qd_eq_one_sub_pd hd
  have hexp : ∏ z, (1 - s z) =
      ∑ B ∈ (univ : Finset (Fin (d - 1))).powerset, qd d ^ (d - 1 - B.card) * ∏ z ∈ B, (pd d - s z) := by
    calc ∏ z, (1 - s z) = ∏ z ∈ (univ : Finset (Fin (d - 1))), ((pd d - s z) + qd d) := by
          refine Finset.prod_congr rfl fun z _ => ?_; rw [hq]; ring
      _ = ∑ t ∈ (univ : Finset (Fin (d - 1))).powerset, (∏ z ∈ t, (pd d - s z)) * ∏ _z ∈ univ \ t, qd d :=
          Finset.prod_add _ _ _
      _ = _ := by
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [Finset.prod_const, Finset.card_sdiff_of_subset (Finset.subset_univ t), Finset.card_univ,
            Fintype.card_fin]
          ring
  have hR : ∑ B ∈ (univ : Finset (Fin (d - 1))).powerset, cBT d B Vy * ∏ z ∈ B, (pd d - s z) =
      (pd d + thetaW d * (pd d - (1 - Vy))) +
        (thetaW d * (rhoW d - 1) * (pd d - (1 - Vy)) - qd d * lamc d * Vy) *
          ∑ B ∈ (univ : Finset (Fin (d - 1))).powerset, qd d ^ (d - 1 - B.card) * ∏ z ∈ B, (pd d - s z) := by
    unfold cBT
    simp only [add_mul, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_eq_single (∅ : Finset (Fin (d - 1)))]
      · simp
      · intro B _ hB; rw [if_neg hB, zero_mul]
      · intro h; exact absurd (Finset.empty_mem_powerset _) h
    · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun B _ => by ring
  rw [hR]
  unfold w8Sum
  rw [hexp]
  ring

/-- **(W8-1b)** `c_∅ = 0`, from `E A = p/q` and `λ_c q^d = p/q` (`proof/words.md:97`). -/
theorem cB_empty {d : ℕ} (hd : 2 ≤ d) (Vy : ℝ) : cBT d ∅ Vy = 0 := by
  have hq0 := qd_pos hd
  have hr := one_lt_rhoW hd
  have h2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hden : 0 < 1 + (rhoW d - 1) * qd d ^ (d - 1) := by
    have : 0 < (rhoW d - 1) * qd d ^ (d - 1) := mul_pos (by linarith) (pow_pos hq0 _)
    linarith
  have h1 : thetaW d * (1 + (rhoW d - 1) * qd d ^ (d - 1)) = 1 / ((d : ℝ) - 1) := by
    unfold thetaW; rw [div_mul_cancel₀ _ hden.ne', p_div_q hd]
  have h3 : lamc d * qd d ^ (d - 1) * qd d = 1 / ((d : ℝ) - 1) := by
    rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ d)]; exact lamc_mul_qd_pow hd
  have h4 : pd d + (pd d - 1) / ((d : ℝ) - 1) = 0 := by
    have : (d : ℝ) - 1 ≠ 0 := by linarith
    have : (d : ℝ) ≠ 0 := by linarith
    unfold pd; field_simp; ring
  simp only [cBT, if_true, Finset.card_empty, Nat.sub_zero]
  have e1 : pd d + thetaW d * (pd d - (1 - Vy)) +
      qd d ^ (d - 1) * (thetaW d * (rhoW d - 1) * (pd d - (1 - Vy)) - qd d * lamc d * Vy) =
      (pd d - (1 - Vy)) * (thetaW d * (1 + (rhoW d - 1) * qd d ^ (d - 1))) -
        Vy * (lamc d * qd d ^ (d - 1) * qd d) + pd d := by ring
  rw [e1, h1, h3]
  have : (d : ℝ) - 1 ≠ 0 := by linarith
  field_simp
  field_simp at h4
  linarith

def successes (σ : Spins d) (q y : ℕ) :=
  ∑ j, successTail σ q y j * σ.side ⟨q,j⟩

/-- Share each nonempty product over all its possible retained names. -/
theorem successes_sum (hd : 2 ≤ d) (σ : Spins d) (q y : ℕ) :
    successes σ q y =
      ∑ B ∈ (univ : Finset (Fin (d-1))).powerset, cBT d B (1 - σ.a y) *
        ∏ k ∈ B, σ.side ⟨q,k⟩ := by
  unfold successes successTail
  simp only [sum_mul, Finset.sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun B _ => ?_
  by_cases hb : B = ∅
  · simp [hb,cB_empty hd]
  have hn : (B.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (card_ne_zero.mpr (nonempty_iff_ne_empty.mpr hb))
  have hc : cBT d B (1 - σ.a y) = successCoeff d B (1 - σ.a y) := by
    simp [cBT,successCoeff,hb]
  rw [hc]
  have mem (j : Fin (d - 1)) : (if j ∈ B then 1 / (B.card : ℝ) *
        successCoeff d B (1 - σ.a y) * (∏ k ∈ B.erase j, σ.side ⟨q,k⟩) else 0) *
        σ.side ⟨q,j⟩ = if j ∈ B then 1 / (B.card : ℝ) * successCoeff d B (1 - σ.a y) *
          ∏ k ∈ B, σ.side ⟨q,k⟩ else 0 := by
    by_cases hj : j ∈ B
    · rw [if_pos hj,if_pos hj,mul_assoc _ (∏ k ∈ B.erase j, σ.side ⟨q,k⟩),
        prod_erase_mul _ _ hj]
    · simp [hj]
  rw [sum_congr rfl (fun j _ => mem j), ← Finset.sum_filter]
  simp only [filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul]
  field_simp

theorem successes_vacant (hd : 2 ≤ d) (σ : Spins d) {q : ℕ} (hq : σ.a q = 0) (y : ℕ) :
    successes σ q y = w8Sum d (σ.z q) (1 - σ.a y) := by
  rw [successes_sum hd,cB_expand (by omega : 1 ≤ d)]
  simp [Spins.side,yInc,pd,hq]

theorem successes_occupied (σ : Spins d) {q : ℕ} (hq : σ.a q = 1)
    (hs : ∀ j, σ.z q j = 0) (y : ℕ) : successes σ q y = 0 := by
  simp [successes,Spins.side,yInc,hq,hs]

def Vac (σ : Spins d) (b q y : ℕ) :=
  (1 - σ.a b) * (1 - σ.a y) * ∏ j, (1 - σ.z q j)

def Binary (σ : Spins d) (b q y : ℕ) : Prop :=
  (σ.a b = 0 ∨ σ.a b = 1) ∧ (σ.a y = 0 ∨ σ.a y = 1) ∧
    ∀ j, σ.z q j = 0 ∨ σ.z q j = 1

theorem all_zero {σ : Spins d} {b q y : ℕ} (hb : Binary σ b q y) (hv : Vac σ b q y = 1) :
    σ.a b = 0 ∧ σ.a y = 0 ∧ ∀ j, σ.z q j = 0 := by
  have h : Vac σ b q y ≠ 0 := by rw [hv]; norm_num
  unfold Vac at h
  refine ⟨hb.1.resolve_right (fun he => h (by simp [he])),
    hb.2.1.resolve_right (fun he => h (by simp [he])), fun j =>
      (hb.2.2 j).resolve_right fun he => h ?_⟩
  rw [← Finset.mul_prod_erase _ (fun j => 1 - σ.z q j) (mem_univ j)]
  simp [he]

theorem aFac_eq (σ : Spins d) (q : ℕ) (hb : ∀ j, σ.z q j = 0 ∨ σ.z q j = 1) :
    aFac d (σ.blocked q) =
      thetaW d * (1 + (rhoW d - 1) * ∏ j, (1 - σ.z q j)) := by
  unfold aFac Spins.blocked
  by_cases h : ∃ j, σ.z q j = 1
  · rw [decide_eq_true h]
    obtain ⟨j,hj⟩ := h
    rw [← Finset.mul_prod_erase _ (fun j => 1 - σ.z q j) (mem_univ j)]
    simp [hj]
  · have hs (j) := (hb j).resolve_right (fun e => h ⟨j,e⟩)
    simp [hs]

/-- The input minus its continuation and successes. -/
def runDiff (σ : Spins d) (b q y : ℕ) :=
  yInc d (σ.a b) (σ.a q) +
    (1 - σ.a b) * aFac d (σ.blocked q) * yInc d (σ.a q) (σ.a y) -
    (1 - σ.a b) * successes σ q y

theorem runDiff_vacant (hd : 2 ≤ d) {σ : Spins d} {b q y : ℕ}
    (hb : Binary σ b q y) (hq : σ.a q = 0) :
    runDiff σ b q y = qd d * lamc d * Vac σ b q y := by
  rw [runDiff,successes_vacant hd σ hq,aFac_eq σ q hb.2.2]
  unfold Vac yInc w8Sum pd
  rw [hq]
  ring

theorem runDiff_full (hd : 2 ≤ d) {σ : Spins d} {b q y : ℕ}
    (hb : Binary σ b q y) (hq : σ.a q = 1) (hv : Vac σ b q y = 1) :
    runDiff σ b q y = -qd d := by
  obtain ⟨h₁,h₂,h₃⟩ := all_zero hb hv
  rw [runDiff,successes_occupied σ hq h₃,qd_eq_one_sub_pd (by omega : 1 ≤ d)]
  simp only [yInc,pd,hq,h₁,h₂]
  ring

end Success

section Update

variable {V : Type} [DecidableEq V] {P : DirectedProblem V d} {z : V}
  {σ : Finset V → Spins d} {b q y : ℕ} {A : Finset V → ℝ}

/-- A clean pivot with the two path neighbours and the remaining side slots. -/
structure Star (P : DirectedProblem V d) (z : V) (σ : Finset V → Spins d)
    (b q y : ℕ) : Prop where
  free : z ∈ P.S
  bit : ∀ I, Binary (σ I) b q y
  pivot : ∀ I, (σ I).a q = spinV I z
  nbrs : ∀ I ⊆ P.S, Vac (σ I) b q y = if ∀ v ∈ I, ¬ P.G.Adj z v then 1 else 0

theorem Star.opened (hc : Star P z σ b q y) (I : Finset V) (hI : I ⊆ P.S) :
    Vac (σ (I.erase z)) b q y = if ∀ v ∈ I, ¬ P.G.Adj z v then 1 else 0 := by
  have he : (∀ v ∈ I.erase z, ¬ P.G.Adj z v) ↔ (∀ v ∈ I, ¬ P.G.Adj z v) := by
    refine ⟨fun h v hv => ?_, fun h v hv => h v (mem_of_mem_erase hv)⟩
    by_cases hh : v = z
    · simp [hh]
    · exact h v (mem_erase.mpr ⟨hh,hv⟩)
  simp only [hc.nbrs _ ((erase_subset z I).trans hI), he]

theorem Star.filled (hc : Star P z σ b q y) {I : Finset V} (hI : I ⊆ P.S) (hi : ∀ v ∈ I, ¬ P.G.Adj z v) :
    Vac (σ (insert z I)) b q y = 1 := by
  rw [hc.nbrs _ (insert_subset hc.free hI),if_pos]
  simpa using hi

/-- W8 at a single physical pivot with an arbitrary external multiplier. -/
theorem run_update (hd : 2 ≤ d) (hc : Star P z σ b q y)
    (ha : ∀ I, A (insert z I) = A (I.erase z)) :
    expect P (fun I => A I * yInc d ((σ I).a b) ((σ I).a q)) =
      expect P (fun I => A I * (-(1 - (σ I).a b) * aFac d ((σ I).blocked q) *
        yInc d ((σ I).a q) ((σ I).a y) + (1 - (σ I).a b) * successes (σ I) q y)) := by
  have he : expect P (fun I => A I * runDiff (σ I) b q y) = 0 := by
    apply two_fill_zero hd hc.free
    intro I hi
    have hI := ((mem_indepSets_iff _).mp hi).1
    have hq : (σ (I.erase z)).a q = 0 := by simp [hc.pivot,spinV]
    rw [runDiff_vacant hd (hc.bit _) hq, hc.opened I hI]
    split_ifs with h
    · rw [runDiff_full hd (hc.bit _) (by simp [hc.pivot,spinV]) (hc.filled hI h),ha]
      ring
    · ring
  rw [← sub_eq_zero]
  refine Eq.trans ?_ he
  unfold expect
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun I _ => ?_
  simp only [runDiff]
  ring


end Update

/-! ## W6. Expand on the very sublists and booleans of `sdProducts`.

As in ConcreteCA1L_W67.lean:178–234, subtract orders zero and one from
the vacancy product. Using a list recurrence here allows repeated values
and keeps separate occurrences with equal incidence values.
-/

section Elementary

private def term (q : ℝ) (n j : ℕ) (t : List ℝ) :=
  if j ≤ t.length then q ^ (n - t.length) * t.prod else 0

private def high (q : ℝ) (j : ℕ) (l : List ℝ) :=
  (l.sublists'.map (term q l.length j)).sum

private lemma high_cons (q a : ℝ) (l : List ℝ) (j : ℕ) :
    high q j (a :: l) = q * high q j l + a * high q (j-1) l := by
  simp only [high, List.sublists'_cons,List.map_append,List.map_map,List.sum_append,
    List.length_cons, ← List.sum_map_mul_left]
  congr 1
  · refine congrArg List.sum (List.map_congr_left fun t ht => ?_)
    have hl := (List.mem_sublists'.mp ht).length_le
    unfold term
    rw [show l.length + 1 - t.length = l.length - t.length + 1 by omega, pow_succ]
    split <;> ring
  · refine congrArg List.sum (List.map_congr_left fun t _ => ?_)
    simp only [Function.comp_apply,term,List.length_cons,Nat.add_sub_add_right,List.prod_cons,
      show j ≤ t.length + 1 ↔ j - 1 ≤ t.length by omega]
    split <;> ring

private theorem expand_high (q : ℝ) (l : List ℝ) :
    high q 0 l = (l.map (q + ·)).prod ∧
    high q 1 l = (l.map (q + ·)).prod - q ^ l.length ∧
    q * high q 2 l = q * ((l.map (q + ·)).prod - q ^ l.length) - q ^ l.length * l.sum := by
  induction l with
  | nil => simp [high,term]
  | cons a l ih =>
    obtain ⟨h0,h1,h2⟩ := ih
    simp only [high_cons, Nat.reduceSub, h0,h1,List.map_cons,List.prod_cons,List.length_cons,
      pow_succ,List.sum_cons]
    refine ⟨by ring,by ring,?_⟩
    rw [h2]
    ring

abbrev Choice (d : ℕ) := List (Fin (d - 1)) × Bool × Bool

def pack (x : Fin (d-1) → ℝ) (b f : ℝ) (c : Choice d) : List ℝ :=
  let l := c.1.map x
  let l' := if c.2.2 then f :: l else l
  if c.2.1 then b :: l' else l'

private def choices (d : ℕ) : List (Choice d) :=
  (labels d).sublists.flatMap fun sl => [true, false].flatMap fun bk =>
    [true, false].map fun fw => (sl, bk, fw)

/-- Expand by either one of the two path incidences before the side sublists. -/
private theorem choices_sum (x : Fin (d-1) → ℝ) (b f : ℝ) (H : List ℝ → ℝ) :
    ((choices d).map fun c => H (pack x b f c)).sum =
      ((b :: f :: (labels d).map x).sublists'.map H).sum := by
  rw [choices, SCGen.sum_map_flatMap]
  refine Eq.trans (((List.sublists_perm_sublists' (labels d)).map _).sum_eq) ?_
  simp only [List.flatMap_cons,List.flatMap_nil,List.map_cons,List.map_nil,List.append_nil,
    List.cons_append,List.sum_cons,List.sum_nil,add_zero,List.sublists'_cons,
    List.sublists'_map,List.map_append,List.sum_append,List.map_map,Function.comp_def,
    List.sum_map_add,pack,if_true,Bool.false_eq_true,if_false]
  simp [List.map_const']
  abel

private theorem weighted_choices (x : Fin (d-1) → ℝ) (b f : ℝ) :
    ((sdProducts d).map fun c => singletonCoeff d (pack x b f c).length * (pack x b f c).prod).sum =
    ((choices d).map fun c => singletonCoeff d (pack x b f c).length * (pack x b f c).prod).sum := by
  unfold sdProducts choices
  generalize (List.flatMap _ (labels d).sublists : List (Choice d)) = l
  induction l with
  | nil => rfl
  | cons c l ih =>
    rcases c with ⟨xs,a,c⟩
    rw [List.filter_cons,List.map_cons,List.sum_cons]
    by_cases hh : 2 ≤ xs.length + (if a then 1 else 0) + (if c then 1 else 0)
    · rw [if_pos (decide_eq_true hh),List.map_cons,List.sum_cons,ih]
    · rw [if_neg (fun h => hh (of_decide_eq_true h)),ih]
      have h : ¬ 2 ≤ (pack x b f (xs,a,c)).length := by
        cases a <;> cases c <;> simp [pack] at hh ⊢ <;> omega
      rw [singletonCoeff,if_neg h,zero_mul,zero_add]

theorem sd_sum (hd : 2 ≤ d) (x : Fin (d-1) → ℝ) (b f : ℝ) :
    ((sdProducts d).map fun c => singletonCoeff d (pack x b f c).length * (pack x b f c).prod).sum =
     qd d + b + f + (∑ j, x j) -
       ((d:ℝ) - 1) * lamc d * (qd d + b) * (qd d + f) * ∏ j, (qd d + x j) := by
  let l := b :: f :: (labels d).map x
  have hl : l.length = d + 1 := by simp [l,labels]; omega
  let K := -((d:ℝ) - 1) * lamc d
  have hsum : ((choices d).map fun c =>
      singletonCoeff d (pack x b f c).length * (pack x b f c).prod).sum = K * high (qd d) 2 l := by
    rw [choices_sum x b f (fun t => singletonCoeff d t.length * t.prod)]
    unfold high
    rw [← List.sum_map_mul_left]
    refine congrArg List.sum (List.map_congr_left fun t _ => ?_)
    simp only [term,singletonCoeff,hl,K]
    split <;> ring
  have he := (expand_high (qd d) l).2.2
  have hq : K * qd d ^ d = -1 := by
    have hd1 : (d:ℝ) - 1 ≠ 0 := by
      have : (2:ℝ) ≤ d := by exact_mod_cast hd
      linarith
    unfold K
    rw [mul_assoc,lamc_mul_qd_pow hd]
    field_simp
  rw [weighted_choices,hsum]
  have hp := qd_pos hd
  apply mul_left_cancel₀ hp.ne'
  rw [mul_left_comm,he,hl,pow_succ,Fin.prod_univ_def, Fin.sum_univ_def]
  simp only [l,labels,List.map_cons,List.prod_cons,List.map_map,Function.comp_def,List.sum_cons]
  rw [show ((d:ℝ) - 1) * lamc d = -K by unfold K; ring]
  linear_combination -(qd d * (qd d + b + f + ((List.finRange (d-1)).map x).sum)) * hq

end Elementary


section Singleton

def sideSum (σ : Spins d) (p : ℕ) := ∑ j, σ.side ⟨p,j⟩

def dZero (σ : Spins d) (p : ℕ) :=
  sideSum σ p + σ.forward (p,.F) + (d : ℝ) * σ.forward (p-1,.F)

def incidences (σ : Spins d) (p : ℕ) (c : Choice d) :=
  pack (fun j => σ.side ⟨p,j⟩) (σ.path p .L) (σ.path p .R) c

def singleton (σ : Spins d) (p : ℕ) :=
  ((sdProducts d).map fun c =>
    singletonCoeff d (incidences σ p c).length * (incidences σ p c).prod).sum

private theorem back_eq (hd : 2 ≤ d) {p : ℕ} (hp : 0 < p) {σ : Spins d} (hq : σ.a p = 0) :
    (d:ℝ) * σ.forward (p-1,.F) = qd d + σ.path p .L := by
  simp only [Spins.forward,Spins.path,fPiv,yInc,Nat.sub_add_cancel hp,hq,if_true]
  have : (d:ℝ) ≠ 0 := by positivity
  unfold qd
  field_simp
  ring

theorem singleton_vacant (hd : 2 ≤ d) {p : ℕ} (hp : 0 < p) {σ : Spins d} (hq : σ.a p = 0) :
    dZero σ p - singleton σ p = ((d:ℝ)-1) * lamc d * Vac σ (p-1) p (p+1) := by
  unfold dZero singleton incidences
  rw [sd_sum hd,back_eq hd hp hq]
  have he (z : ℝ) : qd d + yInc d (σ.a p) z = 1 - z := by
    rw [qd_eq_one_sub_pd (by omega : 1 ≤ d),hq]
    unfold pd yInc
    ring
  change _ + σ.path p .R + _ - _ = _
  unfold Vac sideSum
  have h₁ : qd d + σ.path p .L = 1 - σ.a (p-1) := he _
  have h₂ : qd d + σ.path p .R = 1 - σ.a (p+1) := he _
  have h₃ (j : Fin (d-1)) : qd d + σ.side ⟨p,j⟩ = 1 - σ.z p j := he _
  simp only [h₁,h₂,h₃]
  ring

theorem singleton_full (hd : 2 ≤ d) {p : ℕ} (hp : 0 < p) {σ : Spins d} (hq : σ.a p = 1)
    (hb : Binary σ (p-1) p (p+1)) (hv : Vac σ (p-1) p (p+1) = 1) :
    dZero σ p - singleton σ p = 1 - d := by
  obtain ⟨hl,hr,hs⟩ := all_zero hb hv
  have hq' : (qd d) - ((d:ℝ) - 1) * lamc d * qd d * qd d * qd d ^ (d-1) = 0 := by
    have hd' : (d:ℝ) - 1 ≠ 0 := by
      have : (2:ℝ) ≤ d := by exact_mod_cast hd
      linarith
    have hh : lamc d * qd d * qd d ^ (d-1) = 1 / ((d:ℝ)-1) := by
      rw [mul_assoc,← pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ d),lamc_mul_qd_pow hd]
    rw [show ((d:ℝ)-1) * lamc d * qd d * qd d * qd d ^ (d-1) =
      qd d * ((d:ℝ)-1) * (lamc d * qd d * qd d ^ (d-1)) by ring, hh]
    field_simp
    ring
  have hz : singleton σ p = 0 := by
    unfold singleton incidences
    rw [sd_sum hd]
    simpa [Spins.path,Spins.side,yInc,hq,hs,hl,hr] using hq'
  rw [hz]
  simp [dZero,sideSum,Spins.forward,Spins.side,fPiv,yInc,hl,hr,hs,hq,Nat.sub_add_cancel hp]
  have : (d:ℝ) ≠ 0 := by positivity
  field_simp

variable {V : Type} [DecidableEq V] {P : DirectedProblem V d} {z : V}
  {σ : Finset V → Spins d} {p : ℕ} {A : Finset V → ℝ}

/-- The two-filling identity for all terms of the singleton list together. -/
theorem singleton_zero (hd : 2 ≤ d) (hp : 0 < p) (hc : Star P z σ (p-1) p (p+1))
    (ha : ∀ I, A (insert z I) = A (I.erase z)) :
    expect P (fun I => A I * (dZero (σ I) p - singleton (σ I) p)) = 0 := by
  apply two_fill_zero hd hc.free
  intro I hi
  have hI := ((mem_indepSets_iff _).mp hi).1
  have hq : (σ (I.erase z)).a p = 0 := by simp [hc.pivot,spinV]
  rw [singleton_vacant hd hp hq,hc.opened I hI]
  split_ifs with h
  · rw [singleton_full hd hp (by simp [hc.pivot,spinV]) (hc.bit _) (hc.filled hI h),ha]
    ring
  · ring

/-- The untruncated chain before W7. -/
def chainValue (σ : Spins d) (p : ℕ) (e f : ℝ) :=
  (chain p e f [.sM]).eval σ +
  (f + ((d:ℝ)-1) * e) / (2*d) * singleton σ p +
  (chain p e f [.sTp]).eval σ + (chain p e f [.sTm]).eval σ

theorem scalar_chain (hd : 2 ≤ d) (hp : 0 < p) (hc : Star P z σ (p-1) p (p+1))
    (ha : ∀ I, A (insert z I) = A (I.erase z)) (e f : ℝ) :
    expect P (fun I => A I * (e * sideSum (σ I) p + f * (σ I).forward (p,.F))) =
      expect P (fun I => A I * chainValue (σ I) p e f) := by
  let c := (f + ((d:ℝ)-1) * e) / (2*d)
  have he := singleton_zero hd hp hc (A := fun I => c * A I) (fun I => by rw [ha])
  rw [← sub_eq_zero]
  refine Eq.trans ?_ he
  unfold expect
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun I _ => ?_
  have : (d:ℝ) ≠ 0 := by positivity
  simp only [chainValue,chain,Factor.eval,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,
    dZero,c,Spins.forward,sideSum]
  field_simp
  ring

end Singleton

/-! The incidence(s) chosen for outward runs are the only ones not included
in D3's `singletonFactor`. -/

def outward (σ : Spins d) (p : ℕ) (c : Choice d) :=
  match c.1 with
  | [] => σ.path p .L * σ.path p .R
  | [_] => if c.2.1 then σ.path p .L else σ.path p .R
  | _ => 1

theorem singleton_factor (σ : Spins d) (p : ℕ) (a : ℝ) (c : Choice d) (hc : c ∈ sdProducts d) :
    (singletonFactor a p c.1 c.2.1 c.2.2).eval σ * outward σ p c =
      a * (singletonCoeff d (incidences σ p c).length * (incidences σ p c).prod) := by
  have h := of_decide_eq_true (List.mem_filter.mp hc).2
  rcases c with ⟨_ | ⟨u,_ | ⟨v,l⟩⟩,b,f⟩ <;> cases b <;> cases f <;>
    simp [singletonFactor,Factor.eval,outward,incidences,pack,Function.comp_def,
      Nat.add_comm,show ∀ n : ℕ, 2 ≤ 1 + (1+n) by intro n; omega] at h ⊢ <;> ring


/-- The sD block contains one term for each list choice after supplying the
path incidences assigned to the runs. -/
theorem chain_products (σ : Spins d) (p : ℕ) (e f : ℝ) :
    ((sdProducts d).map fun c =>
      (chain p e f [.sD c.1 c.2.1 c.2.2]).eval σ * outward σ p c).sum =
        (f + ((d:ℝ)-1)*e) / (2*d) * singleton σ p := by
  unfold singleton
  rw [← List.sum_map_mul_left]
  exact congrArg List.sum (List.map_congr_left fun c hc => singleton_factor σ p _ c hc)


section Enumeration
open SC.Phi.N.lemmaB_inj_aux

def leafSite (a : ℕ) (j : Side d) : Site := (j.piv-a, j.lab.val+1)

theorem side_mem_iff {j : Side d} {a n : ℕ} :
    j ∈ sidesRange d a n ↔ a ≤ j.piv ∧ j.piv < a+n := by
  refine ⟨mem_sidesRange,fun hj => ?_⟩
  refine List.mem_flatMap.mpr ⟨j.piv,?_,List.mem_map.mpr ⟨j.lab,by simp [labels],rfl⟩⟩
  rw [List.mem_range']
  exact ⟨j.piv-a,by omega,by simp;omega⟩

theorem sites_nd (a n : ℕ) {J : List (Side d)} (h : J.Sublist (sidesRange d a n)) :
    (J.map (leafSite a)).Nodup := by
  refine ((sidesRange_nd a n).sublist h).map_on fun j hj k hk he => ?_
  have := (mem_sidesRange (h.subset hj)).1
  have := (mem_sidesRange (h.subset hk)).1
  rcases j with ⟨i,l⟩
  rcases k with ⟨m,r⟩
  simp only [leafSite,Prod.mk.injEq,Nat.add_right_cancel_iff] at he
  exact congrArg₂ Side.mk (by simp only at *;omega) (Fin.ext he.2)

theorem sites_mem {a n i j : ℕ} :
    (i,j) ∈ (sidesRange d a n).map (leafSite a) ↔ i < n ∧ 1 ≤ j ∧ j < d := by
  constructor
  · intro h
    obtain ⟨⟨q,l⟩,hq,hq'⟩ := List.mem_map.mp h
    rw [side_mem_iff] at hq
    simp only [leafSite,Prod.mk.injEq] at hq'
    simp only at hq
    omega
  · intro h
    exact List.mem_map.mpr ⟨⟨a+i,⟨j-1,by omega⟩⟩,side_mem_iff.mpr
      ⟨Nat.le_add_right _ _,Nat.add_lt_add_left h.1 a⟩,Prod.ext (by simp [leafSite])
        (show j-1+1=j by omega)⟩

theorem leaves_C (hd : 2 ≤ d) (v : WWord d) {i : ℕ} {f : FM}
    (hf : v.st = .U2 i f) (hi : v.s ≤ i) (F : Site → ℝ) :
    ∑ y ∈ leaves v, F y =
      ((sidesRange d v.s (i-v.s)).map fun y => F (leafSite v.s y)).sum + F (0,d) := by
  let J := (sidesRange d v.s (i-v.s)).map (leafSite v.s)
  have hJ : J.Nodup := sites_nd _ _ (List.Sublist.refl _)
  have he : leaves v = insert (0,d) J.toFinset := by
    ext ⟨a,b⟩
    simp only [J,leaves,pins,width,hf,Cat.catFree,Cat.catSites,
      if_pos (show 0 < i + 1 - v.s by omega),mem_filter,mem_sdiff,mem_union,mem_insert,
      mem_singleton,mem_product,mem_range,mem_image,mem_Ico,List.mem_toFinset,sites_mem,
      Prod.mk.injEq]
    constructor
    · rintro ⟨⟨h,h'⟩,hb⟩
      rcases h with ⟨ha,hb'⟩ | h | h
      · right
        by_cases he : a = i + 1 - v.s - 1
        · exact (h' (Or.inr (Or.inr ⟨b,⟨by omega,hb'⟩,he.symm,rfl⟩))).elim
        · omega
      · exact Or.inl h
      · exact (h' (Or.inr (Or.inl h))).elim
    · rintro (h|h)
      · refine ⟨⟨Or.inr (Or.inl h),?_⟩,by omega⟩
        rintro (h|h|⟨j,h,h'⟩) <;> omega
      · refine ⟨⟨Or.inl ⟨by omega,by omega⟩,?_⟩,by omega⟩
        rintro (hh|hh|⟨j,hj,h'⟩) <;> omega
  rw [he,sum_insert (by simp [J,sites_mem]),List.sum_toFinset F hJ,List.map_map,add_comm]
  rfl

def others (v : WWord d) (j : Side d) :=
  (sidesRange d v.s (v.e+1-v.s)).filter (fun y => decide (y ≠ j))

theorem leaves_B (hd : 2 ≤ d) (v : WWord d) {j : Side d}
    (hv : v.st = .U1 j) (h₁ : v.s ≤ j.piv) (h₂ : j.piv ≤ v.e) (F : Site → ℝ) :
    ∑ y ∈ leaves v, F y =
      ((others v j).map fun y => F (leafSite v.s y)).sum + F (0,d) + F (width v-1,d+1) := by
  let J := (others v j).map (leafSite v.s)
  have hJ : J.Nodup := sites_nd _ _ (List.filter_sublist ..)
  have hm (a b : ℕ) : (a,b) ∈ J ↔
      (a < v.e+1-v.s ∧ 1 ≤ b ∧ b < d) ∧ (a,b) ≠ leafSite v.s j := by
    rw [← sites_mem (a := v.s)]
    constructor
    · intro h
      obtain ⟨y,hy,he⟩ := List.mem_map.mp h
      obtain ⟨hy,hne⟩ := List.mem_filter.mp hy
      refine ⟨List.mem_map.mpr ⟨y,hy,he⟩,fun e => (of_decide_eq_true hne) ?_⟩
      have hin := mem_sidesRange hy
      have hz := he.trans e
      simp only [leafSite,Prod.mk.injEq,Nat.add_right_cancel_iff] at hz
      exact (show y = j from by
        rcases y with ⟨a,b⟩
        rcases j with ⟨i,l⟩
        simp only at hin h₁ hz
        exact congrArg₂ Side.mk (by omega) (Fin.ext hz.2))
    · rintro ⟨h,h'⟩
      obtain ⟨y,hy,he⟩ := List.mem_map.mp h
      exact List.mem_map.mpr ⟨y,List.mem_filter.mpr ⟨hy,decide_eq_true
        (by intro e; subst y; exact h' he.symm)⟩,he⟩
  have he : leaves v = insert (width v-1,d+1) (insert (0,d) J.toFinset) := by
    ext ⟨a,b⟩
    simp only [leaves,pins,width,hv,Cat.catFree,Cat.catSites,SC.Phi.Rec.span,
      if_pos (show 0 < v.e + 1 - v.s by omega),mem_filter,mem_sdiff,mem_union,mem_insert,
      mem_singleton,mem_product,mem_range,List.mem_toFinset,hm,leafSite,ne_eq,Prod.mk.injEq]
    have := j.lab.isLt
    omega
  rw [he,sum_insert (by simp [hm]),sum_insert (by simp [hm]),List.sum_toFinset F hJ]
  simp only [Function.comp_def,J,List.map_map]
  ring

end Enumeration


section Native
variable (v : WWord d) (F : Table d)

def secondary (σ : Spins d) (y : Site) :=
  yInc d (σ.a (v.s + y.1)) (σ.read v.s y) * projected v F y σ

theorem secondary_L (hd : 2 ≤ d) (σ : Spins d) :
    secondary v F σ (0,d) = σ.path v.s .L * projected v F (0,d) σ := by
  simp [secondary,Spins.path,Spins.read,show d ≠ 0 by omega]

theorem secondary_R (hd : 2 ≤ d) (σ : Spins d) (he : v.s ≤ v.e) (hw : width v = v.span) :
    secondary v F σ (width v - 1,d+1) = σ.path v.e .R * projected v F (width v-1,d+1) σ := by
  have : v.s + (width v - 1) = v.e := by rw [hw,SC.Phi.Rec.span]; omega
  simp [secondary,Spins.path,Spins.read,this]

theorem secondary_side (σ : Spins d) (y : Side d) (hy : v.s ≤ y.piv) :
    secondary v F σ (leafSite v.s y) =
      σ.side y * projected v F (leafSite v.s y) σ := by
  have h : y.lab.val + 1 < d := by omega
  simp [secondary,leafSite,Spins.read,h,Spins.side,Nat.add_sub_of_le hy]

theorem leaf_eq (σ : Spins d) {y : Site} (hy : y ∈ leaves v)
    (hp : (if (y.1,0) ∈ σ.embed v then (1:ℝ) else 0) = σ.a (v.s+y.1))
    (hb : σ.read v.s y = 0 ∨ σ.read v.s y = 1) :
    leafValue v F σ y = secondary v F σ y := by
  have h : (if y ∈ σ.embed v then (1:ℝ) else 0) = σ.read v.s y := by
    rcases hb with hh | hh <;> simp [Spins.embed,(mem_filter.mp hy).1,hh]
  simp only [secondary,leafValue,hp,h]

end Native

end CritFPTAS.CA1V2J.P3
end
