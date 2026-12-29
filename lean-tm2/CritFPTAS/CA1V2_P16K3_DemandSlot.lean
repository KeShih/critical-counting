import CritFPTAS.CA1V2_P16K3_JointOrdered
import CritFPTAS.CA1V2_P16_alt_agy_OptShortBijection
import CritFPTAS.CA1V2_P16_alt_agy_RowBounds
import CritFPTAS.CA1V2_P7K_S3w_Frame
import CritFPTAS.SCLevelsN_n6_row

/-! Sum all demand tags at one slot. The arm discount pays for the residual
exponential loss after cancelling the size of each sphere of simple paths. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.DemandSum
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words P16
open ConcreteC (vEnc vDec)
open scoped Classical
open private SCLevels.N.card_arms_succ_le from CritFPTAS.SCLevelsN_n6_row

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 4096

variable {d : ℕ}

def price (d : ℕ) : ℝ :=
  2 * ((2 * (d+1) + 1 : ℕ) : ℝ) * (1 - Real.exp (-(Real.log d / 16384)))⁻¹

private theorem ratio_lt (hd : 2 ≤ d) : Real.exp (-(Real.log d / 16384)) < 1 := by
  have hl : 0 < Real.log d := Real.log_pos (by exact_mod_cast (show 1 < d by omega))
  exact Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (by positivity))

theorem price_pos (hd : 2 ≤ d) : 0 < price d := by
  have h := sub_pos.mpr (ratio_lt hd)
  unfold price
  positivity

private def tags (x : Instc d) (A : List x.V) : Finset (CA2.Key x.V) :=
  let z := A.getLast?.getD x.P.root
  insert (D4.physical z) ((SC.Cover.incTags x.P.GS z).image D4.phase)

private theorem tags_card (x : Instc d) (A : List x.V) :
    (tags x A).card ≤ 2 * (d+1) + 1 :=
  (card_insert_le _ _).trans
    (Nat.add_le_add_right (card_image_le.trans (altAgy.incTags_card_le x _)) 1)

private theorem demand_shape (x : Instc d) (w : Word d x.t) {i : ℕ} {s : Fin d}
    {r : RowD} (hr : r ∈ D4.outputs x w i s) (hd : D4.demand r) :
    ∃ A ∈ D4.arms x w i s false, ∃ b ∈ tags x A,
      D4.tagOf x r = some b ∧ r.legs = [A.map vEnc] := by
  obtain ⟨A,ha,hr⟩ := List.mem_flatMap.mp hr
  let z := A.getLast?.getD x.P.root
  refine ⟨A,ha,?_⟩
  rcases List.mem_cons.mp hr with rfl | hr
  · refine ⟨D4.physical z,mem_insert_self ..,?_,rfl⟩
    change some (D4.physical (vDec x.P (vEnc z))) = _
    rw [ConcreteC.vDec_vEnc]
  obtain ⟨u,hu,hr⟩ := List.mem_flatMap.mp hr
  rcases List.mem_cons.mp hr with rfl | hr
  · refine ⟨D4.phase u,mem_insert_of_mem (mem_image_of_mem _ (mem_toList.mp hu)),?_,rfl⟩
    change some (D4.phase (D4.undart x (D4.dart u))) = _
    simp [D4.undart,D4.dart,Nat.unpair_pair,ConcreteC.vDec_vEnc]
  obtain ⟨⟨e,test⟩,_,he⟩ := List.mem_filterMap.mp hr
  dsimp only at he
  split at he
  · contradiction
  cases he
  exact False.elim (by simp [D4.demand] at hd)

private theorem atSlot_shape (L : Plan d) (x : Instc d) (w : Word d x.t) {wd i : ℕ}
    {name : Option (TieName d)} {s : Fin d} {q : D4.Inc d}
    (hq : q ∈ D4.atSlot L x w wd i name s) (hd : D4.demand q.1) :
    ∃ A ∈ D4.arms x w i s false, ∃ b ∈ tags x A,
      D4.tagOf x q.1 = some b ∧ q.1.legs = [A.map vEnc] := by
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq
  obtain ⟨v, hv, hrv⟩ := List.mem_flatMap.mp hr
  obtain ⟨u, hu, hvu⟩ := List.mem_flatMap.mp hv
  obtain ⟨tm,rh,qr,rfl⟩ := P7K.S3w.terms_form hrv
  have hd' : D4.demand u := by
    rcases P7K.S3w.alternatives_form hvu with rfl | ⟨k,b,_,rfl⟩ <;> exact hd
  rcases List.mem_cons.mp hu with rfl | hu
  · simp [D4.demand,D4.vacant] at hd'
  obtain ⟨A,hA,c,hc,htag,hleg⟩ := demand_shape x w hu hd'
  refine ⟨A,hA,c,hc,?_,?_⟩
  · unfold D4.tagOf at htag ⊢
    rcases P7K.S3w.alternatives_form hvu with rfl | ⟨k,b,_,rfl⟩ <;> exact htag
  · rcases P7K.S3w.alternatives_form hvu with rfl | ⟨k,b,_,rfl⟩ <;> exact hleg

private theorem layer (hd : 2 ≤ d) (n : ℕ) {K : ℝ} (hK : 0 ≤ K) :
    (((d+1)*d^n : ℕ) : ℝ) *
      (((2*(d+1)+1 : ℕ) : ℝ) * (K * (((d : ℝ)⁻¹) ^ (n + 1) *
        Real.exp (Real.log d / 16384 * ((n+1 : ℕ) : ℝ))) *
        Real.exp (-(Real.log d / 8192 * ((n+1 : ℕ) : ℝ))))) ≤
    K * (2 * ((2*(d+1)+1 : ℕ) : ℝ)) * Real.exp (-(Real.log d / 16384)) ^ n := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have hq := ratio_lt hd
  set C : ℝ := ((2*(d+1)+1 : ℕ) : ℝ)
  have hC : 0 ≤ C := by unfold C; positivity
  have hx :
      Real.exp (Real.log d / 16384 * ((n+1 : ℕ) : ℝ)) *
        Real.exp (-(Real.log d / 8192 * ((n+1 : ℕ) : ℝ))) =
      Real.exp (-(Real.log d / 16384)) ^ (n+1) := by
    rw [← Real.exp_add, ← Real.exp_nat_mul]
    congr 1
    ring
  have hc : (((d+1)*d^n : ℕ) : ℝ) * ((d : ℝ)⁻¹) ^ (n+1) ≤ 2 := by
    push_cast
    rw [inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity), pow_succ]
    nlinarith [mul_nonneg (show 0 ≤ (d : ℝ) - 1 by linarith) (pow_nonneg hd0.le n)]
  calc
    _ = (K * C * ((((d+1)*d^n : ℕ) : ℝ) * ((d : ℝ)⁻¹) ^ (n+1))) *
        Real.exp (-(Real.log d / 16384)) ^ (n+1) := by rw [← hx]; ring
    _ ≤ (K * C * 2) * Real.exp (-(Real.log d / 16384)) ^ n :=
      mul_le_mul (mul_le_mul_of_nonneg_left hc (mul_nonneg hK hC))
        (by rw [pow_succ]; exact mul_le_of_le_one_right (by positivity) hq.le)
        (by positivity) (by positivity)
    _ = _ := by ring

theorem atSlot (hd : 2 ≤ d) (L : Plan d) (x : Instc d) (w : Word d x.t)
    (ht : 1 ≤ x.t) (hw : (x.P.bareRun w).isSome)
    (wd i : ℕ) (hi : i ≤ x.t) (name : Option (TieName d)) (s : Fin d)
    {v : D4.Inc d → ℝ} {K : ℝ} (hK : 0 ≤ K) (hv : ∀ q, 0 ≤ v q)
    (hA : ∀ (A : List x.V) (b : CA2.Key x.V),
      (∑ q ∈ (D4.atSlot L x w wd i name s).toFinset.filter
        (fun q => D4.tagOf x q.1 = some b ∧ q.1.legs = [A.map vEnc]), v q) ≤
        K * (((d : ℝ)⁻¹) ^ (A.length - 1) *
          Real.exp (Real.log d / 16384 * ((A.length - 1 : ℕ) : ℝ)))) :
    (∑ q ∈ (D4.atSlot L x w wd i name s).toFinset.filter (fun q => D4.demand q.1),
        v q * Real.exp (-(Real.log d / 8192 * (((D4.mainLeg q.1).length - 1 : ℕ) : ℝ)))) ≤
      K * price d := by
  let N := Fintype.card x.V
  let B (n : ℕ) := SCLevels.arms x.P.GS (SCB25.bareVtx x.P w) i (n+1)
  let I := (range N).sigma fun n => (B n).sigma fun A => tags x A
  let T := (D4.atSlot L x w wd i name s).toFinset
  let S := T.filter fun q => D4.demand q.1
  let E (r : ℕ) := Real.exp (-(Real.log d / 8192 * (r : ℝ)))
  let F (q : D4.Inc d) := v q * E ((D4.mainLeg q.1).length - 1)
  let P (A : List x.V) (b : CA2.Key x.V) (q : D4.Inc d) :=
    D4.tagOf x q.1 = some b ∧ q.1.legs = [A.map vEnc]
  have hF (q) : 0 ≤ F q := mul_nonneg (hv q) (Real.exp_pos _).le
  have hcov : ∀ q ∈ S, ∃ z ∈ I, P z.2.1 z.2.2 q := by
    intro q hq
    obtain ⟨htq,hdq⟩ := mem_filter.mp hq
    obtain ⟨A,hA,b,hb,hh⟩ :=
      atSlot_shape L x w (List.mem_toFinset.mp htq) hdq
    obtain ⟨hl,hc,harm⟩ := altAgy.arms_false_mem_SCLevels_arms x ht w hw hi s hA
    have hm : A ∈ B (A.length - 2) := by
      unfold B
      rw [show A.length - 2 + 1 = A.length - 1 by omega]
      exact harm
    refine ⟨⟨A.length - 2,A,b⟩, mem_sigma.mpr ⟨mem_range.mpr ?_,mem_sigma.mpr ⟨hm,hb⟩⟩,hh⟩
    change A.length - 2 < Fintype.card x.V
    omega
  change ∑ q ∈ S, F q ≤ _
  refine (altAgy.sum_le_sum_filter_of_exists S I (fun z => P z.2.1 z.2.2) F hF hcov).trans ?_
  unfold I
  rw [Finset.sum_sigma]
  have hgeom := altAgy.sum_geom_le_inv (Real.exp_pos _).le (ratio_lt hd) N
  let C : ℝ := ((2*(d+1)+1 : ℕ) : ℝ)
  have hC : 0 ≤ C := by unfold C; positivity
  calc
    _ ≤ ∑ n ∈ range N, K * (2*C) * Real.exp (-(Real.log d / 16384)) ^ n := by
      refine sum_le_sum fun n _ => ?_
      rw [Finset.sum_sigma]
      let R := K * (((d : ℝ)⁻¹) ^ (n + 1) *
        Real.exp (Real.log d / 16384 * ((n+1 : ℕ) : ℝ))) * E (n+1)
      have hR : 0 ≤ R := by unfold R E; positivity
      have hcard : (B n).card ≤ (d+1)*d^n :=
        SCLevels.N.card_arms_succ_le x.P.GS x.P.GS_degree_le _ i n
      refine le_trans ?_ (layer hd n hK)
      calc
        _ ≤ ∑ _A ∈ B n, C * R := by
          refine sum_le_sum fun A hmem => ?_
          have hlen : A.length - 1 = n + 1 := by
            have hh := ((SCLevels.mem_arms x.P.GS).mp hmem).2
            omega
          calc
            _ ≤ ∑ _b ∈ tags x A, R := by
              refine sum_le_sum fun b _ => ?_
              have hsub : S.filter (P A b) ⊆ T.filter (P A b) := by
                intro q hq
                obtain ⟨hs,hp⟩ := mem_filter.mp hq
                exact mem_filter.mpr ⟨(mem_filter.mp hs).1,hp⟩
              refine (sum_le_sum_of_subset_of_nonneg hsub (fun q _ _ => hF q)).trans ?_
              calc
                _ = (∑ q ∈ T.filter (P A b), v q) * E (n+1) := by
                  rw [sum_mul]
                  refine sum_congr rfl fun q hq => ?_
                  have hp : P A b q := (mem_filter.mp hq).2
                  simp [F,D4.mainLeg,hp.2,hlen]
                _ ≤ R := by
                  have hh := hA A b
                  rw [hlen] at hh
                  exact mul_le_mul_of_nonneg_right hh (Real.exp_pos _).le
            _ ≤ C * R := by
              rw [sum_const,nsmul_eq_mul]
              exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (tags_card x A)) hR
        _ ≤ _ := by
          rw [sum_const,nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (mul_nonneg hC hR)
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      unfold price
      rw [← mul_assoc K (2 * ((2 * (d+1) + 1 : ℕ) : ℝ))]
      exact mul_le_mul_of_nonneg_left hgeom (by positivity)

theorem demand_bucket_eq (L : Plan d) (x : Instc d) (w : Word d x.t) (wd i : ℕ)
    (name : Option (TieName d)) (s : Fin d) :
    (Joint.bucket (D4.atSlot L x w wd i name s)).filter (fun q => D4.demand q.1) =
      (D4.atSlot L x w wd i name s).toFinset.filter (fun q => D4.demand q.1) := by
  have demand_offered (q : D4.Inc d) :
      D4.demand (Joint.offered q).1 = D4.demand q.1 := by
    have h : (Joint.offered q).1.ch = q.1.ch := by
      unfold Joint.offered
      split_ifs
      · rfl
      · rfl
      · unfold Joint.plain Joint.eraseMatrix ReqLayout.scal D4.eraseRow
        split_ifs
        rfl
    simp only [D4.demand,h]

  have offered_eq_self {q : D4.Inc d}
      (hq : q ∈ D4.atSlot L x w wd i name s) (hd : D4.demand q.1) : Joint.offered q = q := by
    have hm : q.1.ch ≠ .mat := by intro h; simp [D4.demand,h] at hd
    rw [Joint.offered,if_neg hm,if_pos hd]
    have hf := (P7K.S3w.atSlot_facts hq).2.2.2.2
    have h₁ := hf.tgt
    have h₂ := hf.decl
    have h₃ := hf.wit
    have h₄ := hf.out
    have h₅ := hf.rcv
    rcases q with ⟨r,u⟩
    cases r
    cases u
    dsimp only at h₁ h₂ h₃ h₄ h₅
    subst_vars
    rfl

  ext q
  simp only [mem_filter,Joint.bucket,List.mem_toFinset,List.mem_map]
  constructor
  · rintro ⟨⟨r,hr,rfl⟩,hd⟩
    rw [demand_offered] at hd
    rw [offered_eq_self hr hd]
    exact ⟨hr,hd⟩
  · rintro ⟨hr,hd⟩
    exact ⟨⟨q,hr,offered_eq_self hr hd⟩,hd⟩

theorem bucket (hd : 2 ≤ d) (L : Plan d) (x : Instc d) (w : Word d x.t)
    (ht : 1 ≤ x.t) (hw : (x.P.bareRun w).isSome)
    (wd i : ℕ) (hi : i ≤ x.t) (name : Option (TieName d)) (s : Fin d)
    {v : D4.Inc d → ℝ} {K : ℝ} (hK : 0 ≤ K) (hv : ∀ q, 0 ≤ v q)
    (hA : ∀ (A : List x.V) (b : CA2.Key x.V),
      (∑ q ∈ (D4.atSlot L x w wd i name s).toFinset.filter
        (fun q => D4.tagOf x q.1 = some b ∧ q.1.legs = [A.map vEnc]), v q) ≤
        K * (((d : ℝ)⁻¹) ^ (A.length - 1) *
          Real.exp (Real.log d / 16384 * ((A.length - 1 : ℕ) : ℝ)))) :
    (∑ q ∈ (Joint.bucket (D4.atSlot L x w wd i name s)).filter (fun q => D4.demand q.1),
        v q * Real.exp (-(Real.log d / 8192 * (((D4.mainLeg q.1).length - 1 : ℕ) : ℝ)))) ≤
      K * price d := by
  rw [demand_bucket_eq]
  exact atSlot hd L x w ht hw wd i hi name s hK hv hA

end CritFPTAS.CA1V2J.P16.P16K3.DemandSum
end
