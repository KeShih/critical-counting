import CritFPTAS.CA1V2I
import CritFPTAS.CA1V2_P12

/-!
The W3 lower bound, one-site W4 example and integrated W8 estimate
adapt the arguments in the parallel P12_alt_kimi_Primitives and
P12_alt_kimi_Values proofs. Use the dimension-independent bound 9 on
each integrated factor.
-/
noncomputable section
namespace CritFPTAS.CA1V2J.P12.altCodex
open Finset AH ReadoutAsm CA2 SC.Phi SC.Words ConcreteCA1.L
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
variable {d t g : ℕ}

private abbrev Box (d n : ℕ) := Fin n × Fin n × Fin (d-1) × Fin (d-1)

private def pairWord (g n : ℕ) (i : Box d n) : WWord d :=
  let a := g+1
  let b := a+n+i.1.val
  ⟨⟨a, b, 1, n+i.1.val+1, 1, 0, 0, 0, 1, 0,
    [.rowB1 i.2.1.val i.2.2.2], [(a,b)]⟩,
    .CO ⟨b,i.2.2.1⟩ ⟨a+i.2.1.val,i.2.2.2⟩, false⟩

private theorem pair_inj (g n : ℕ) :
    Function.Injective (fun i : Box d n => descOf (pairWord g n i)) := by
  rintro ⟨u,v,j,k⟩ ⟨u',v',j',k'⟩ he
  have h1 : n + u.val + 1 = n + u'.val + 1 := congrArg (fun z => z.osp) he
  have h2 : [Ev.rowB1 v.val k] = [Ev.rowB1 v'.val k'] := congrArg (fun z => z.hist) he
  have h3 : j = j' := congrArg (fun z => match z.st with | .CO x _ => x.lab | _ => j) he
  rw [List.cons.injEq,Ev.rowB1.injEq] at h2
  have hu : u = u' := Fin.ext (by omega)
  have hv : v = v' := Fin.ext h2.1.1
  rw [hu,hv,h2.1.2,h3]

private theorem pair_desc {n c : ℕ} (hc : 2*n ≤ c) (i : Box d n) :
    descOf (pairWord g n i) ∈ descSet g c 1 0 := by
  let a := g+1
  let b := a+n+i.1.val
  let r := b+g+1
  let x : Side d := ⟨b,i.2.2.1⟩
  let y : Side d := ⟨a+i.2.1.val,i.2.2.2⟩
  let L : Item d := .ob 0 0 []
  let R : Item d := .ob r r []
  let w : WWord d := ⟨⟨a,b,1,n+i.1.val+1,1,0,0,0,0,0,[],[]⟩, .U1 x, false⟩
  let z := pairWord g n i
  let u := [L,.wd w,R]
  let f := [L,.wd z,R]
  have hi : InitOK g c u := by
    refine ⟨⟨0,0,rfl⟩,⟨r,r,rfl⟩,?_,?_⟩
    · simp only [u,L,R,w,GapRule,Item.lo,Item.hi,a,r,zero_add,Nat.lt_succ_self,and_self]
    intro j hj
    simp only [u,List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl|rfl|rfl
    · exact ⟨le_rfl,rfl⟩
    · exact ⟨rfl,show a ≤ b by dsimp [b]; omega,
        show n+i.1.val+1 = b+1-a by dsimp [b]; omega,le_rfl,
        show n+i.1.val+1 ≤ c*1 by omega,rfl,rfl,rfl,rfl,rfl,rfl,rfl,.inl ⟨x,rfl,rfl⟩⟩
    · exact ⟨le_rfl,rfl⟩
  have hy : y ∈ (sidesRange d w.s (w.e+1-w.s)).filter (fun v => decide (v ≠ x)) := by
    refine List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨a+i.2.1.val,?_,
      List.mem_map.mpr ⟨i.2.2.2,List.mem_finRange _,rfl⟩⟩,
      decide_eq_true fun e => ?_⟩
    · exact List.mem_range'.mpr ⟨i.2.1.val,by dsimp [w,b]; omega,by simp [w]⟩
    · have e' : a+i.2.1.val = b := congrArg Side.piv e
      dsimp [b] at e'
      omega
  have hs : some f ∈ stageAt g L w R := by
    simp only [stageAt,w,List.mem_append]
    refine .inl (.inl (.inr (List.mem_map.mpr ⟨y,hy,?_⟩)))
    simp only [y,Nat.add_sub_cancel_left,List.nil_append]
    rfl
  have ht : some f ∈ SC.Phi.step g u := by
    rw [SC.Phi.step,if_pos (show unfinishedAny u = true from rfl),
      show focus u = some ([],L,w,R,[]) from rfl]
    exact List.mem_map.mpr ⟨_,hs,by simp⟩
  refine ⟨u,f,z,hi,?_,by simp [words,f,L,R],rfl,rfl,rfl⟩
  rw [SC.Phi.finals,show pot u = 2 from rfl,SC.Phi.exec,if_pos
    (show unfinishedAny u = true from rfl)]
  exact List.mem_flatMap.mpr ⟨_,ht,List.mem_singleton_self _⟩

private theorem words_lower (hd : 2 ≤ d) (ε : ℝ) :
    let c := D0.span d (D0.small hd ε)
    ((c / 2 : ℕ) : ℝ) * ((d-1 : ℕ) : ℝ) ≤ (D0.words hd ε).choose := by
  let c := D0.span d (D0.small hd ε)
  let g := D0.gap d (D0.small hd ε)
  obtain ⟨hf,hh⟩ := ((D0.words hd ε).choose_spec.2.1 1 one_pos le_rfl 1 0).1
  have hb : Fintype.card (Box d (c/2)) ≤ (descSet (d:=d) g c 1 0).ncard := by
    rw [← card_univ,Set.ncard_eq_toFinset_card _ hf]
    exact card_le_card_of_injOn _ (fun i _ => hf.mem_toFinset.mpr
      (pair_desc (show 2*(c/2) ≤ c by omega) i)) (pair_inj g (c/2)).injOn
  simp only [Box,Fintype.card_prod,Fintype.card_fin] at hb
  simp only [one_pow,div_one,Nat.cast_zero,mul_zero,Real.exp_zero,mul_one] at hh
  have h2 := (Nat.cast_le (α:=ℝ)).mpr hb |>.trans hh
  simp only [Nat.cast_mul] at h2
  apply le_of_sq_le_sq _ (zero_le_one.trans (D0.words hd ε).choose_spec.1)
  convert h2 using 1
  ring

theorem wordBase_large (hd : 2 ≤ d) (ε : ℝ) (h : 0 < ε) :
    (2:ℝ)^90 * (D0.gap d (D0.small hd ε) + (2:ℝ)) * d ≤ wordBase hd ε := by
  let c := D0.span d (D0.small hd ε)
  let g := D0.gap d (D0.small hd ε)
  have hc : g + 2 ≤ 2 * (c/2) := by unfold c D0.span cSpanT; change g+2 ≤ _; omega
  have hn : d ≤ 2 * (d-1) := by omega
  have hb : ((g:ℝ)+2) * d ≤ 4 * (D0.words hd ε).choose := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (words_lower hd ε) (by norm_num))
    have hc' : (g:ℝ) + 2 ≤ 2 * ((c/2:ℕ):ℝ) := by exact_mod_cast hc
    have hn' : (d:ℝ) ≤ 2 * ((d-1:ℕ):ℝ) := by exact_mod_cast hn
    exact (mul_le_mul hc' hn' (by positivity) (by positivity)).trans (le_of_eq (by dsimp [c]; ring))
  have ht : D0.beta hd ε ≤ 1/64 := (min_le_left ..).trans
    ((min_le_left ..).trans ((min_le_left ..).trans (min_le_right ..)))
  have hs : D0.small hd ε ≤ 1/400000 := by
    have hm : (97:ℝ) ≤ D0.cap hd ε := by exact_mod_cast D0.cap_ge hd ε
    rw [D0.small,div_le_iff₀ (by positivity)]
    linarith
  rw [wordBase,le_div_iff₀ (by have := D0.small_pos hd h; positivity)]
  have hm := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (D0.small_pos hd h).le hs 5)
    (show (0:ℝ) ≤ 2^90 * (g + (2:ℝ)) * d by positivity)
  refine hm.trans ?_
  have hnum : (2:ℝ)^90 * (1/400000)^5 ≤ 1/4 := by norm_num
  calc
    _ = (2^90 * (1/400000)^5) * (((g:ℝ)+2) * d) := by ring
    _ ≤ (1/4) * (((g:ℝ)+2) * d) :=
      mul_le_mul_of_nonneg_right hnum (by positivity)
    _ ≤ (D0.words hd ε).choose := by linarith

open SCAn.Poisson

theorem halfW4 (hd : 2 ≤ d) : 1/2 ≤ w4C d := by
  let x : ℕ × ℕ := (0,0)
  let D := (Cat.catSites d 1).erase x
  have hx : x ∈ Cat.catSites d 1 := by
    simp [x,Cat.catSites]; omega
  have he : Cat.catFree d 1 D = {x} := by
    ext i
    by_cases hi : i = x <;> simp [hi,Cat.catFree,D,hx]
  let A : Cat.CatΩ d 1 D := ⟨∅, by rw [mem_indepSets_iff]; exact ⟨empty_subset _, by simp [IsIndep]⟩⟩
  let B : Cat.CatΩ d 1 D := ⟨{x}, by
    rw [mem_indepSets_iff]
    refine ⟨he.ge, ?_⟩
    intro a ha b hb
    rw [mem_singleton.mp ha,mem_singleton.mp hb]
    exact (Cat.catGraph d 1).irrefl⟩
  have hAB : A ≠ B := by
    intro e
    have heq : (∅ : Finset (ℕ × ℕ)) = {x} := congrArg Subtype.val e
    exact Finset.notMem_empty x (heq.symm ▸ Finset.mem_singleton_self x)
  let μ := Cat.catWt d 1 D
  have hp : ∀ I, 0 < μ I := fun I =>
    hcWt_pos (Cat.catGraph d 1) (fun v _ => Cat.catLam_pos hd v) I
  let W : Cat.CatΩ d 1 D → ℝ := fun I =>
    if I = A then μ B else if I = B then - μ A else 0
  have hz : Cat.MeanZero d 1 D W := by
    unfold Cat.MeanZero
    rw [Fintype.sum_eq_add A B hAB]
    · simp [W,hAB.symm,μ,mul_comm]
    · intro I hI
      simp [W,hI.1,hI.2]
  have hn : 0 < ‖W‖ := norm_pos_iff.mpr fun h => by
    have ht := congrFun h A
    simp [W,(hp B).ne'] at ht
  obtain ⟨hdc,hb⟩ := (w4C_spec hd).2 1 D W hz
  rw [he,sum_singleton] at hdc
  let u := Cat.w4dec d 1 D (w4L d) W x
  let v := Cat.catP d 1 D x u
  have hv : ‖v‖ ≤ ‖u‖ := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun I => ?_
    dsimp only [v, Cat.catP]
    rw [condExp_apply,Real.norm_eq_abs,abs_mul,abs_inv]
    simp only [RCLike.ofReal_real_eq_id,id_eq]
    let S := cls (hcAgree (Cat.catGraph d 1) (Cat.catFree d 1 D)) x I
    have hp' : 0 < ∑ J ∈ S, μ J := sum_pos (fun J _ => hp J) ⟨I,mem_cls.mpr rfl⟩
    rw [abs_of_pos hp',inv_mul_le_iff₀ hp',sum_mul]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    refine sum_le_sum fun J _ => ?_
    rw [abs_mul,abs_of_pos (hp J)]
    exact mul_le_mul_of_nonneg_left (by simpa using norm_le_pi_norm u J) (hp J).le
  have ht : ‖W‖ ≤ 2 * (w4C d * ‖W‖) := calc
    _ = ‖u - v‖ := congrArg _ hdc
    _ ≤ ‖u‖ + ‖v‖ := norm_sub_le ..
    _ ≤ _ := by rw [two_mul]; exact add_le_add (hb x) (hv.trans (hb x))
  apply le_of_mul_le_mul_right _ hn
  linarith

open D3

private theorem avg_expand {ι : Type} [DecidableEq ι] (S : Finset ι) (Y : ι → ℝ) (q : ℝ) :
    (∫ u in (0:ℝ)..1, ∏ k ∈ S, (u * Y k + q)) =
    ∑ A ∈ S.powerset, 1 / ((A.card:ℝ)+1) * (∏ k ∈ A, Y k) * q ^ (S.card-A.card) := by
  let f (A : Finset ι) (u : ℝ) := u^A.card * (∏ k ∈ A, Y k) * q ^ (S \ A).card
  have he : (fun u : ℝ => ∏ k ∈ S, (u * Y k + q)) =
      (fun u : ℝ => ∑ A ∈ S.powerset, f A u) := by
    funext u
    rw [prod_add (fun k => u * Y k) (fun _ => q)]
    simp only [prod_mul_distrib,prod_const,f]
  rw [he,intervalIntegral.integral_finsetSum (f:=f) (fun A _ =>
    (by unfold f; fun_prop : Continuous (f A)).intervalIntegrable _ _)]
  refine sum_congr rfl fun A hA => ?_
  dsimp only [f]
  rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const,
    integral_pow,card_sdiff_of_subset (mem_powerset.mp hA)]
  simp

private theorem success_formula (σ : Spins d) (q y : ℕ) (j : Fin (d-1)) :
    successTail σ q y j =
      (∫ u in (0:ℝ)..1, ∏ k ∈ univ.erase j, (u * σ.side ⟨q,k⟩ + qd d)) *
        (thetaW d * (rhoW d - 1) * (pd d - σ.a y) - qd d * lamc d * (1 - σ.a y)) := by
  rw [avg_expand _ (fun k => σ.side ⟨q,k⟩),sum_mul]
  unfold successTail
  refine sum_bij' (fun B _ => B.erase j) (fun A _ => insert j A) ?_ ?_ ?_ ?_ ?_
  · intro B _
    exact mem_powerset.mpr (erase_subset_erase _ (subset_univ _))
  · intro A _
    simp
  · exact fun B hB => insert_erase (mem_filter.mp hB).2
  · intro A hA
    exact erase_insert (fun h => notMem_erase _ _ ((mem_powerset.mp hA) h))
  · intro B hB
    have hj := (mem_filter.mp hB).2
    have hn : 0 < B.card := card_pos.mpr ⟨j,hj⟩
    have he : ((univ : Finset (Fin (d-1))).erase j).card - (B.erase j).card =
        d-1-B.card := by
      rw [card_erase_of_mem hj,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
      omega
    rw [he,show ((B.erase j).card:ℝ)+1 = B.card by
      exact_mod_cast (show (B.erase j).card+1 = B.card by rw [card_erase_of_mem hj]; omega)]
    unfold successCoeff
    ring

theorem lamc_le_four {d : ℕ} (hd : 2 ≤ d) : lamc d ≤ 4 := by
  by_cases hd2 : d = 2
  · subst hd2; unfold lamc; norm_num
  · have hd3 : 3 ≤ d := by omega
    obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
    have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast (show 2 ≤ m by omega)
    have hm0 : (0 : ℝ) < m := by linarith
    have h1 : (1 + (m : ℝ)⁻¹) ^ m ≤ Real.exp 1 := by
      calc (1 + (m : ℝ)⁻¹) ^ m ≤ (Real.exp (m : ℝ)⁻¹) ^ m := by
            gcongr; linarith [Real.add_one_le_exp ((m : ℝ)⁻¹)]
        _ = Real.exp ((m : ℝ) * (m : ℝ)⁻¹) := (Real.exp_nat_mul _ _).symm
        _ = Real.exp 1 := by rw [mul_inv_cancel₀ hm0.ne']
    have hexp : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
    have h2 : (1 + (m : ℝ)⁻¹) ≤ 3 / 2 := by
      have : (m : ℝ)⁻¹ ≤ 1 / 2 := by
        rw [inv_eq_one_div, one_div_le_one_div hm0 (by norm_num)]; linarith
      linarith
    have h3 : (m : ℝ)⁻¹ ≤ 1 / 2 := by
      rw [inv_eq_one_div, one_div_le_one_div hm0 (by norm_num)]; linarith
    have hlam : lamc (m + 1) = (1 + (m : ℝ)⁻¹) ^ m * (1 + (m : ℝ)⁻¹) * (m : ℝ)⁻¹ := by
      unfold lamc
      push_cast
      have hsub : ((m : ℝ) + 1) - 1 = (m : ℝ) := by ring
      rw [hsub, pow_succ, pow_succ]
      have hdiv : ((m : ℝ) + 1) / (m : ℝ) = 1 + (m : ℝ)⁻¹ := by field_simp
      rw [← hdiv, div_pow]
      field_simp
      rw [pow_succ]; ring
    rw [hlam]
    have hp1 : 0 ≤ (1 + (m : ℝ)⁻¹) ^ m := by positivity
    have hp2 : 0 ≤ 1 + (m : ℝ)⁻¹ := by positivity
    have hp3 : 0 ≤ (m : ℝ)⁻¹ := by positivity
    nlinarith [mul_le_mul (h1.trans hexp) h2 hp2 (by norm_num : (0 : ℝ) ≤ 3)]

private theorem affine_side_norm (hd : 1 ≤ d) {u a z : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1)
    (ha : a ∈ Set.Icc (0:ℝ) 1) (hz : z ∈ Set.Icc (0:ℝ) 1) :
    |u * yInc d a z + qd d| ≤ 1 := by
  have hp : pd d + qd d = 1 := pd_add_qd hd
  have hp0 : 0 ≤ pd d := by unfold pd; positivity
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hy : yInc d a z ≤ pd d := by
    unfold yInc pd
    have hx : 0 ≤ 1 / (d:ℝ) * (1-a) :=
      mul_nonneg (by positivity) (sub_nonneg.mpr ha.2)
    have hle : 1 / (d:ℝ) * (1-a) ≤ 1 / (d:ℝ) :=
      mul_le_of_le_one_right (by positivity) (sub_le_self _ ha.1)
    linarith [hz.1]
  have hn : -1 ≤ yInc d a z := by
    unfold yInc
    have hx : 0 ≤ 1 / (d:ℝ) * (1-a) :=
      mul_nonneg (by positivity) (sub_nonneg.mpr ha.2)
    linarith [hz.1,hz.2]
  have hq : 0 ≤ qd d := by
    unfold qd
    positivity
  by_cases h : 0 ≤ yInc d a z
  · have hup : u * yInc d a z ≤ u * pd d :=
      mul_le_mul_of_nonneg_left hy hu.1
    have hup' : u * pd d ≤ pd d := by
      have hp0 : 0 ≤ pd d := by unfold pd; positivity
      exact mul_le_of_le_one_left hp0 hu.2
    rw [abs_of_nonneg (add_nonneg (mul_nonneg hu.1 h) hq)]
    linarith
  · have huy : -1 ≤ u * yInc d a z := by
      have hh := mul_le_mul_of_nonneg_left hn hu.1
      have hh' : -u ≤ u * yInc d a z := by simpa using hh
      linarith [hu.2]
    have hhi : u * yInc d a z + qd d ≤ qd d := by
      have hh := mul_nonpos_of_nonneg_of_nonpos hu.1 (le_of_not_ge h)
      linarith
    rw [abs_le]
    constructor <;> linarith

private theorem success_sharp (hd : 2 ≤ d) {σ : Spins d} (hσ : UnitSpins σ) (q y : ℕ)
    (j : Fin (d-1)) : |successTail σ q y j| ≤ thetaW d * rhoW d + lamc d := by
  rw [success_formula,abs_mul]
  have hint : |∫ u in (0:ℝ)..1, ∏ k ∈ univ.erase j, (u * σ.side ⟨q,k⟩ + qd d)| ≤ 1 := by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1) (C := 1)
      (f := fun u => ∏ k ∈ univ.erase j, (u * σ.side ⟨q,k⟩ + qd d)) ?_).trans (by norm_num)
    intro u hu
    rw [Real.norm_eq_abs,Finset.abs_prod]
    refine (prod_le_one₀ (fun _ _ => abs_nonneg _) fun k _ => ?_)
    have hu' : u ∈ Set.Ioc (0:ℝ) 1 := by simpa [Set.uIoc_of_le (zero_le_one)] using hu
    exact affine_side_norm (by omega) ⟨hu'.1.le,hu'.2⟩ (hσ.1 q) (hσ.2 q k)
  have hc : |thetaW d * (rhoW d - 1) * (pd d - σ.a y) - qd d * lamc d * (1 - σ.a y)| ≤
      thetaW d * rhoW d + lamc d := by
    have hθ := (thetaW_pos hd).le
    have hρ : 0 ≤ rhoW d - 1 := by have := one_lt_rhoW hd; linarith
    have hq := (qd_pos hd).le
    have hq1 := (qd_lt_one hd).le
    have hl := (lamc_pos hd).le
    have hp : pd d ≤ 1 := by
      have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
      exact (div_le_one (by linarith)).mpr (by linarith)
    have hp0 : 0 ≤ pd d := by unfold pd; positivity
    have hdif : |pd d - σ.a y| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith [(hσ.1 y).1,(hσ.1 y).2]
    have ha : |thetaW d * (rhoW d - 1) * (pd d - σ.a y)| ≤ thetaW d * rhoW d := by
      rw [abs_mul,abs_of_nonneg (mul_nonneg hθ hρ)]
      exact (mul_le_of_le_one_right (mul_nonneg hθ hρ) hdif).trans (by nlinarith)
    have hb : |qd d * lamc d * (1 - σ.a y)| ≤ lamc d := by
      rw [abs_mul,abs_of_nonneg (mul_nonneg hq hl)]
      have h1 : 0 ≤ 1 - σ.a y := sub_nonneg.mpr (hσ.1 y).2
      rw [abs_of_nonneg h1]
      calc
        qd d * lamc d * (1 - σ.a y) ≤ qd d * lamc d * 1 :=
          mul_le_mul_of_nonneg_left (sub_le_self _ (hσ.1 y).1) (mul_nonneg hq hl)
        _ = qd d * lamc d := mul_one _
        _ ≤ lamc d := mul_le_of_le_one_left hl hq1
    exact (abs_sub _ _).trans (add_le_add ha hb)
  simpa using mul_le_mul hint hc (abs_nonneg _) (by positivity)

private def runConstant (d : ℕ) : ℝ := max (rhoW d) (thetaW d * rhoW d + lamc d)

private theorem thetaRho_bound (hd : 2 ≤ d) : thetaW d * rhoW d ≤ 5 / ((d:ℝ)-1) := by
  have hθ := (thetaW_lt hd).le
  have hθ0 := (thetaW_pos hd).le
  have hρ : rhoW d ≤ 5 := by
    have h := rhoW_le_one_add_lamc hd
    have hl := lamc_le_four hd
    linarith
  have hρ0 : 0 ≤ rhoW d := by have := one_lt_rhoW hd; linarith
  have hdR : (2:ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : 0 < (d:ℝ)-1 := by linarith
  calc
    thetaW d * rhoW d ≤ 1 / ((d:ℝ)-1) * 5 := mul_le_mul hθ hρ hρ0 (by positivity)
    _ = 5 / ((d:ℝ)-1) := by ring

private theorem success_run (hd : 2 ≤ d) {σ : Spins d} (hσ : UnitSpins σ) (q y : ℕ)
    (j : Fin (d-1)) : |successTail σ q y j| ≤ runConstant d := by
  exact (success_sharp hd hσ q y j).trans (le_max_right _ _)

private theorem run_sharp (hd : 2 ≤ d) (r : D3.Run d) :
    Bounded r.multiplier (runConstant d * thetaW d ^ r.len) := by
  have ht := thetaW_pos hd
  have hr := one_lt_rhoW hd
  have hC : 0 ≤ runConstant d := by
    unfold runConstant
    exact le_max_of_le_left (by linarith)
  have hf (σ : Spins d) (h : UnitSpins σ) :
      |(-1:ℝ) ^ r.len * (1 - σ.a r.start) * runRatio d (r.pattern σ)| ≤
        thetaW d ^ r.integrated := by
    obtain ⟨h0,h1⟩ := runRatio_le hd (r.pattern σ)
    have hy : |1 - σ.a r.start| ≤ 1 := by
      rw [abs_of_nonneg (sub_nonneg.mpr (h.1 _).2)]
      exact sub_le_self _ (h.1 _).1
    have he : (r.pattern σ).length = r.integrated := by simp [D3.Run.pattern]
    rw [abs_mul,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,abs_of_nonneg h0]
    exact (mul_le_of_le_one_left h0 hy).trans (he ▸ h1)
  have hpath (σ : Spins d) (h : UnitSpins σ) (i : ℕ) (dir : Dir) : |σ.path i dir| ≤ 1 := by
    exact y_le hd (h.1 i) (h.1 _)
  intro σ hσ
  unfold Run.multiplier
  dsimp only
  cases he : r.label with
  | some j =>
      rw [abs_mul]
      have hs := success_sharp hd hσ (r.pos (r.len+1)) (r.pos (r.len+2)) j
      have h := mul_le_mul (hf σ hσ) hs (abs_nonneg _) (pow_nonneg ht.le _)
      rw [show r.integrated = r.len by simp [D3.Run.integrated,he]] at h
      apply h.trans
      rw [mul_comm (thetaW d ^ r.len)]
      exact mul_le_mul_of_nonneg_right
        (show thetaW d * rhoW d + lamc d ≤ runConstant d from le_max_right _ _)
        (pow_nonneg ht.le _)
  | none =>
      dsimp only
      split
      · rename_i hz
        rw [show r.integrated = 0 by simp [D3.Run.integrated,he,hz]] at hf
        exact (hpath σ hσ _ _).trans (by simp [hz]; exact le_max_of_le_left (by linarith))
      · have ha : |aFac d (σ.blocked (r.pos r.len))| ≤ thetaW d * rhoW d := by
          have hnon : 0 ≤ aFac d (σ.blocked (r.pos r.len)) := by
            unfold aFac
            positivity
          rw [abs_of_nonneg hnon]
          unfold aFac
          split <;> nlinarith [ht,hr]
        have hfront := hf σ hσ
        rw [abs_mul,abs_mul]
        have hmul := mul_le_mul (mul_le_mul hfront ha (abs_nonneg _) (by positivity))
          (hpath σ hσ (r.pos r.len) r.dir) (abs_nonneg _) (by positivity)
        have hlen : r.len = r.integrated + 1 := by
          simp [D3.Run.integrated,he]
          omega
        calc
          _ ≤ thetaW d ^ r.integrated * (thetaW d * rhoW d) * 1 := hmul
          _ = rhoW d * thetaW d ^ r.len := by rw [hlen,pow_succ]; ring
          _ ≤ runConstant d * thetaW d ^ r.len :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)

private theorem runs_sharp (hd : 2 ≤ d) (rs : List (D3.Run d)) :
    Bounded (runProduct rs).mul
      (runConstant d ^ rs.length * thetaW d ^ (rs.map D3.Run.len).sum) := by
  intro σ h
  change |(rs.map fun r => r.multiplier σ).prod| ≤ _
  induction rs with
  | nil => simp
  | cons r rs ih =>
    simp only [List.map_cons,List.prod_cons,List.length_cons,List.sum_cons,abs_mul,pow_add,pow_one]
    have hh := run_sharp hd r σ h
    exact (mul_le_mul hh ih (abs_nonneg _) ((abs_nonneg _).trans hh)).trans
      (le_of_eq (by ring))


theorem pair_run_cap (hd : 2 ≤ d) (rs : List (D3.Run d)) (hr : rs.length ≤ 2) :
    Bounded (runProduct rs).mul (81 * thetaW d ^ (rs.map D3.Run.len).sum) := by
  have hC : runConstant d ≤ 9 := by
    have ha := rhoW_le_one_add_lamc hd
    have hb := lamc_le_four hd
    have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
    have hc : 5 / ((d:ℝ)-1) ≤ 5 := (div_le_iff₀ (by linarith)).mpr (by linarith)
    have ht := thetaRho_bound hd
    exact max_le (by linarith) (by linarith)
  have hc : 1 ≤ runConstant d := (one_lt_rhoW hd).le.trans (le_max_left _ _)
  have hh : runConstant d ^ rs.length ≤ 81 :=
    (pow_le_pow_right₀ hc hr).trans ((pow_le_pow_left₀ (zero_le_one.trans hc) hC 2).trans (by norm_num))
  exact fun σ hσ => (runs_sharp hd rs σ hσ).trans
    (mul_le_mul_of_nonneg_right hh (pow_nonneg (thetaW_pos hd).le _))

theorem stage_floor (hd : 2 ≤ d) :
    2 * (d:ℝ)^2 * ((d:ℝ)+2) * max 1 (w4C d) ≤ stageBase d := by
  have hh : max 1 (w4C d) ≤ 2 * w4C d := by
    have hw := halfW4 hd
    exact max_le (by linarith) (by linarith)
  refine (mul_le_mul_of_nonneg_left hh (by positivity)).trans (le_trans ?_ (le_max_right _ _))
  unfold KrunT
  exact le_of_eq (by ring)

end CritFPTAS.CA1V2J.P12.altCodex
end
