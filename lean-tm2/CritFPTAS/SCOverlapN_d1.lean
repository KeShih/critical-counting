import CritFPTAS.SCOverlapAsm
import CritFPTAS.SCCutsPreLemmas
import CritFPTAS.SCCutsPreN_cut_bal
import CritFPTAS.SCCutsPreN_p4_charge
import CritFPTAS.sccutspreN_p4_fail
import CritFPTAS.SCLargeN_q7_att
import CritFPTAS.SCPositiveN_u_exc
import CritFPTAS.sngenFinal

/-!
# SC-OVERLAP node `N.d1`: proof of `D1Stmt` (`proof/overlap.md:9-15`)
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Finset

namespace CritFPTAS.SCOverlap

/-! ## Section 1: `rIdx` sandwich, `spW`, `greenLen`, and geodesicity -/

/-- `d^{-r} ≤ v ≤ d·d^{-r}` for `r = SCTransport.rIdx d v`, `0 < v ≤ 1` (`proof/overlap.md:3`). -/
lemma rIdx_sandwich {d : ℕ} (hd : 2 ≤ d) {v : ℝ} (hv : 0 < v) (hv1 : v ≤ 1) :
    ((d : ℝ)⁻¹) ^ SCTransport.rIdx d v ≤ v ∧
      v ≤ (d : ℝ) * ((d : ℝ)⁻¹) ^ SCTransport.rIdx d v := by
  have hd1 : (1 : ℝ) < d := by exact_mod_cast (show 1 < d by omega)
  have hd0 : (0 : ℝ) < d := by linarith
  have h1v : 0 < 1 / v := by positivity
  set r := SCTransport.rIdx d v with hr
  have hrdef : r = ⌈Real.logb d (1 / v)⌉₊ := rfl
  constructor
  · have hle : Real.logb d (1 / v) ≤ (r : ℝ) := by rw [hrdef]; exact Nat.le_ceil _
    have hp : 1 / v ≤ (d : ℝ) ^ (r : ℝ) := (Real.logb_le_iff_le_rpow hd1 h1v).1 hle
    rw [Real.rpow_natCast, one_div] at hp
    rw [inv_pow]
    exact (inv_le_comm₀ (pow_pos hd0 r) hv).2 hp
  · rcases hr_eq : r with _ | m
    · rw [pow_zero, mul_one]; linarith
    · have hmlt : (m : ℝ) < Real.logb d (1 / v) := by
        rw [← Nat.add_one_le_ceil_iff, ← hrdef, hr_eq]
      have hp : (d : ℝ) ^ (m : ℝ) < 1 / v := (Real.lt_logb_iff_rpow_lt hd1 h1v).1 hmlt
      rw [Real.rpow_natCast, one_div] at hp
      have hvinv : v < ((d : ℝ) ^ m)⁻¹ := (lt_inv_comm₀ hv (pow_pos hd0 m)).2 hp
      have heq : (d : ℝ) * ((d : ℝ)⁻¹) ^ (m + 1) = ((d : ℝ) ^ m)⁻¹ := by
        rw [pow_succ', ← mul_assoc, mul_inv_cancel₀ hd0.ne', one_mul, inv_pow]
      linarith

section spWgreen

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}

/-- `greenLen` as a sum over `Walks.pl` of `d^{-l}` (`proof/overlap.md:9`). -/
lemma greenLen_eq_sum_pl' (l : ℕ) (x y : V) :
    Walks.greenLen G d l x y =
      ∑ _γ ∈ (Walks.pl G x y).filter (fun γ => γ.length = l + 1), ((d : ℝ)⁻¹) ^ l := by
  unfold Walks.greenLen
  rw [Finset.sum_filter,
    Walks.sum_path_eq_sum_live G (fun n => if n = l then ((d : ℝ)⁻¹) ^ n else 0) x y]
  change ∑ γ ∈ Walks.pl G x y, (if γ.length - 1 = l then ((d : ℝ)⁻¹) ^ (γ.length - 1) else 0) = _
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun γ hγ => ?_
  have hne : γ ≠ [] := Walks.ne_nil_of_head (Walks.mem_pl.1 hγ).1
  have hpos : 1 ≤ γ.length := List.length_pos_iff.2 hne
  by_cases hk : γ.length = l + 1
  · rw [if_pos (by omega), if_pos hk, show γ.length - 1 = l by omega]
  · rw [if_neg (by omega), if_neg hk]

/-- `spW` is nonneg (`proof/overlap.md:9`). -/
private lemma spW_nonneg (O : Finset V) (x z : V) (l : ℕ) : 0 ≤ spW G d O x z l :=
  Finset.sum_nonneg fun _ _ => by positivity

/-- `spW` is bounded by `Walks.greenLen` (`proof/overlap.md:9`). -/
lemma spW_le_greenLen (O : Finset V) (x z : V) (l : ℕ) :
    spW G d O x z l ≤ Walks.greenLen G d l x z := by
  unfold spW
  have hsub : (Walks.pfrom G x).filter
      (fun γ => γ.length = l + 1 ∧ γ.getLastD x = z ∧ ∀ y ∈ γ.tail, y ∉ O) ⊆
        (Walks.pfrom G x).filter (fun γ => γ.length = l + 1 ∧ γ.getLastD x = z) :=
    fun γ hγ => by
      simp only [Finset.mem_filter] at hγ ⊢
      exact ⟨hγ.1, hγ.2.1, hγ.2.2.1⟩
  have h1 : ∑ γ ∈ (Walks.pfrom G x).filter
      (fun γ => γ.length = l + 1 ∧ γ.getLastD x = z ∧ ∀ y ∈ γ.tail, y ∉ O), ((d : ℝ)⁻¹) ^ l ≤
        ∑ γ ∈ (Walks.pfrom G x).filter (fun γ => γ.length = l + 1 ∧ γ.getLastD x = z),
          ((d : ℝ)⁻¹) ^ l :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
  refine h1.trans (le_of_eq ?_)
  have hfilt : (Walks.pfrom G x).filter (fun γ => γ.length = l + 1 ∧ γ.getLastD x = z) =
      (Walks.pl G x z).filter (fun γ => γ.length = l + 1) := by
    rw [Walks.pl_eq_filter, Finset.filter_filter]
    refine Finset.filter_congr fun γ _ => ?_
    tauto
  rw [hfilt, greenLen_eq_sum_pl']

/-- `V0c ≤ Vc` whenever `W ≥ 0` (`SCCutsPreDefs.lean:94`). -/
private lemma V0c_le_Vc {W : V → ℝ} (hW : ∀ z, 0 ≤ W z) (x : V) :
    SCCutsPre.V0c G d x ≤ SCCutsPre.Vc G d W x := by
  unfold SCCutsPre.Vc SCTransport.Vfun SCCutsPre.V0c
  refine le_min (min_le_left _ _) ?_
  have hS : 0 ≤ SCTransport.Sop G d W x := by
    unfold SCTransport.Sop
    exact Finset.sum_nonneg fun _ _ => mul_nonneg (by positivity)
      (Finset.sum_nonneg fun y _ => mul_nonneg (SCPos0.greenLen_nonneg G d _ x y) (hW y))
  linarith

/-- A `G`-chain starting at `x` whose tail avoids `O` is a `Gm`-chain (`SCOverlapDefs.lean:97`). -/
private lemma isChain_gm_of_tail {Gm : SimpleGraph V} {O : Finset V} {x : V}
    (hgm : ∀ u v, G.Adj u v → v ∉ O → (u ∉ O ∨ u = x) → Gm.Adj u v) :
    ∀ γ : List V, γ.IsChain G.Adj → (∀ u ∈ γ.head?, u ∉ O ∨ u = x) →
      (∀ y ∈ γ.tail, y ∉ O) → γ.IsChain Gm.Adj
  | [], _, _, _ => List.isChain_nil
  | [_], _, _, _ => List.isChain_singleton _
  | a :: b :: rest, hch, hhead, htail => by
      have hab : G.Adj a b := (List.isChain_cons_cons.1 hch).1
      have htl : (b :: rest).IsChain G.Adj := (List.isChain_cons_cons.1 hch).2
      have hbO : b ∉ O := htail b (by simp)
      have haO : a ∉ O ∨ a = x := hhead a (by simp)
      refine List.isChain_cons_cons.2 ⟨hgm a b hab hbO haO, ?_⟩
      exact isChain_gm_of_tail hgm (b :: rest) htl
        (fun u hu => Or.inl (by simp at hu; subst hu; exact hbO))
        (fun y hy => htail y (List.mem_cons_of_mem _ hy))

end spWgreen

section leafdepth

variable {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}

/-- Lower bound on leaf depth from the leaf-mass budget (`proof/overlap.md:3`). -/
lemma leaf_depth_lower_bound {G : SimpleGraph V} [DecidableRel G.Adj] (hd : 2 ≤ d)
    {Kb Ccut : ℕ} {δ : ℝ} {O : Finset V} {W : V → ℝ} {Gm : SimpleGraph V} {a x : V}
    {pre : Option V} {n : ℕ} {Vi : ℝ} {T : SCCutsPre.Cut V d}
    (hT : TRow G d Kb Ccut δ O W Gm a x pre n Vi T) {lf : List (Fin (d + 1))} (hlf : lf ∈ T.P) :
    ((d : ℝ)⁻¹) ^ (2 * lf.length) ≤
      (Ccut : ℝ) * (d : ℝ) * ((d : ℝ)⁻¹) ^ (SCCutsPre.rx G d W x) := by
  have hleaf : ((d : ℝ)⁻¹) ^ (2 * lf.length) ≤ SCCutsPre.leafMass d pre T := by
    have hterm : ((d : ℝ)⁻¹) ^ (2 * lf.length) ≤
        ∑ γ ∈ T.P, ((d : ℝ)⁻¹) ^ (2 * γ.length) :=
      Finset.single_le_sum (f := fun γ : List (Fin (d + 1)) => ((d : ℝ)⁻¹) ^ (2 * γ.length))
        (fun γ _ => by positivity) hlf
    unfold SCCutsPre.leafMass
    refine hterm.trans ?_
    have hnn : 0 ≤ ∑ γ ∈ T.S, (SCCutsPre.missing d pre T γ : ℝ) *
        ((d : ℝ)⁻¹) ^ (2 * (γ.length + 1)) :=
      Finset.sum_nonneg (fun γ _ => by positivity)
    linarith
  have hmass : SCCutsPre.leafMass d pre T ≤ (Ccut : ℝ) * Vi := hT.adm.mass
  have hvi : Vi ≤ SCCutsPre.Vc G d W x := hT.vi_le
  have hCcut_nonneg : (0 : ℝ) ≤ Ccut := Nat.cast_nonneg _
  have hvc_pos : 0 < SCCutsPre.Vc G d W x := lt_of_lt_of_le hT.vi_pos hvi
  have hvc_le1 : SCCutsPre.Vc G d W x ≤ 1 := min_le_left _ _
  have hsand := (rIdx_sandwich hd hvc_pos hvc_le1).2
  calc ((d : ℝ)⁻¹) ^ (2 * lf.length) ≤ SCCutsPre.leafMass d pre T := hleaf
    _ ≤ (Ccut : ℝ) * Vi := hmass
    _ ≤ (Ccut : ℝ) * SCCutsPre.Vc G d W x := mul_le_mul_of_nonneg_left hvi hCcut_nonneg
    _ ≤ (Ccut : ℝ) * ((d : ℝ) * ((d : ℝ)⁻¹) ^ (SCCutsPre.rx G d W x)) :=
        mul_le_mul_of_nonneg_left hsand hCcut_nonneg
    _ = (Ccut : ℝ) * (d : ℝ) * ((d : ℝ)⁻¹) ^ (SCCutsPre.rx G d W x) := by ring

/-- Square-root form of `leaf_depth_lower_bound`: `d^{-|lf|} ≤ √(Ccut·d) d^{-r/2}`
(`proof/overlap.md:3`). -/
private lemma leaf_inv_pow_le {G : SimpleGraph V} [DecidableRel G.Adj] (hd : 2 ≤ d)
    {Kb Ccut : ℕ} {δ : ℝ} {O : Finset V} {W : V → ℝ} {Gm : SimpleGraph V} {a x : V}
    {pre : Option V} {n : ℕ} {Vi : ℝ} {T : SCCutsPre.Cut V d}
    (hT : TRow G d Kb Ccut δ O W Gm a x pre n Vi T) {lf : List (Fin (d + 1))} (hlf : lf ∈ T.P) :
    ((d : ℝ)⁻¹) ^ lf.length ≤
      Real.sqrt ((Ccut : ℝ) * (d : ℝ)) * (d : ℝ) ^ (-((SCCutsPre.rx G d W x : ℝ) / 2)) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have h := leaf_depth_lower_bound hd hT hlf
  have h1 : (((d : ℝ)⁻¹) ^ lf.length) ^ 2 ≤
      (Ccut : ℝ) * (d : ℝ) * (d : ℝ) ^ (-(SCCutsPre.rx G d W x : ℝ)) := by
    rw [← pow_mul, mul_comm lf.length 2]
    refine h.trans_eq ?_
    congr 1
    rw [inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg hd0.le]
  have h2 := Real.sqrt_le_sqrt h1
  rw [Real.sqrt_sq (by positivity), Real.sqrt_mul (by positivity)] at h2
  refine h2.trans_eq ?_
  congr 1
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hd0.le]
  congr 1; ring

/-- `spW G d O x (T.lab lf) l = 0` when `l < lf.length` by `Gm`-geodesicity (`proof/overlap.md:13`). -/
private lemma spW_eq_zero_of_lt {G : SimpleGraph V} [DecidableRel G.Adj]
    {Kb Ccut : ℕ} {δ : ℝ} {O : Finset V} {W : V → ℝ} {Gm : SimpleGraph V} {a x : V}
    {pre : Option V} {n : ℕ} {Vi : ℝ} {T : SCCutsPre.Cut V d}
    (hT : TRow G d Kb Ccut δ O W Gm a x pre n Vi T) {lf : List (Fin (d + 1))} (hlf : lf ∈ T.P)
    {l : ℕ} (hl : l < lf.length) : spW G d O x (T.lab lf) l = 0 := by
  unfold spW
  refine Finset.sum_eq_zero fun γ hγ => ?_
  exfalso
  simp only [Finset.mem_filter, Walks.mem_pfrom] at hγ
  obtain ⟨⟨hhead, -, hch⟩, hlen, hlast, htail⟩ := hγ
  have hne : γ ≠ [] := Walks.ne_nil_of_head hhead
  have hlast' : γ.getLast? = some (T.lab lf) := (Walks.getLastD_eq_iff hne).1 hlast
  have hchGm : γ.IsChain Gm.Adj :=
    isChain_gm_of_tail hT.gm_adj γ hch
      (fun u hu => Or.inr (by rw [hhead] at hu; simpa using hu.symm)) htail
  have hdist : Gm.dist x (T.lab lf) ≤ γ.length - 1 :=
    SCCutsPre.dist_le_of_chain hhead hlast' hchGm
  have hgeod : Gm.dist x (T.lab lf) = lf.length :=
    hT.adm.geod lf (Finset.mem_union_right _ hlf)
  omega

end leafdepth

/-! ## Section 2: Fixed-length squaring bound and Part I of (D1) (`proof/overlap.md:9-13`) -/

section part1

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Decomposition of two distinct simple paths with the same endpoints into a common prefix,
a disjoint oriented cycle, and two tails (`WalksCycleB.lean:270`, adding disjointness `π ⊥ s`). -/
private lemma pair_split_disj {x z : V} {c c' : List V}
    (hc : c ∈ Walks.pl G x z) (hc' : c' ∈ Walks.pl G x z) (hne : c ≠ c') :
    ∃ π s i ρ ρ', π ∈ Walks.pfrom G x ∧ s ∈ Walks.OC G (π.getLastD x) ∧
      (∀ v ∈ π, v ∉ s) ∧ i < s.length ∧
      ρ ∈ Walks.pl G (s.getD i x) z ∧ ρ' ∈ Walks.pl G (s.getD i x) z ∧
      c = π ++ s.take i ++ ρ ∧ c' = π ++ (s.drop (i + 1)).reverse ++ ρ' := by
  obtain ⟨hc1, hc2, hc3, hc4⟩ := Walks.mem_pl.1 hc
  obtain ⟨hc1', hc2', hc3', hc4'⟩ := Walks.mem_pl.1 hc'
  obtain ⟨π, t, t', hπ, rfl, rfl, hht⟩ :=
    Walks.common_prefix c c' hne (hc1.trans hc1'.symm) (Walks.ne_nil_of_head hc1)
  have ht : t ≠ [] := by
    rintro rfl
    have ht' : t' ≠ [] := by rintro rfl; exact hht rfl
    simp only [List.append_nil] at hc2
    rw [List.getLast?_append_of_ne_nil _ ht'] at hc2'
    exact (List.nodup_append.1 hc3').2.2 z (List.mem_of_getLast? hc2) z
      (List.mem_of_getLast? hc2') rfl
  have ht' : t' ≠ [] := by
    rintro rfl
    simp only [List.append_nil] at hc2'
    rw [List.getLast?_append_of_ne_nil _ ht] at hc2
    exact (List.nodup_append.1 hc3).2.2 z (List.mem_of_getLast? hc2') z
      (List.mem_of_getLast? hc2) rfl
  rw [List.getLast?_append_of_ne_nil _ ht] at hc2
  rw [List.getLast?_append_of_ne_nil _ ht'] at hc2'
  have hzt : z ∈ t := List.mem_of_getLast? hc2
  have hzt' : z ∈ t' := List.mem_of_getLast? hc2'
  have hπt := (List.nodup_append.1 hc3).2.2
  have hπt' := (List.nodup_append.1 hc3').2.2
  have htnd := hc3.of_append_right
  have htnd' := hc3'.of_append_right
  have htch := hc4.right_of_append
  have htch' := hc4'.right_of_append
  have hjunc := (List.isChain_append.1 hc4).2.2
  have hjunc' := (List.isChain_append.1 hc4').2.2
  obtain ⟨A, u, ρt, rfl, hut', hA⟩ := Walks.first_hit t' ⟨z, hzt, hzt'⟩
  obtain ⟨Bl, u', ρt', rfl, hu', hBl⟩ := Walks.first_hit [u] ⟨u, hut', List.mem_singleton_self u⟩
  rw [List.mem_singleton] at hu'
  subst u'
  have hlastπ : π.getLast? = some (π.getLastD x) := (Walks.getLastD_eq_iff hπ).1 rfl
  have hyπ : π.getLastD x ∈ π := List.mem_of_getLast? hlastπ
  have e2 : u :: Bl.reverse = (Bl ++ [u]).reverse := by simp
  have hpre : (Bl ++ [u]).Nodup ∧ (Bl ++ [u]).IsChain G.Adj := by
    have e : Bl ++ u :: ρt' = (Bl ++ [u]) ++ ρt' := by simp
    rw [e] at htnd' htch'
    exact ⟨htnd'.of_append_left, htch'.left_of_append⟩
  have hdisj : ∀ v ∈ π, v ∉ A ++ u :: Bl.reverse := by
    intro v hv hvs
    rw [List.mem_append, List.mem_cons, List.mem_reverse] at hvs
    rcases hvs with hA' | rfl | hBl'
    · exact hπt v hv v (List.mem_append_left _ hA') rfl
    · exact hπt v hv v (List.mem_append_right _ List.mem_cons_self) rfl
    · exact hπt' v hv v (List.mem_append_left _ hBl') rfl
  refine ⟨π, A ++ u :: Bl.reverse, A.length, u :: ρt, u :: ρt', ?_, ?_, hdisj, by simp, ?_, ?_,
    ?_, ?_⟩
  · rw [Walks.mem_pfrom]
    refine ⟨?_, hc3.of_append_left, hc4.left_of_append⟩
    rw [← List.head?_append_of_ne_nil π (l₂ := A ++ u :: ρt) hπ]; exact hc1
  · rw [Walks.mem_OC]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · have : A ≠ [] ∨ Bl ≠ [] := by
        rcases A with _ | ⟨a0, A'⟩
        · rcases Bl with _ | ⟨b0, Bl'⟩
          · exact absurd rfl hht
          · exact Or.inr (List.cons_ne_nil _ _)
        · exact Or.inl (List.cons_ne_nil _ _)
      simp only [List.length_append, List.length_cons, List.length_reverse]
      rcases this with h | h
      · have := List.length_pos_iff.2 h; omega
      · have := List.length_pos_iff.2 h; omega
    · rw [List.nodup_cons]
      refine ⟨hdisj _ hyπ, ?_⟩
      rw [List.nodup_append]
      refine ⟨htnd.of_append_left, ?_, ?_⟩
      · rw [e2]; exact List.nodup_reverse.2 hpre.1
      · intro a ha b hb
        rw [List.mem_cons, List.mem_reverse] at hb
        rintro rfl
        rcases hb with hb | hb
        · exact hA a ha (hb ▸ hut')
        · exact hA a ha (List.mem_append_left _ hb)
    · rw [List.isChain_append]
      refine ⟨htch.left_of_append, ?_, ?_⟩
      · rw [e2]; exact List.isChain_reverse.2 (hpre.2.imp fun _ _ h => h.symm)
      · intro a ha b hb
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hb
        subst hb
        exact (List.isChain_append.1 htch).2.2 a ha u (by simp)
    · intro w hw
      have hhead : (A ++ u :: Bl.reverse).head? = (A ++ u :: ρt).head? := by cases A <;> rfl
      rw [hhead] at hw
      exact hjunc _ hlastπ w hw
    · intro w hw
      have hlast2 : (A ++ u :: Bl.reverse).getLast? = (u :: Bl.reverse).getLast? :=
        List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)
      rw [hlast2, e2, List.getLast?_reverse] at hw
      have hhead2 : (Bl ++ [u]).head? = (Bl ++ u :: ρt').head? := by cases Bl <;> rfl
      rw [hhead2] at hw
      exact (hjunc' _ hlastπ w hw).symm
  · have hget : (A ++ u :: Bl.reverse).getD A.length x = u := by simp
    rw [hget, Walks.mem_pl]
    refine ⟨rfl, ?_, htnd.of_append_right, htch.right_of_append⟩
    have hlast3 : (A ++ u :: ρt).getLast? = (u :: ρt).getLast? :=
      List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)
    rwa [hlast3] at hc2
  · have hget : (A ++ u :: Bl.reverse).getD A.length x = u := by simp
    rw [hget, Walks.mem_pl]
    refine ⟨rfl, ?_, htnd'.of_append_right, htch'.right_of_append⟩
    have hlast3 : (Bl ++ u :: ρt').getLast? = (u :: ρt').getLast? :=
      List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)
    rwa [hlast3] at hc2'
  · rw [List.take_left' rfl]; simp
  · rw [show A ++ u :: Bl.reverse = (A ++ [u]) ++ Bl.reverse by simp, List.drop_left' (by simp)]
    simp

/-- Cardinality of positions in a nodup list hitting a finset `B` is at most `B.card`. -/
private lemma card_pos_mem_le {L : List V} (hnd : L.Nodup) (x : V) (B : Finset V) :
    ((range L.length).filter (fun k => L.getD k x ∈ B)).card ≤ B.card := by
  refine Finset.card_le_card_of_injOn (fun k => L.getD k x)
    (fun k hk => (Finset.mem_filter.1 hk).2) ?_
  intro k₁ hk₁ k₂ hk₂ heq
  have h1 : k₁ < L.length := Finset.mem_range.1 (Finset.mem_filter.1 hk₁).1
  have h2 : k₂ < L.length := Finset.mem_range.1 (Finset.mem_filter.1 hk₂).1
  dsimp only at heq
  rw [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2] at heq
  have hinj := List.nodup_iff_injective_getElem.1 hnd
  have hfin : (⟨k₁, h1⟩ : Fin L.length) = ⟨k₂, h2⟩ := hinj heq
  exact congrArg Fin.val hfin

/-- Squaring bound for `greenLen`: `G_l(x,z)^2 ≤ 2 d^{-l} + 16 l b_{2l}(x)`
(`proof/overlap.md:13`). -/
private lemma greenLen_sq_le {d : ℕ} (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1)
    (l : ℕ) (x z : V) :
    Walks.greenLen G d l x z ^ 2 ≤
      2 * ((d : ℝ)⁻¹) ^ l + 16 * (l : ℝ) * Walks.failProb G d (2 * l) x := by
  have hd1 : 1 ≤ d := by omega
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd1
  have hdi0 : (0 : ℝ) ≤ (d : ℝ)⁻¹ := inv_nonneg.2 hd0.le
  have hdi1 : (d : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hd1)
  have hdd2 : ((d : ℝ) + 1) / (d : ℝ) ≤ 2 := by
    rw [div_le_iff₀ hd0]
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hG2 : ∀ (b : ℕ) (u : V), Walks.greenLen G d b u z ≤ 2 := fun b u =>
    (Finset.single_le_sum (f := fun w => Walks.greenLen G d b u w)
      (fun w _ => SCPos0.greenLen_nonneg G d b u w) (Finset.mem_univ z)).trans
      (SCClkRows.NP.rdn_term_rowsum_greenLen G d hd1 hdeg b u)
  set Sl := (Walks.pl G x z).filter (fun γ => γ.length = l + 1) with hSl_def
  have hGl : Walks.greenLen G d l x z = ∑ _γ ∈ Sl, ((d : ℝ)⁻¹) ^ l := greenLen_eq_sum_pl' l x z
  -- Split square into diagonal and off-diagonal
  have hsplit : Walks.greenLen G d l x z ^ 2 =
      ((d : ℝ)⁻¹) ^ l * Walks.greenLen G d l x z +
      ∑ p ∈ Walks.dp Sl (fun γ => Sl.erase γ), ((d : ℝ)⁻¹) ^ (2 * l) := by
    rw [hGl, sq, Finset.sum_mul_sum, Walks.sum_dp, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun γ hγ => ?_
    rw [← Finset.add_sum_erase _ _ hγ, ← pow_add, show l + l = 2 * l by omega]
  have hdiag : ((d : ℝ)⁻¹) ^ l * Walks.greenLen G d l x z ≤ 2 * ((d : ℝ)⁻¹) ^ l := by
    have := hG2 l x
    nlinarith [pow_nonneg hdi0 l]
  -- Off-diagonal bound via surjection from failing live prefixes `p` of length `≤ 2l`
  let Pset := (Walks.liveSet G x).filter (fun p => p.length ≤ 2 * l)
  let Kset (p : List V) := (range p.length).filter (fun k => p.reverse.getD k x ∈ Walks.backs G p)
  let Iset (pk : List V × ℕ) :=
    (range (pk.1.length - (pk.2 + 1))).filter
      (fun i => pk.2 + 1 + i ≤ l ∧ pk.2 + (pk.1.length - (pk.2 + 1) - i) ≤ l)
  let R1set (pki : (List V × ℕ) × ℕ) :=
    (Walks.pl G ((pki.1.1.reverse.drop (pki.1.2 + 1)).getD pki.2 x) z).filter
      (fun ρ => ρ.length = l - (pki.1.2 + 1) - pki.2 + 1)
  let R2set (pki : (List V × ℕ) × ℕ) :=
    (Walks.pl G ((pki.1.1.reverse.drop (pki.1.2 + 1)).getD pki.2 x) z).filter
      (fun ρ' => ρ'.length = l - pki.1.2 - (pki.1.1.length - (pki.1.2 + 1) - pki.2) + 1)
  set T := Walks.dp (Walks.dp (Walks.dp (Walks.dp Pset Kset) Iset) R1set) (fun q => R2set q.1)
  let R : ((((List V × ℕ) × ℕ) × List V) × List V) → List V × List V := fun q =>
    let p := q.1.1.1.1
    let k := q.1.1.1.2
    let i := q.1.1.2
    let ρ := q.1.2
    let ρ' := q.2
    let π := p.reverse.take (k + 1)
    let s := p.reverse.drop (k + 1)
    (π ++ s.take i ++ ρ, π ++ (s.drop (i + 1)).reverse ++ ρ')
  let g : ((((List V × ℕ) × ℕ) × List V) × List V) → ℝ := fun q =>
    2 * (Walks.liveWt d q.1.1.1.1 / d) * Walks.wd d q.1.2 * Walks.wd d q.2
  have hoff : ∑ p ∈ Walks.dp Sl (fun γ => Sl.erase γ), ((d : ℝ)⁻¹) ^ (2 * l) ≤
      16 * (l : ℝ) * Walks.failProb G d (2 * l) x := by
    have hsurj : ∑ p ∈ Walks.dp Sl (fun γ => Sl.erase γ), ((d : ℝ)⁻¹) ^ (2 * l) ≤ ∑ q ∈ T, g q := by
      refine Walks.sum_le_of_surj R (fun _ => by positivity) ?_ ?_
      · -- Surjectivity onto off-diagonal pairs `(c, c')`
        rintro ⟨c, c'⟩ hcc
        rw [Walks.mem_dp] at hcc
        obtain ⟨hc, hc'⟩ := hcc
        dsimp only at hc hc'
        rw [Finset.mem_erase] at hc'
        obtain ⟨hne, hc'⟩ := hc'
        rw [Finset.mem_filter] at hc hc'
        obtain ⟨hcp, hcl⟩ := hc
        obtain ⟨hc'p, hc'l⟩ := hc'
        obtain ⟨π, s, i, ρ, ρ', hπ, hs, hdisj, hi, hρ, hρ', hc_eq, hc'_eq⟩ :=
          pair_split_disj hcp hc'p (Ne.symm hne)
        obtain ⟨hπ1, hπnd, hπch⟩ := Walks.mem_pfrom.1 hπ
        obtain ⟨hs2, hsnd, hsch, hshead, hslast⟩ := Walks.mem_OC.1 hs
        have hπne : π ≠ [] := Walks.ne_nil_of_head hπ1
        have hπlen : 1 ≤ π.length := List.length_pos_iff.2 hπne
        have hρlen : 1 ≤ ρ.length := List.length_pos_iff.2 (Walks.ne_nil_of_head (Walks.mem_pl.1 hρ).1)
        have hρ'len : 1 ≤ ρ'.length := List.length_pos_iff.2 (Walks.ne_nil_of_head (Walks.mem_pl.1 hρ').1)
        have hcl_len : π.length + i + ρ.length = l + 1 := by
          have := congrArg List.length hc_eq
          simp only [List.length_append, List.length_take, min_eq_left hi.le] at this
          omega
        have hc'l_len : π.length + (s.length - (i + 1)) + ρ'.length = l + 1 := by
          have := congrArg List.length hc'_eq
          simp only [List.length_append, List.length_reverse, List.length_drop] at this
          omega
        -- Build live prefix `p = s.reverse ++ π.reverse`
        let p : List V := s.reverse ++ π.reverse
        have hprev : p.reverse = π ++ s := by simp [p]
        have hplen : p.length = π.length + s.length := by
          simp only [p, List.length_append, List.length_reverse]; omega
        have hp_le2l : p.length ≤ 2 * l := by omega
        have hp_live : Walks.IsLive G x p := by
          refine ⟨?_, ?_, ?_⟩
          · rw [← List.head?_reverse, hprev, List.head?_append_of_ne_nil _ hπne]; exact hπ1
          · rw [← List.nodup_reverse, hprev, List.nodup_append]
            exact ⟨hπnd, (List.nodup_cons.1 hsnd).2, fun a ha b hb h => hdisj a ha (h ▸ hb)⟩
          · rw [← List.isChain_reverse]
            have hch' : (π ++ s).IsChain G.Adj := by
              rw [List.isChain_append]
              refine ⟨hπch, hsch, fun a ha b hb => ?_⟩
              have hay : a = π.getLastD x := by
                have hlastπ : π.getLast? = some (π.getLastD x) :=
                  (Walks.getLastD_eq_iff hπne).1 rfl
                rw [hlastπ] at ha; simpa using ha.symm
              subst hay
              exact hshead b hb
            simpa [hprev] using hch'.imp (fun _ _ h => h.symm)
        have hy_backs : π.getLastD x ∈ Walks.backs G p := by
          obtain ⟨c1, c2, srest, hsrev⟩ : ∃ c1 c2 srest, s.reverse = c1 :: c2 :: srest := by
            have hlen_sr : 2 ≤ s.reverse.length := by simpa using hs2
            match hsr : s.reverse, hlen_sr with
            | c1 :: c2 :: srest, _ => exact ⟨c1, c2, srest, rfl⟩
          have hp_eq : p = c1 :: c2 :: (srest ++ π.reverse) := by simp [p, hsrev]
          rw [Walks.mem_backs_iff]
          refine ⟨c1, c2, srest ++ π.reverse, hp_eq, ?_, ?_⟩
          · have hc1 : s.getLast? = some c1 := by
              rw [← List.head?_reverse, hsrev]; rfl
            exact hslast c1 hc1
          · exact List.mem_append_right _ (List.mem_reverse.2
              (List.mem_of_getLast? ((Walks.getLastD_eq_iff hπne).1 rfl)))
        let k := π.length - 1
        have hk_lt : k < p.length := by omega
        have hk_getD : p.reverse.getD k x = π.getLastD x := by
          rw [hprev, List.getD_eq_getElem _ _ (by simp; omega)]
          rw [List.getElem_append_left (by omega)]
          have hlast := List.getLast?_eq_some_getLast hπne
          have hlastD : π.getLast? = some (π.getLastD x) := (Walks.getLastD_eq_iff hπne).1 rfl
          rw [hlast] at hlastD
          have hyeq : π.getLast hπne = π.getLastD x := Option.some.inj hlastD
          rw [← hyeq, List.getLast_eq_getElem]
        have htake : p.reverse.take (k + 1) = π := by
          rw [hprev, show k + 1 = π.length by omega, List.take_left' rfl]
        have hdrop : p.reverse.drop (k + 1) = s := by
          rw [hprev, show k + 1 = π.length by omega, List.drop_left' rfl]
        refine ⟨((((p, k), i), ρ), ρ'), ?_, ?_⟩
        · simp only [T, Walks.mem_dp]
          refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
          · exact Finset.mem_filter.2 ⟨(Walks.mem_liveSet G).2 hp_live, hp_le2l⟩
          · exact Finset.mem_filter.2 ⟨Finset.mem_range.2 hk_lt, hk_getD ▸ hy_backs⟩
          · simp only [Iset, Finset.mem_filter, Finset.mem_range]
            refine ⟨by omega, by omega, by omega⟩
          · simp only [R1set, Finset.mem_filter, hdrop]
            exact ⟨hρ, by omega⟩
          · simp only [R2set, Finset.mem_filter, hdrop]
            exact ⟨hρ', by omega⟩
        · simp only [R, htake, hdrop, hc_eq, hc'_eq]
      · -- Weight comparison for every `q ∈ T`
        intro q hq
        simp only [T, Walks.mem_dp, Pset, Kset, Iset, R1set, R2set, Finset.mem_filter,
          Finset.mem_range] at hq
        obtain ⟨⟨⟨⟨⟨hp_live, _⟩, ⟨hk_lt, hk_backs⟩⟩, ⟨hi_lt, hi1, hi2⟩⟩, ⟨_, hρl⟩⟩, ⟨_, hρ'l⟩⟩ := hq
        set p := q.1.1.1.1
        set k := q.1.1.1.2
        set i := q.1.1.2
        set ρ := q.1.2
        set ρ' := q.2
        have hp3 : 3 ≤ p.length := by
          obtain ⟨h1, h2, rest, hp_eq, -, hmem⟩ := Walks.mem_backs_iff.1 hk_backs
          have : 1 ≤ rest.length := List.length_pos_iff.2 (List.ne_nil_of_mem hmem)
          rw [hp_eq]; simp only [List.length_cons]; omega
        have hlw : Walks.liveWt d p / d = ((d : ℝ) + 1)⁻¹ * ((d : ℝ)⁻¹) ^ (p.length - 1) := by
          unfold Walks.liveWt
          rw [if_neg (by omega), div_eq_mul_inv, mul_assoc,
            show p.length - 1 = (p.length - 2) + 1 by omega, pow_succ]
        have hexp : p.length + (ρ.length - 1) + (ρ'.length - 1) ≤ 2 * l := by omega
        have hpow : ((d : ℝ)⁻¹) ^ (2 * l) ≤
            ((d : ℝ)⁻¹) ^ (p.length + (ρ.length - 1) + (ρ'.length - 1)) :=
          pow_le_pow_of_le_one hdi0 hdi1 hexp
        have hstep : ((d : ℝ)⁻¹) ^ (p.length + (ρ.length - 1) + (ρ'.length - 1)) =
            (((d : ℝ) + 1) / (d : ℝ)) * (Walks.liveWt d p / d) * Walks.wd d ρ * Walks.wd d ρ' := by
          rw [hlw]; unfold Walks.wd
          have h1 : ((d : ℝ) + 1) / (d : ℝ) * ((d : ℝ) + 1)⁻¹ = (d : ℝ)⁻¹ := by
            have : (d : ℝ) + 1 ≠ 0 := by positivity
            field_simp
          calc ((d : ℝ)⁻¹) ^ (p.length + (ρ.length - 1) + (ρ'.length - 1))
              = (d : ℝ)⁻¹ * ((d : ℝ)⁻¹) ^ (p.length - 1) * ((d : ℝ)⁻¹) ^ (ρ.length - 1) *
                  ((d : ℝ)⁻¹) ^ (ρ'.length - 1) := by
                rw [← pow_succ', show p.length - 1 + 1 = p.length by omega, pow_add, pow_add]
            _ = (((d : ℝ) + 1) / (d : ℝ)) * (((d : ℝ) + 1)⁻¹ * ((d : ℝ)⁻¹) ^ (p.length - 1)) *
                  ((d : ℝ)⁻¹) ^ (ρ.length - 1) * ((d : ℝ)⁻¹) ^ (ρ'.length - 1) := by
                rw [← mul_assoc (((d : ℝ) + 1) / (d : ℝ)), h1]
        refine hpow.trans ?_
        rw [hstep]
        dsimp only [g]
        have hnn : 0 ≤ (Walks.liveWt d p / d) * Walks.wd d ρ * Walks.wd d ρ' :=
          mul_nonneg (mul_nonneg (div_nonneg (Walks.liveWt_nonneg d p) hd0.le)
            (Walks.wd_nonneg d ρ)) (Walks.wd_nonneg d ρ')
        have heq1 : (((d : ℝ) + 1) / (d : ℝ)) * (Walks.liveWt d p / d) * Walks.wd d ρ *
              Walks.wd d ρ' =
            (((d : ℝ) + 1) / (d : ℝ)) * ((Walks.liveWt d p / d) * Walks.wd d ρ * Walks.wd d ρ') := by
          ring
        have heq2 : 2 * (Walks.liveWt d p / d) * Walks.wd d ρ * Walks.wd d ρ' =
            2 * ((Walks.liveWt d p / d) * Walks.wd d ρ * Walks.wd d ρ') := by ring
        rw [heq1, heq2]
        exact mul_le_mul_of_nonneg_right hdd2 hnn
    -- Evaluate `∑ q ∈ T, g q`
    refine hsurj.trans ?_
    simp only [T, Walks.sum_dp, g]
    have hinner : ∀ p ∈ Pset, ∀ k ∈ Kset p, ∀ i ∈ Iset (p, k),
        ∑ ρ ∈ R1set ((p, k), i), ∑ ρ' ∈ R2set ((p, k), i),
          2 * (Walks.liveWt d p / d) * Walks.wd d ρ * Walks.wd d ρ' ≤
        8 * (Walks.liveWt d p / d) := by
      intro p _ k _ i _
      have hfac : ∑ ρ ∈ R1set ((p, k), i), ∑ ρ' ∈ R2set ((p, k), i),
            2 * (Walks.liveWt d p / d) * Walks.wd d ρ * Walks.wd d ρ' =
          2 * (Walks.liveWt d p / d) *
            (∑ ρ ∈ R1set ((p, k), i), Walks.wd d ρ) *
            (∑ ρ' ∈ R2set ((p, k), i), Walks.wd d ρ') := by
        simp_rw [← Finset.mul_sum]
        rw [← Finset.sum_mul, ← Finset.mul_sum]
      rw [hfac]
      have hR1 : ∑ ρ ∈ R1set ((p, k), i), Walks.wd d ρ =
          Walks.greenLen G d (l - (k + 1) - i) ((p.reverse.drop (k + 1)).getD i x) z := by
        rw [greenLen_eq_sum_pl']
        refine Finset.sum_congr rfl fun ρ hρ => ?_
        have hlen := (Finset.mem_filter.1 hρ).2
        unfold Walks.wd; rw [hlen, Nat.add_sub_cancel]
      have hR2 : ∑ ρ' ∈ R2set ((p, k), i), Walks.wd d ρ' =
          Walks.greenLen G d (l - k - (p.length - (k + 1) - i))
            ((p.reverse.drop (k + 1)).getD i x) z := by
        rw [greenLen_eq_sum_pl']
        refine Finset.sum_congr rfl fun ρ' hρ' => ?_
        have hlen := (Finset.mem_filter.1 hρ').2
        unfold Walks.wd; rw [hlen, Nat.add_sub_cancel]
      rw [hR1, hR2]
      have hg1 := hG2 (l - (k + 1) - i) ((p.reverse.drop (k + 1)).getD i x)
      have hg2 := hG2 (l - k - (p.length - (k + 1) - i)) ((p.reverse.drop (k + 1)).getD i x)
      have hg10 := SCPos0.greenLen_nonneg G d (l - (k + 1) - i)
        ((p.reverse.drop (k + 1)).getD i x) z
      have hg20 := SCPos0.greenLen_nonneg G d (l - k - (p.length - (k + 1) - i))
        ((p.reverse.drop (k + 1)).getD i x) z
      have hlw0 : 0 ≤ Walks.liveWt d p / d := div_nonneg (Walks.liveWt_nonneg d p) hd0.le
      nlinarith [mul_le_mul hg1 hg2 hg20 (by norm_num)]
    calc ∑ p ∈ Pset, ∑ k ∈ Kset p, ∑ i ∈ Iset (p, k),
            ∑ ρ ∈ R1set ((p, k), i), ∑ ρ' ∈ R2set ((p, k), i),
              2 * (Walks.liveWt d p / d) * Walks.wd d ρ * Walks.wd d ρ'
        ≤ ∑ p ∈ Pset, ∑ k ∈ Kset p, ∑ _i ∈ Iset (p, k), (8 * (Walks.liveWt d p / d)) :=
          Finset.sum_le_sum fun p hp => Finset.sum_le_sum fun k hk =>
            Finset.sum_le_sum fun i hi => hinner p hp k hk i hi
      _ ≤ ∑ p ∈ Pset, 16 * (l : ℝ) * Walks.disp G d p := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hplive : Walks.IsLive G x p := (Walks.mem_liveSet G).1 (Finset.mem_filter.1 hp).1
          have hplen : p.length ≤ 2 * l := (Finset.mem_filter.1 hp).2
          have hlw0 : 0 ≤ Walks.liveWt d p / d := div_nonneg (Walks.liveWt_nonneg d p) hd0.le
          have hI : ∀ k ∈ Kset p, (Iset (p, k)).card ≤ 2 * l := fun k _ => by
            calc (Iset (p, k)).card ≤ (range (p.length - (k + 1))).card := Finset.card_filter_le _ _
              _ = p.length - (k + 1) := Finset.card_range _
              _ ≤ 2 * l := by omega
          have hK : (Kset p).card ≤ (Walks.backs G p).card := by
            have h := card_pos_mem_le (L := p.reverse) (List.nodup_reverse.2 hplive.2.1) x
              (Walks.backs G p)
            simpa [Kset] using h
          have hdisp : Walks.liveWt d p * ((Walks.backs G p).card : ℝ) / d ≤ Walks.disp G d p :=
            Walks.disp_ge_backs hd1 hdeg hplive
          calc ∑ k ∈ Kset p, ∑ _i ∈ Iset (p, k), (8 * (Walks.liveWt d p / d))
              = ∑ k ∈ Kset p, ((Iset (p, k)).card : ℝ) * (8 * (Walks.liveWt d p / d)) := by
                refine Finset.sum_congr rfl fun k _ => ?_
                rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ ∑ _k ∈ Kset p, ((2 * l : ℕ) : ℝ) * (8 * (Walks.liveWt d p / d)) :=
                Finset.sum_le_sum fun k hk =>
                  mul_le_mul_of_nonneg_right (by exact_mod_cast hI k hk) (by positivity)
            _ = ((Kset p).card : ℝ) * (((2 * l : ℕ) : ℝ) * (8 * (Walks.liveWt d p / d))) := by
                rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ ((Walks.backs G p).card : ℝ) * (((2 * l : ℕ) : ℝ) * (8 * (Walks.liveWt d p / d))) :=
                mul_le_mul_of_nonneg_right (by exact_mod_cast hK) (by positivity)
            _ = 16 * (l : ℝ) * (Walks.liveWt d p * ((Walks.backs G p).card : ℝ) / d) := by
                push_cast; ring
            _ ≤ 16 * (l : ℝ) * Walks.disp G d p :=
                mul_le_mul_of_nonneg_left hdisp (by positivity)
      _ = 16 * (l : ℝ) * Walks.failProb G d (2 * l) x := by
          rw [← Finset.mul_sum, Walks.sum_disp_len]
  linarith

/-- First inequality of `(D1)` (`proof/overlap.md:9-13`), with exponent `c2 = 1/8`. -/
private lemma d1_part1 {d : ℕ} (hd : 2 ≤ d) (hP4 : SCCutsPre.P4Stmt d)
    (δ Cs : ℝ) (Kb Ccut : ℕ) (hδ : 0 < δ) (hCs : 0 ≤ Cs) :
    ∃ C1 : ℝ, 0 ≤ C1 ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        (∀ v, G.degree v ≤ d + 1) → ∀ (O : Finset V) (W : V → ℝ) (Gm : SimpleGraph V) (a x : V)
          (pre : Option V) (n : ℕ) (Vi : ℝ) (T : SCCutsPre.Cut V d), (∀ z, 0 ≤ W z) →
          TRow G d Kb Ccut δ O W Gm a x pre n Vi T →
          ∀ lf ∈ T.P,
            ∑ l ∈ range (⌊Cs * ((SCCutsPre.rx G d W x : ℝ) + 1)⌋₊ + 1),
              spW G d O x (T.lab lf) l ≤
            C1 * (d : ℝ) ^ (-((1 / 8 : ℝ) * (SCCutsPre.rx G d W x : ℝ))) := by
  obtain ⟨CP4, _h0, hCP4, hP4all⟩ := hP4
  have hd1 : (1 : ℝ) < d := by exact_mod_cast (show 1 < d by omega)
  have hd0 : (0 : ℝ) < d := by linarith
  have hdi0 : (0 : ℝ) ≤ (d : ℝ)⁻¹ := inv_nonneg.2 hd0.le
  have hdi1 : (d : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hd1.le
  obtain ⟨M5, hM5, hpoly5⟩ := poly_le_rpow hd1 5 (show (0 : ℝ) < 1 / 8 by norm_num)
  set A1 : ℝ := Real.sqrt (2 * Real.sqrt ((Ccut : ℝ) * (d : ℝ)))
  set A2 : ℝ := Real.sqrt (16 * CP4 * (d : ℝ)) * (1 + 2 * Cs) ^ 4
  set C1 : ℝ := (Cs + 1) * (A1 + A2) * M5
  refine ⟨C1, by positivity, ?_⟩
  intro V _ _ G _ hdeg O W Gm a x pre n Vi T hW hT lf hlf
  set r := SCCutsPre.rx G d W x with hr_def
  set L := ⌊Cs * ((r : ℝ) + 1)⌋₊ with hL_def
  have hL_le : (L : ℝ) ≤ Cs * ((r : ℝ) + 1) := Nat.floor_le (by positivity)
  have hvc_pos : 0 < SCCutsPre.Vc G d W x := lt_of_lt_of_le hT.vi_pos hT.vi_le
  have hvc_le1 : SCCutsPre.Vc G d W x ≤ 1 := min_le_left _ _
  have hV0_le : SCCutsPre.V0c G d x ≤ (d : ℝ) * (d : ℝ) ^ (-(r : ℝ)) := by
    have h1 := V0c_le_Vc (G := G) (d := d) hW x
    have h2 := (rIdx_sandwich hd hvc_pos hvc_le1).2
    refine h1.trans (h2.trans_eq ?_)
    congr 1; rw [inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg hd0.le]; rfl
  have hterm : ∀ l ∈ range (L + 1),
      spW G d O x (T.lab lf) l ≤
        (A1 + A2) * (1 + (r : ℝ)) ^ 4 * (d : ℝ) ^ (-((r : ℝ) / 4)) := by
    intro l hl
    have hlL : (l : ℝ) ≤ L := by exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hl)
    by_cases hlt : l < lf.length
    · rw [spW_eq_zero_of_lt hT hlf hlt]; positivity
    · push Not at hlt
      have hsp := spW_le_greenLen (G := G) (d := d) O x (T.lab lf) l
      have hsq := greenLen_sq_le hd hdeg l x (T.lab lf)
      have hdl : ((d : ℝ)⁻¹) ^ l ≤
          Real.sqrt ((Ccut : ℝ) * (d : ℝ)) * (d : ℝ) ^ (-((r : ℝ) / 2)) :=
        (pow_le_pow_of_le_one hdi0 hdi1 hlt).trans (leaf_inv_pow_le hd hT hlf)
      have hfail := (hP4all V G hdeg).1 (2 * l) x
      have h12l : 1 + ((2 * l : ℕ) : ℝ) ≤ (1 + 2 * Cs) * (1 + (r : ℝ)) := by
        have h1 : (l : ℝ) ≤ Cs * (1 + (r : ℝ)) := hlL.trans (hL_le.trans_eq (by ring))
        have hr0 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
        calc 1 + ((2 * l : ℕ) : ℝ)
            = 1 + 2 * (l : ℝ) := by push_cast; ring
          _ ≤ (1 + (r : ℝ)) + 2 * (Cs * (1 + (r : ℝ))) := by linarith only [h1, hr0]
          _ = (1 + 2 * Cs) * (1 + (r : ℝ)) := by ring
      have hfail_bd : 16 * (l : ℝ) * Walks.failProb G d (2 * l) x ≤
          (A2 * (1 + (r : ℝ)) ^ 4 * (d : ℝ) ^ (-((r : ℝ) / 2))) ^ 2 := by
        have hfail0 : 0 ≤ Walks.failProb G d (2 * l) x :=
          Walks.failProb_nonneg (by omega) hdeg (2 * l) x
        have hstep1 : 16 * (l : ℝ) * Walks.failProb G d (2 * l) x ≤
            16 * (1 + ((2 * l : ℕ) : ℝ)) ^ 2 *
              (CP4 * (1 + ((2 * l : ℕ) : ℝ)) ^ 6 * ((d : ℝ) * (d : ℝ) ^ (-(r : ℝ)))) := by
          have hl_le : (l : ℝ) ≤ (1 + ((2 * l : ℕ) : ℝ)) ^ 2 := by
            have hl0 : (0 : ℝ) ≤ (l : ℝ) := Nat.cast_nonneg l
            push_cast
            nlinarith only [hl0]
          have hfail' : Walks.failProb G d (2 * l) x ≤
              CP4 * (1 + ((2 * l : ℕ) : ℝ)) ^ 6 * ((d : ℝ) * (d : ℝ) ^ (-(r : ℝ))) :=
            hfail.trans (mul_le_mul_of_nonneg_left hV0_le (by positivity))
          exact mul_le_mul (mul_le_mul_of_nonneg_left hl_le (by norm_num)) hfail' hfail0
            (by positivity)
        have hpow8 : (1 + ((2 * l : ℕ) : ℝ)) ^ 8 ≤ ((1 + 2 * Cs) * (1 + (r : ℝ))) ^ 8 :=
          pow_le_pow_left₀ (by positivity) h12l 8
        have hrpow_sq : ((d : ℝ) ^ (-((r : ℝ) / 2))) ^ 2 = (d : ℝ) ^ (-(r : ℝ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hd0.le]; congr 1; push_cast; ring
        have hA2sq : (A2 * (1 + (r : ℝ)) ^ 4 * (d : ℝ) ^ (-((r : ℝ) / 2))) ^ 2 =
            16 * CP4 * (d : ℝ) * ((1 + 2 * Cs) * (1 + (r : ℝ))) ^ 8 * (d : ℝ) ^ (-(r : ℝ)) := by
          dsimp only [A2]
          rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity), hrpow_sq]
          ring
        rw [hA2sq]
        calc 16 * (l : ℝ) * Walks.failProb G d (2 * l) x
            ≤ 16 * (1 + ((2 * l : ℕ) : ℝ)) ^ 2 *
                (CP4 * (1 + ((2 * l : ℕ) : ℝ)) ^ 6 * ((d : ℝ) * (d : ℝ) ^ (-(r : ℝ)))) := hstep1
          _ = 16 * CP4 * (d : ℝ) * (1 + ((2 * l : ℕ) : ℝ)) ^ 8 * (d : ℝ) ^ (-(r : ℝ)) := by ring
          _ ≤ 16 * CP4 * (d : ℝ) * ((1 + 2 * Cs) * (1 + (r : ℝ))) ^ 8 * (d : ℝ) ^ (-(r : ℝ)) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hpow8 (by positivity)) (by positivity)
      have hterm1 : 2 * ((d : ℝ)⁻¹) ^ l ≤ (A1 * (d : ℝ) ^ (-((r : ℝ) / 4))) ^ 2 := by
        have hr4 : ((d : ℝ) ^ (-((r : ℝ) / 4))) ^ 2 = (d : ℝ) ^ (-((r : ℝ) / 2)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hd0.le]; congr 1; push_cast; ring
        dsimp only [A1]
        rw [mul_pow, Real.sq_sqrt (by positivity), hr4, mul_assoc]
        exact mul_le_mul_of_nonneg_left hdl (by norm_num)
      have hsum_sq : Walks.greenLen G d l x (T.lab lf) ^ 2 ≤
          (A1 * (d : ℝ) ^ (-((r : ℝ) / 4)) +
            A2 * (1 + (r : ℝ)) ^ 4 * (d : ℝ) ^ (-((r : ℝ) / 2))) ^ 2 := by
        have hsq2 : Walks.greenLen G d l x (T.lab lf) ^ 2 ≤
            (A1 * (d : ℝ) ^ (-((r : ℝ) / 4))) ^ 2 +
            (A2 * (1 + (r : ℝ)) ^ 4 * (d : ℝ) ^ (-((r : ℝ) / 2))) ^ 2 :=
          hsq.trans (add_le_add hterm1 hfail_bd)
        have hcross : 0 ≤ 2 * (A1 * (d : ℝ) ^ (-((r : ℝ) / 4))) *
            (A2 * (1 + (r : ℝ)) ^ 4 * (d : ℝ) ^ (-((r : ℝ) / 2))) := by positivity
        rw [add_sq]
        linarith only [hsq2, hcross]
      have hg_le : Walks.greenLen G d l x (T.lab lf) ≤
          A1 * (d : ℝ) ^ (-((r : ℝ) / 4)) +
            A2 * (1 + (r : ℝ)) ^ 4 * (d : ℝ) ^ (-((r : ℝ) / 2)) := by
        have hsqrt := Real.sqrt_le_sqrt hsum_sq
        rwa [Real.sqrt_sq (SCPos0.greenLen_nonneg G d l x _),
          Real.sqrt_sq (by positivity)] at hsqrt
      have h1r4 : (1 : ℝ) ≤ (1 + (r : ℝ)) ^ 4 :=
        one_le_pow₀ (by linarith only [Nat.cast_nonneg (α := ℝ) r])
      have hd_cmp : (d : ℝ) ^ (-((r : ℝ) / 2)) ≤ (d : ℝ) ^ (-((r : ℝ) / 4)) :=
        Real.rpow_le_rpow_of_exponent_le hd1.le (by linarith only [Nat.cast_nonneg (α := ℝ) r])
      refine hsp.trans (hg_le.trans ?_)
      have hA1_bd : A1 * (d : ℝ) ^ (-((r : ℝ) / 4)) ≤
          A1 * (1 + (r : ℝ)) ^ 4 * (d : ℝ) ^ (-((r : ℝ) / 4)) :=
        mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) h1r4) (by positivity)
      have hA2_bd : A2 * (1 + (r : ℝ)) ^ 4 * (d : ℝ) ^ (-((r : ℝ) / 2)) ≤
          A2 * (1 + (r : ℝ)) ^ 4 * (d : ℝ) ^ (-((r : ℝ) / 4)) :=
        mul_le_mul_of_nonneg_left hd_cmp (by positivity)
      calc A1 * (d : ℝ) ^ (-((r : ℝ) / 4)) +
              A2 * (1 + (r : ℝ)) ^ 4 * (d : ℝ) ^ (-((r : ℝ) / 2))
          ≤ A1 * (1 + (r : ℝ)) ^ 4 * (d : ℝ) ^ (-((r : ℝ) / 4)) +
              A2 * (1 + (r : ℝ)) ^ 4 * (d : ℝ) ^ (-((r : ℝ) / 4)) :=
            add_le_add hA1_bd hA2_bd
        _ = (A1 + A2) * (1 + (r : ℝ)) ^ 4 * (d : ℝ) ^ (-((r : ℝ) / 4)) := by ring
  have hsum : ∑ l ∈ range (L + 1), spW G d O x (T.lab lf) l ≤
      ((L + 1 : ℕ) : ℝ) * ((A1 + A2) * (1 + (r : ℝ)) ^ 4 * (d : ℝ) ^ (-((r : ℝ) / 4))) := by
    calc ∑ l ∈ range (L + 1), spW G d O x (T.lab lf) l
        ≤ ∑ _l ∈ range (L + 1),
            ((A1 + A2) * (1 + (r : ℝ)) ^ 4 * (d : ℝ) ^ (-((r : ℝ) / 4))) :=
          Finset.sum_le_sum hterm
      _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hL1 : ((L + 1 : ℕ) : ℝ) ≤ (Cs + 1) * (1 + (r : ℝ)) := by
    have hr0 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
    calc ((L + 1 : ℕ) : ℝ)
        = (L : ℝ) + 1 := by push_cast; ring
      _ ≤ Cs * ((r : ℝ) + 1) + 1 := add_le_add hL_le le_rfl
      _ ≤ Cs * ((r : ℝ) + 1) + (1 + (r : ℝ)) := by linarith only [hr0]
      _ = (Cs + 1) * (1 + (r : ℝ)) := by ring
  have hpoly := hpoly5 r
  have hrpow_combine : (d : ℝ) ^ ((1 / 8 : ℝ) * (r : ℝ)) * (d : ℝ) ^ (-((r : ℝ) / 4)) =
      (d : ℝ) ^ (-((1 / 8 : ℝ) * (r : ℝ))) := by
    rw [← Real.rpow_add hd0]; congr 1; ring
  calc ∑ l ∈ range (L + 1), spW G d O x (T.lab lf) l
      ≤ ((L + 1 : ℕ) : ℝ) * ((A1 + A2) * (1 + (r : ℝ)) ^ 4 * (d : ℝ) ^ (-((r : ℝ) / 4))) := hsum
    _ ≤ ((Cs + 1) * (1 + (r : ℝ))) *
          ((A1 + A2) * (1 + (r : ℝ)) ^ 4 * (d : ℝ) ^ (-((r : ℝ) / 4))) :=
        mul_le_mul_of_nonneg_right hL1 (by positivity)
    _ = (Cs + 1) * (A1 + A2) * ((1 + (r : ℝ)) ^ 5 * (d : ℝ) ^ (-((r : ℝ) / 4))) := by ring
    _ ≤ (Cs + 1) * (A1 + A2) *
          ((M5 * (d : ℝ) ^ ((1 / 8 : ℝ) * (r : ℝ))) * (d : ℝ) ^ (-((r : ℝ) / 4))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hpoly (by positivity)) (by positivity)
    _ = C1 * (d : ℝ) ^ (-((1 / 8 : ℝ) * (r : ℝ))) := by
        dsimp only [C1]; rw [mul_assoc M5, hrpow_combine]; ring

end part1

/-! ## Section 3: Cut-tree combinatorics (injectivity, Kraft, leaf multiplicity, balance) -/

section cuttree

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}

/-- Prefix of a route is the route of the prefix (`SCCutsPreLemmas.lean:77`). -/
private lemma route_take_eq (T : SCCutsPre.Cut V d) :
    ∀ (γ : List (Fin (d + 1))) (t : ℕ), t ≤ γ.length →
      SCCutsPre.route d T (γ.take t) = (SCCutsPre.route d T γ).take (t + 1) := by
  intro γ
  induction γ using List.reverseRecOn with
  | nil =>
    intro t ht
    have ht0 : t = 0 := by simpa using ht
    subst ht0; simp [SCCutsPre.route_nil]
  | append_singleton γ' i ih =>
    intro t ht
    simp only [List.length_append, List.length_singleton] at ht
    by_cases hfull : t = γ'.length + 1
    · subst hfull
      rw [List.take_of_length_le (by simp), List.take_of_length_le
        (by rw [SCCutsPre.length_route]; simp)]
    · have ht' : t ≤ γ'.length := by omega
      rw [List.take_append_of_le_length ht', SCCutsPre.route_concat,
        List.take_append_of_le_length (by rw [SCCutsPre.length_route]; omega)]
      exact ih t ht'

/-- `route d T` is injective on `T.S ∪ T.P` (`SCCutsPreDefs.lean:122`). -/
private lemma route_injOn {x : V} {pre : Option V} {T : SCCutsPre.Cut V d}
    (hT : SCCutsPre.IsCut G d x pre T) :
    ∀ {u₁ u₂ : List (Fin (d + 1))}, u₁ ∈ T.S ∪ T.P → u₂ ∈ T.S ∪ T.P →
      SCCutsPre.route d T u₁ = SCCutsPre.route d T u₂ → u₁ = u₂ := by
  intro u₁
  induction u₁ using List.reverseRecOn with
  | nil =>
    intro u₂ _ _ heq
    have hlen := congrArg List.length heq
    rw [SCCutsPre.length_route, SCCutsPre.length_route] at hlen
    exact (List.eq_nil_of_length_eq_zero (by simpa using hlen.symm)).symm
  | append_singleton v₁ i₁ ih =>
    intro u₂ h1 h2 heq
    have hlen := congrArg List.length heq
    rw [SCCutsPre.length_route, SCCutsPre.length_route] at hlen
    have hu2_ne : u₂ ≠ [] := by intro h; subst h; simp at hlen
    obtain ⟨v₂, i₂, rfl⟩ : ∃ v₂ i₂, u₂ = v₂ ++ [i₂] :=
      ⟨u₂.dropLast, u₂.getLast hu2_ne, (List.dropLast_append_getLast hu2_ne).symm⟩
    rw [SCCutsPre.route_concat, SCCutsPre.route_concat] at heq
    have hpair := List.append_inj_left' heq (by simp)
    have hlast := List.append_inj_right' heq (by simp)
    simp only [List.cons.injEq, and_true] at hlast
    have hv1 : v₁ ∈ T.S ∪ T.P := Finset.mem_union_left _ (SCCutsPre.dropLast_mem_S hT h1)
    have hv2 : v₂ ∈ T.S ∪ T.P := Finset.mem_union_left _ (SCCutsPre.dropLast_mem_S hT h2)
    have hv_eq : v₁ = v₂ := ih hv1 hv2 hpair
    subst hv_eq
    have hi_eq : i₁ = i₂ := hT.kids_inj v₁ i₁ i₂ h1 h2 hlast
    rw [hi_eq]

/-- Every interior word of a cut has depth at most the cut depth cap (`SCCutsPreN_cut_bal.lean:136`). -/
private lemma depth_S_le (hd : 1 ≤ d) {pre : Option V} {T : SCCutsPre.Cut V d} {M : ℕ}
    (hdep : SCCutsPre.DepthLe d pre T M) {v : List (Fin (d + 1))} (hv : v ∈ T.S) :
    v.length ≤ M := by
  rcases SCCutsPre.N.cut_bal_aux.exists_leaf_below hd pre T hv with ⟨γ, hγ, hpre⟩ | ⟨γ, hγ, hpre, hm⟩
  · exact hpre.length_le.trans (hdep.1 γ hγ)
  · have := hpre.length_le; have := hdep.2 γ hγ hm; omega

/-- Every non-root interior word has at most `d` children, and the root at most `d + 1`
(`SCCutsPreDefs.lean:122`). -/
private lemma kidCount_le (hdeg : ∀ v, G.degree v ≤ d + 1) {x : V} {pre : Option V}
    {T : SCCutsPre.Cut V d} (hT : SCCutsPre.IsCut G d x pre T) :
    SCCutsPre.kidCount d T [] ≤ d + 1 ∧
      ∀ v ∈ T.S, v ≠ [] → SCCutsPre.kidCount d T v ≤ d := by
  constructor
  · unfold SCCutsPre.kidCount
    calc (univ.filter (fun i : Fin (d + 1) => ([] : List (Fin (d + 1))) ++ [i] ∈ T.S ∪ T.P)).card
        ≤ (univ : Finset (Fin (d + 1))).card := Finset.card_filter_le _ _
      _ = d + 1 := by simp
  · intro v hv hvne
    unfold SCCutsPre.kidCount
    have hpar_adj : G.Adj (T.lab v) (T.lab v.dropLast) :=
      (hT.adj v (Finset.mem_union_left _ hv) hvne).symm
    have hinj : (univ.filter (fun i : Fin (d + 1) => v ++ [i] ∈ T.S ∪ T.P)).card ≤
        ((G.neighborFinset (T.lab v)).erase (T.lab v.dropLast)).card := by
      refine Finset.card_le_card_of_injOn (fun i => T.lab (v ++ [i])) ?_ ?_
      · intro i hi
        have hmem : v ++ [i] ∈ T.S ∪ T.P := (Finset.mem_filter.1 hi).2
        refine Finset.mem_erase.2 ⟨(hT.no_back v i hmem).1 hvne, ?_⟩
        rw [SimpleGraph.mem_neighborFinset]
        have := hT.adj (v ++ [i]) hmem (by simp)
        simpa using this
      · intro i hi j hj heq
        exact hT.kids_inj v i j (Finset.mem_filter.1 hi).2 (Finset.mem_filter.1 hj).2 heq
    have hcard : ((G.neighborFinset (T.lab v)).erase (T.lab v.dropLast)).card =
        G.degree (T.lab v) - 1 := by
      rw [Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset _ _ _).2 hpar_adj),
        SimpleGraph.card_neighborFinset_eq_degree]
    have hdeg1 : 1 ≤ G.degree (T.lab v) := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      exact Finset.card_pos.2 ⟨T.lab v.dropLast, (SimpleGraph.mem_neighborFinset _ _ _).2 hpar_adj⟩
    have := hdeg (T.lab v)
    omega

/-- Kraft inequality on a cut tree (`proof/overlap.md:15`). -/
private lemma cut_kraft (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) {x : V} {pre : Option V}
    {T : SCCutsPre.Cut V d} {M : ℕ} (hT : SCCutsPre.IsCut G d x pre T)
    (hdep : SCCutsPre.DepthLe d pre T M) :
    (∀ v ∈ T.S, v ≠ [] →
      ∑ lf ∈ T.P.filter (fun lf => v <+: lf), ((d : ℝ)⁻¹) ^ lf.length ≤ ((d : ℝ)⁻¹) ^ v.length) ∧
    ∑ lf ∈ T.P, ((d : ℝ)⁻¹) ^ lf.length ≤ 2 := by
  have hd1 : 1 ≤ d := by omega
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd1
  have hkids := kidCount_le hdeg hT
  have hsub_nonroot : ∀ k : ℕ, ∀ v ∈ T.S, v ≠ [] → M + 1 - v.length = k →
      ∑ lf ∈ T.P.filter (fun lf => v <+: lf), ((d : ℝ)⁻¹) ^ lf.length ≤ ((d : ℝ)⁻¹) ^ v.length := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro v hv hvne hk
      have hv_le : v.length ≤ M := depth_S_le hd1 hdep hv
      let C := univ.filter (fun i : Fin (d + 1) => v ++ [i] ∈ T.S ∪ T.P)
      have hcover : T.P.filter (fun lf => v <+: lf) ⊆
          C.biUnion (fun i => T.P.filter (fun lf => v ++ [i] <+: lf)) := by
        intro lf hlf
        rw [Finset.mem_filter] at hlf
        obtain ⟨hlfP, ⟨rest, rfl⟩⟩ := hlf
        rcases rest with _ | ⟨i, rest'⟩
        · exfalso; simp at hlfP; exact Finset.disjoint_left.1 hT.disj hv hlfP
        · have hpre_mem : v ++ [i] ∈ T.S ∪ T.P := by
            rcases rest' with _ | ⟨j, rest''⟩
            · exact Finset.mem_union_right _ (by simpa using hlfP)
            · have hdl : (v ++ i :: j :: rest'').dropLast ∈ T.S :=
                hT.par_mem _ (Finset.mem_union_right _ hlfP) (by simp)
              have hpre : v ++ [i] <+: (v ++ i :: j :: rest'').dropLast := by
                have e : (v ++ i :: j :: rest'').dropLast = v ++ i :: (j :: rest'').dropLast := by
                  rw [List.dropLast_append_of_ne_nil (by simp)]
                  simp
                rw [e]; exact ⟨(j :: rest'').dropLast, by simp⟩
              exact Finset.mem_union_left _ (SCCutsPre.prefix_mem_S hT _ hdl _ hpre)
          exact Finset.mem_biUnion.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hpre_mem⟩,
            Finset.mem_filter.2 ⟨hlfP, ⟨rest', by simp⟩⟩⟩
      have hchild : ∀ i ∈ C,
          ∑ lf ∈ T.P.filter (fun lf => v ++ [i] <+: lf), ((d : ℝ)⁻¹) ^ lf.length ≤
            ((d : ℝ)⁻¹) ^ (v.length + 1) := by
        intro i hi
        have hmem : v ++ [i] ∈ T.S ∪ T.P := (Finset.mem_filter.1 hi).2
        rcases Finset.mem_union.1 hmem with hS | hP
        · have hk' : M + 1 - (v ++ [i]).length < k := by simp; omega
          simpa using ih _ hk' (v ++ [i]) hS (by simp) rfl
        · have hsub : T.P.filter (fun lf => v ++ [i] <+: lf) ⊆ {v ++ [i]} := by
            intro lf hlf
            rw [Finset.mem_filter] at hlf
            obtain ⟨hlfP, ⟨rest, rfl⟩⟩ := hlf
            rw [Finset.mem_singleton]
            rcases rest with _ | ⟨j, rest'⟩
            · simp
            · exfalso
              have hdl : ((v ++ [i]) ++ j :: rest').dropLast ∈ T.S :=
                hT.par_mem _ (Finset.mem_union_right _ hlfP) (by simp)
              have hpre : v ++ [i] <+: ((v ++ [i]) ++ j :: rest').dropLast := by
                rw [List.dropLast_append_of_ne_nil (by simp)]
                exact List.prefix_append _ _
              exact Finset.disjoint_left.1 hT.disj (SCCutsPre.prefix_mem_S hT _ hdl _ hpre) hP
          refine (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans ?_
          rw [Finset.sum_singleton]; simp
      calc ∑ lf ∈ T.P.filter (fun lf => v <+: lf), ((d : ℝ)⁻¹) ^ lf.length
          ≤ ∑ lf ∈ C.biUnion (fun i => T.P.filter (fun lf => v ++ [i] <+: lf)),
              ((d : ℝ)⁻¹) ^ lf.length :=
            Finset.sum_le_sum_of_subset_of_nonneg hcover (fun _ _ _ => by positivity)
        _ ≤ ∑ i ∈ C, ∑ lf ∈ T.P.filter (fun lf => v ++ [i] <+: lf), ((d : ℝ)⁻¹) ^ lf.length :=
            Walks.sum_biUnion_le' C _ _ (fun _ _ _ _ => by positivity)
        _ ≤ ∑ _i ∈ C, ((d : ℝ)⁻¹) ^ (v.length + 1) := Finset.sum_le_sum hchild
        _ = (C.card : ℝ) * ((d : ℝ)⁻¹) ^ (v.length + 1) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (d : ℝ) * ((d : ℝ)⁻¹) ^ (v.length + 1) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hkids.2 v hv hvne) (by positivity)
        _ = ((d : ℝ)⁻¹) ^ v.length := by
            rw [pow_succ', ← mul_assoc, mul_inv_cancel₀ hd0.ne', one_mul]
  refine ⟨fun v hv hvne => hsub_nonroot _ v hv hvne rfl, ?_⟩
  -- Root case
  let C0 := univ.filter (fun i : Fin (d + 1) => ([] : List (Fin (d + 1))) ++ [i] ∈ T.S ∪ T.P)
  have hcover0 : T.P ⊆ C0.biUnion (fun i => T.P.filter (fun lf => [i] <+: lf)) := by
    intro lf hlf
    rcases lf with _ | ⟨i, rest⟩
    · exact absurd hlf (Finset.disjoint_left.1 hT.disj hT.root_mem)
    · have hmem : [i] ∈ T.S ∪ T.P := by
        rcases rest with _ | ⟨j, rest'⟩
        · exact Finset.mem_union_right _ hlf
        · have hdl : (i :: j :: rest').dropLast ∈ T.S :=
            hT.par_mem _ (Finset.mem_union_right _ hlf) (by simp)
          have hpre : [i] <+: (i :: j :: rest').dropLast := by
            simp only [List.dropLast_cons_of_ne_nil (List.cons_ne_nil j rest')]
            exact ⟨(j :: rest').dropLast, rfl⟩
          exact Finset.mem_union_left _ (SCCutsPre.prefix_mem_S hT _ hdl _ hpre)
      exact Finset.mem_biUnion.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, by simpa using hmem⟩,
        Finset.mem_filter.2 ⟨hlf, ⟨rest, rfl⟩⟩⟩
  have hchild0 : ∀ i ∈ C0,
      ∑ lf ∈ T.P.filter (fun lf => [i] <+: lf), ((d : ℝ)⁻¹) ^ lf.length ≤ (d : ℝ)⁻¹ := by
    intro i hi
    have hmem : [i] ∈ T.S ∪ T.P := by simpa using (Finset.mem_filter.1 hi).2
    rcases Finset.mem_union.1 hmem with hS | hP
    · simpa using hsub_nonroot _ [i] hS (by simp) rfl
    · have hsub : T.P.filter (fun lf => [i] <+: lf) ⊆ {[i]} := by
        intro lf hlf
        rw [Finset.mem_filter] at hlf
        obtain ⟨hlfP, ⟨rest, rfl⟩⟩ := hlf
        rw [Finset.mem_singleton]
        rcases rest with _ | ⟨j, rest'⟩
        · simp
        · exfalso
          have hdl : ([i] ++ j :: rest').dropLast ∈ T.S :=
            hT.par_mem _ (Finset.mem_union_right _ hlfP) (by simp)
          have hpre : [i] <+: ([i] ++ j :: rest').dropLast := by
            rw [List.dropLast_append_of_ne_nil (by simp)]
            exact List.prefix_append _ _
          exact Finset.disjoint_left.1 hT.disj (SCCutsPre.prefix_mem_S hT _ hdl _ hpre) hP
      refine (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans ?_
      rw [Finset.sum_singleton]; simp
  calc ∑ lf ∈ T.P, ((d : ℝ)⁻¹) ^ lf.length
      ≤ ∑ lf ∈ C0.biUnion (fun i => T.P.filter (fun lf => [i] <+: lf)), ((d : ℝ)⁻¹) ^ lf.length :=
        Finset.sum_le_sum_of_subset_of_nonneg hcover0 (fun _ _ _ => by positivity)
    _ ≤ ∑ i ∈ C0, ∑ lf ∈ T.P.filter (fun lf => [i] <+: lf), ((d : ℝ)⁻¹) ^ lf.length :=
        Walks.sum_biUnion_le' C0 _ _ (fun _ _ _ _ => by positivity)
    _ ≤ ∑ _i ∈ C0, (d : ℝ)⁻¹ := Finset.sum_le_sum hchild0
    _ = (C0.card : ℝ) * (d : ℝ)⁻¹ := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((d : ℝ) + 1) * (d : ℝ)⁻¹ :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hkids.1) (by positivity)
    _ ≤ 2 := by
        rw [← div_eq_mul_inv, div_le_iff₀ hd0]
        have : (2 : ℝ) ≤ d := by exact_mod_cast hd
        linarith

/-- Leaf multiplicity at any vertex `z` is at most `d + 1` (`SCCutsPreDefs.lean:122`). -/
private lemma leaf_mult_le (hdeg : ∀ v, G.degree v ≤ d + 1) {x : V} {pre : Option V}
    {T : SCCutsPre.Cut V d} (hT : SCCutsPre.IsCut G d x pre T) (z : V) :
    (T.P.filter (fun lf => T.lab lf = z)).card ≤ d + 1 := by
  have hle : (T.P.filter (fun lf => T.lab lf = z)).card ≤ (G.neighborFinset z).card := by
    refine Finset.card_le_card_of_injOn (fun lf => T.lab lf.dropLast) ?_ ?_
    · intro lf hlf
      rw [Finset.mem_coe, Finset.mem_filter] at hlf
      have hne : lf ≠ [] := fun h => Finset.disjoint_left.1 hT.disj hT.root_mem (h ▸ hlf.1)
      rw [Finset.mem_coe, SimpleGraph.mem_neighborFinset, ← hlf.2]
      exact (hT.adj lf (Finset.mem_union_right _ hlf.1) hne).symm
    · intro lf₁ h1 lf₂ h2 heq
      rw [Finset.mem_coe, Finset.mem_filter] at h1 h2
      have hne1 : lf₁ ≠ [] := fun h => Finset.disjoint_left.1 hT.disj hT.root_mem (h ▸ h1.1)
      have hne2 : lf₂ ≠ [] := fun h => Finset.disjoint_left.1 hT.disj hT.root_mem (h ▸ h2.1)
      have hp1 : lf₁.dropLast ∈ T.S := hT.par_mem lf₁ (Finset.mem_union_right _ h1.1) hne1
      have hp2 : lf₂.dropLast ∈ T.S := hT.par_mem lf₂ (Finset.mem_union_right _ h2.1) hne2
      have hpeq : lf₁.dropLast = lf₂.dropLast := hT.inj hp1 hp2 heq
      obtain ⟨p₁, i₁, rfl⟩ : ∃ p₁ i₁, lf₁ = p₁ ++ [i₁] :=
        ⟨lf₁.dropLast, lf₁.getLast hne1, (List.dropLast_append_getLast hne1).symm⟩
      obtain ⟨p₂, i₂, rfl⟩ : ∃ p₂ i₂, lf₂ = p₂ ++ [i₂] :=
        ⟨lf₂.dropLast, lf₂.getLast hne2, (List.dropLast_append_getLast hne2).symm⟩
      simp only [List.dropLast_concat] at hpeq
      subst hpeq
      have hi : i₁ = i₂ := hT.kids_inj p₁ i₁ i₂ (Finset.mem_union_right _ h1.1)
        (Finset.mem_union_right _ h2.1) (h1.2.trans h2.2.symm)
      rw [hi]
  rw [SimpleGraph.card_neighborFinset_eq_degree] at hle
  exact hle.trans (hdeg z)

/-- Eligible split positions `t` along a reduced walk `ρ` for `j` cancellations
(`proof/overlap.md:15`). -/
private def IsElig (T : SCCutsPre.Cut V d) (pre : Option V) (ρ : List V) (j t : ℕ) : Prop :=
  t < ρ.length ∧
    if j = 0 then
      ∃ lf ∈ T.P, SCCutsPre.route d T lf = ρ.take (t + 1)
    else
      ∃ v ∈ T.S, SCCutsPre.route d T v = ρ.take (t + 1) ∧ j ∈ SCCutsPre.relDepths d pre T v

open Classical in
/-- By balance, at most `Kb * j + 1` split positions along `ρ` are eligible for `j` cancellations
(`proof/overlap.md:15`). -/
private lemma card_elig_le {x : V} {pre : Option V} {Kb : ℕ} {T : SCCutsPre.Cut V d}
    (hT : SCCutsPre.IsCut G d x pre T) (hbal : SCCutsPre.IsBal d pre Kb T)
    (ρ : List V) (j : ℕ) :
    ((range ρ.length).filter (fun t => IsElig T pre ρ j t)).card ≤ Kb * j + 1 := by
  set E := (range ρ.length).filter (fun t => IsElig T pre ρ j t) with hE_def
  by_cases hj : j = 0
  · subst hj
    simp only [Nat.mul_zero, zero_add]
    refine Finset.card_le_one.2 fun t₁ h1 t₂ h2 => ?_
    obtain ⟨h1lt, lf₁, hlf₁, hrt₁⟩ := (Finset.mem_filter.1 h1).2
    obtain ⟨h2lt, lf₂, hlf₂, hrt₂⟩ := (Finset.mem_filter.1 h2).2
    have hlen₁ : lf₁.length = t₁ := by
      have := congrArg List.length hrt₁
      rw [SCCutsPre.length_route, List.length_take, min_eq_left (by omega)] at this; omega
    have hlen₂ : lf₂.length = t₂ := by
      have := congrArg List.length hrt₂
      rw [SCCutsPre.length_route, List.length_take, min_eq_left (by omega)] at this; omega
    by_contra hne
    have hlt_contra : ∀ (a b : ℕ) (la lb : List (Fin (d + 1))),
        a < b → b < ρ.length → la ∈ T.P → lb ∈ T.P →
        la.length = a → lb.length = b →
        SCCutsPre.route d T la = ρ.take (a + 1) →
        SCCutsPre.route d T lb = ρ.take (b + 1) → False := by
      intro a b la lb hab hb hla hlb hla_len hlb_len hra hrb
      have hlb_ne : lb ≠ [] := fun h => by subst h; simp at hlb_len; omega
      have hpre_dl : lb.take a <+: lb.dropLast := by
        rw [List.dropLast_eq_take]
        have : lb.take a = (lb.take (lb.length - 1)).take a := by
          rw [List.take_take, Nat.min_eq_left (by omega)]
        rw [this]; exact List.take_prefix _ _
      have hS : lb.take a ∈ T.S :=
        SCCutsPre.prefix_mem_S hT _ (hT.par_mem lb (Finset.mem_union_right _ hlb) hlb_ne) _ hpre_dl
      have hrt : SCCutsPre.route d T (lb.take a) = SCCutsPre.route d T la := by
        rw [route_take_eq T lb a (by omega), hrb, List.take_take, Nat.min_eq_left (by omega), hra]
      have hlab : T.lab (lb.take a) = T.lab la := by
        have h := congrArg List.getLast? hrt
        rw [SCCutsPre.route_getLast?, SCCutsPre.route_getLast?] at h
        exact Option.some.inj h
      exact hT.bdry_out la hla (lb.take a) hS hlab.symm
    rcases lt_or_gt_of_ne hne with h | h
    · exact hlt_contra t₁ t₂ lf₁ lf₂ h h2lt hlf₁ hlf₂ hlen₁ hlen₂ hrt₁ hrt₂
    · exact hlt_contra t₂ t₁ lf₂ lf₁ h h1lt hlf₂ hlf₁ hlen₂ hlen₁ hrt₂ hrt₁
  · by_cases hne : E.Nonempty
    · set t₀ := E.min' hne with ht0_def
      have ht0_mem : t₀ ∈ E := Finset.min'_mem E hne
      have h0 := (Finset.mem_filter.1 ht0_mem).2
      rw [IsElig, if_neg hj] at h0
      obtain ⟨ht0_lt, v₀, hv₀S, hrt₀, hj₀⟩ := h0
      have hv0_len : v₀.length = t₀ := by
        have := congrArg List.length hrt₀
        rw [SCCutsPre.length_route, List.length_take, min_eq_left (by omega)] at this; omega
      have hsub : E ⊆ Finset.Icc t₀ (t₀ + Kb * j) := by
        intro t ht
        have ht0_le : t₀ ≤ t := Finset.min'_le E t ht
        have htE := (Finset.mem_filter.1 ht).2
        rw [IsElig, if_neg hj] at htE
        obtain ⟨ht_lt, v, hvS, hrt, hjv⟩ := htE
        have hv_len : v.length = t := by
          have := congrArg List.length hrt
          rw [SCCutsPre.length_route, List.length_take, min_eq_left (by omega)] at this; omega
        have hv'_S : v.take t₀ ∈ T.S :=
          SCCutsPre.prefix_mem_S hT v hvS (v.take t₀) (List.take_prefix t₀ v)
        have hrt' : SCCutsPre.route d T (v.take t₀) = SCCutsPre.route d T v₀ := by
          rw [route_take_eq T v t₀ (by omega), hrt, List.take_take, Nat.min_eq_left (by omega),
            hrt₀]
        have hveq : v.take t₀ = v₀ :=
          route_injOn hT (Finset.mem_union_left _ hv'_S) (Finset.mem_union_left _ hv₀S) hrt'
        have hv0_pre : v₀ <+: v := hveq ▸ List.take_prefix t₀ v
        have hrel : (t - t₀) + j ∈ SCCutsPre.relDepths d pre T v₀ := by
          rw [SCCutsPre.N.cut_bal_aux.mem_relDepths] at hjv ⊢
          rcases hjv with ⟨γ, ⟨hγP, hvγ⟩, hdiff⟩ | ⟨γ, ⟨hγS, hvγ, hm⟩, hdiff⟩
          · left
            refine ⟨γ, ⟨hγP, hv0_pre.trans hvγ⟩, ?_⟩
            have := hvγ.length_le; omega
          · right
            refine ⟨γ, ⟨hγS, hv0_pre.trans hvγ, hm⟩, ?_⟩
            have := hvγ.length_le; omega
        have hbal_ineq : (t - t₀) + j ≤ Kb * j := hbal v₀ hv₀S _ hrel j hj₀
        exact Finset.mem_Icc.2 ⟨ht0_le, by omega⟩
      calc E.card ≤ (Finset.Icc t₀ (t₀ + Kb * j)).card := Finset.card_le_card hsub
        _ = Kb * j + 1 := by rw [Nat.card_Icc]; omega
    · rw [Finset.not_nonempty_iff_eq_empty.1 hne, Finset.card_empty]; omega

end cuttree

/-! ## Section 4: Attenuation loss bounds (Pieces II.1 and II.2, `proof/overlap.md:15`) -/

section attloss

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ)

/-- `wtW` with constant weight `d^{-1}` equals `d^{-(L.length - 1)}` (`SCLargeN_q7_att.lean:19`). -/
private lemma wtW_const_inv_d :
    ∀ L : List V, SCGen.wtW (fun _ _ => (d : ℝ)⁻¹) L = ((d : ℝ)⁻¹) ^ (L.length - 1)
  | [] => by simp [SCGen.wtW]
  | [_] => by simp [SCGen.wtW]
  | _ :: b :: t => by
      simp only [SCGen.wtW, wtW_const_inv_d (b :: t), List.length_cons, Nat.add_sub_cancel]
      rw [← pow_succ']

/-- `wtW (posR G d) L ≤ d^{-(L.length - 1)}` (`proof/positive.md` (F1)). -/
private lemma wtW_posR_le_inv (L : List V) :
    SCGen.wtW (SCPos0.posR G d) L ≤ ((d : ℝ)⁻¹) ^ (L.length - 1) := by
  calc SCGen.wtW (SCPos0.posR G d) L
      ≤ SCGen.wtW (fun _ _ => (d : ℝ)⁻¹) L :=
        SCPositive.wtW_mono (SCPos0.posR_nonneg G d) (SCPos0.posR_le G d) L
    _ = ((d : ℝ)⁻¹) ^ (L.length - 1) := wtW_const_inv_d d L

/-- Vertex-attenuation product lower bound on `wtW (posR G d)` (`SCLargeN_q7_att.lean:62`). -/
private lemma inv_pow_mul_prod_posA_le :
    ∀ (x : V) (t : List V),
      ((d : ℝ)⁻¹) ^ t.length * ((x :: t).map (SCPos0.posA G d)).prod ≤
        SCGen.wtW (SCPos0.posR G d) (x :: t) * Real.sqrt (SCPos0.posA G d x)
  | x, [] => by
      have ha := (SCPos0.posA_pos G d x).le
      have hs0 : 0 ≤ Real.sqrt (SCPos0.posA G d x) := Real.sqrt_nonneg _
      have hs1 : Real.sqrt (SCPos0.posA G d x) ≤ 1 :=
        Real.sqrt_le_one.mpr (SCPos0.posA_le_one G d x)
      simp only [List.length_nil, pow_zero, one_mul, List.map_cons, List.map_nil, List.prod_cons,
        List.prod_nil, mul_one, SCGen.wtW]
      calc SCPos0.posA G d x
          = Real.sqrt (SCPos0.posA G d x) * Real.sqrt (SCPos0.posA G d x) :=
            (Real.mul_self_sqrt ha).symm
        _ ≤ Real.sqrt (SCPos0.posA G d x) * 1 := mul_le_mul_of_nonneg_left hs1 hs0
        _ = Real.sqrt (SCPos0.posA G d x) := mul_one _
  | x, y :: t => by
      have ih := inv_pow_mul_prod_posA_le y t
      have hax := (SCPos0.posA_pos G d x).le
      have hsq : Real.sqrt (SCPos0.posA G d x) * Real.sqrt (SCPos0.posA G d x) =
          SCPos0.posA G d x := Real.mul_self_sqrt hax
      have hmul : (d : ℝ)⁻¹ * SCPos0.posA G d x * Real.sqrt (SCPos0.posA G d y) =
          SCPos0.posR G d x y * Real.sqrt (SCPos0.posA G d x) := by
        unfold SCPos0.posR
        rw [Real.sqrt_mul hax]
        calc (d : ℝ)⁻¹ * SCPos0.posA G d x * Real.sqrt (SCPos0.posA G d y)
            = (d : ℝ)⁻¹ * (Real.sqrt (SCPos0.posA G d x) * Real.sqrt (SCPos0.posA G d x)) *
                Real.sqrt (SCPos0.posA G d y) := by rw [hsq]
          _ = (d : ℝ)⁻¹ * (Real.sqrt (SCPos0.posA G d x) * Real.sqrt (SCPos0.posA G d y)) *
                Real.sqrt (SCPos0.posA G d x) := by ring
      calc ((d : ℝ)⁻¹) ^ (y :: t).length * ((x :: y :: t).map (SCPos0.posA G d)).prod
          = ((d : ℝ)⁻¹ * SCPos0.posA G d x) *
              (((d : ℝ)⁻¹) ^ t.length * ((y :: t).map (SCPos0.posA G d)).prod) := by
            simp only [List.length_cons, pow_succ, List.map_cons, List.prod_cons]; ring
        _ ≤ ((d : ℝ)⁻¹ * SCPos0.posA G d x) *
              (SCGen.wtW (SCPos0.posR G d) (y :: t) * Real.sqrt (SCPos0.posA G d y)) :=
            mul_le_mul_of_nonneg_left ih (mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) hax)
        _ = SCGen.wtW (SCPos0.posR G d) (y :: t) *
              ((d : ℝ)⁻¹ * SCPos0.posA G d x * Real.sqrt (SCPos0.posA G d y)) := by ring
        _ = SCGen.wtW (SCPos0.posR G d) (x :: y :: t) * Real.sqrt (SCPos0.posA G d x) := by
            rw [hmul]; simp only [SCGen.wtW]; ring

private lemma prod_posA_le_one' : ∀ L : List V, (L.map (SCPos0.posA G d)).prod ≤ 1
  | [] => by simp
  | x :: t => by
      simp only [List.map_cons, List.prod_cons]
      exact mul_le_one₀ (SCPos0.posA_le_one G d x)
        (List.prod_nonneg fun a ha => by
          obtain ⟨v, -, rfl⟩ := List.mem_map.1 ha; exact (SCPos0.posA_pos G d v).le)
        (prod_posA_le_one' t)

private lemma one_sub_prod_posA_le :
    ∀ L : List V, 1 - (L.map (SCPos0.posA G d)).prod ≤ (L.map (SCPos0.posE G d)).sum
  | [] => by simp
  | x :: t => by
      have ih := one_sub_prod_posA_le t
      have hax1 := SCPos0.posA_le_one G d x
      have h1 : 1 - SCPos0.posA G d x ≤ SCPos0.posE G d x := by
        rw [SCPos0.one_sub_posA]
        exact mul_le_of_le_one_right (SCPos0.posE_nonneg G d x) hax1
      have h2 : 0 ≤ 1 - (t.map (SCPos0.posA G d)).prod := sub_nonneg.2 (prod_posA_le_one' G d t)
      simp only [List.map_cons, List.prod_cons, List.sum_cons]
      nlinarith [mul_nonneg (sub_nonneg.2 hax1) h2]

/-- Single-path attenuation loss: `d^{-(|L|-1)} - wtW r L ≤ d^{-(|L|-1)} Σ_{v∈L} e(v)`
(`proof/overlap.md:15`). -/
private lemma list_att_loss_le {L : List V} (hL : L ≠ []) :
    ((d : ℝ)⁻¹) ^ (L.length - 1) - SCGen.wtW (SCPos0.posR G d) L ≤
      ((d : ℝ)⁻¹) ^ (L.length - 1) * (L.map (SCPos0.posE G d)).sum := by
  obtain ⟨x, t, rfl⟩ := List.exists_cons_of_ne_nil hL
  simp only [List.length_cons, Nat.add_sub_cancel]
  have h1 : ((d : ℝ)⁻¹) ^ t.length * ((x :: t).map (SCPos0.posA G d)).prod ≤
      SCGen.wtW (SCPos0.posR G d) (x :: t) :=
    (inv_pow_mul_prod_posA_le G d x t).trans
      (mul_le_of_le_one_right (SCGen.wtW_nonneg _ (SCPos0.posR_nonneg G d) _)
        (Real.sqrt_le_one.mpr (SCPos0.posA_le_one G d x)))
  have h2 := one_sub_prod_posA_le G d (x :: t)
  have h3 : 0 ≤ ((d : ℝ)⁻¹) ^ t.length := by positivity
  calc ((d : ℝ)⁻¹) ^ t.length - SCGen.wtW (SCPos0.posR G d) (x :: t)
      ≤ ((d : ℝ)⁻¹) ^ t.length - ((d : ℝ)⁻¹) ^ t.length * ((x :: t).map (SCPos0.posA G d)).prod := by
        linarith
    _ = ((d : ℝ)⁻¹) ^ t.length * (1 - ((x :: t).map (SCPos0.posA G d)).prod) := by ring
    _ ≤ ((d : ℝ)⁻¹) ^ t.length * ((x :: t).map (SCPos0.posE G d)).sum :=
        mul_le_mul_of_nonneg_left h2 h3

/-- Sum of `f` along `route d T lf` equals the sum over `lf.take j` (`SCCutsPreDefs.lean:141`). -/
private lemma sum_map_route_eq (T : SCCutsPre.Cut V d) (f : V → ℝ) :
    ∀ lf : List (Fin (d + 1)),
      ((SCCutsPre.route d T lf).map f).sum =
        ∑ j ∈ range (lf.length + 1), f (T.lab (lf.take j)) := by
  intro lf
  induction lf using List.reverseRecOn with
  | nil => simp [SCCutsPre.route_nil]
  | append_singleton γ i ih =>
    rw [SCCutsPre.route_concat, List.map_append, List.sum_append, List.map_singleton,
      List.sum_singleton, List.length_append, List.length_singleton, Finset.sum_range_succ, ih]
    have hsum_eq : ∑ j ∈ range (γ.length + 1), f (T.lab (γ.take j)) =
        ∑ j ∈ range (γ.length + 1), f (T.lab ((γ ++ [i]).take j)) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' : j ≤ γ.length := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
      rw [List.take_append_of_le_length hj']
    rw [hsum_eq, List.take_of_length_le (by simp)]

/-- Piece II.1: total attenuation mass lost across the cut leaves (`proof/overlap.md:15`). -/
private lemma cut_att_loss_le {d : ℕ} (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1)
    {x : V} {pre : Option V} {M : ℕ} {T : SCCutsPre.Cut V d}
    (hT : SCCutsPre.IsCut G d x pre T) (hdep : SCCutsPre.DepthLe d pre T M) :
    ∑ lf ∈ T.P, (((d : ℝ)⁻¹) ^ lf.length - SCGen.wtW (SCPos0.posR G d) (SCCutsPre.route d T lf)) ≤
      2 * ∑ j ∈ range (M + 1), ∑ y, Walks.greenLen G d j x y * SCPos0.posE G d y := by
  have hd1 : 1 ≤ d := by omega
  have hkraft := cut_kraft hd hdeg hT hdep
  have hstep1 : ∑ lf ∈ T.P,
        (((d : ℝ)⁻¹) ^ lf.length - SCGen.wtW (SCPos0.posR G d) (SCCutsPre.route d T lf)) ≤
      ∑ lf ∈ T.P, ((d : ℝ)⁻¹) ^ lf.length *
        ∑ j ∈ range (lf.length + 1), SCPos0.posE G d (T.lab (lf.take j)) := by
    refine Finset.sum_le_sum fun lf _ => ?_
    have hne : SCCutsPre.route d T lf ≠ [] := by
      intro h; have := SCCutsPre.length_route T lf; rw [h] at this; simp at this
    have h := list_att_loss_le G d hne
    rw [SCCutsPre.length_route, Nat.add_sub_cancel, sum_map_route_eq] at h
    exact h
  -- Rewrite the double sum over `(lf, u <+: lf)` with `u ∈ T.S ∪ T.P`
  have hprefix_sum : ∀ lf ∈ T.P,
      ∑ j ∈ range (lf.length + 1), SCPos0.posE G d (T.lab (lf.take j)) =
        ∑ u ∈ (T.S ∪ T.P).filter (fun u => u <+: lf), SCPos0.posE G d (T.lab u) := by
    intro lf hlf
    refine Finset.sum_nbij' (fun j => lf.take j) List.length ?_ ?_ ?_ ?_ ?_
    · intro j hj
      have hjle : j ≤ lf.length := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
      refine Finset.mem_filter.2 ⟨?_, List.take_prefix j lf⟩
      by_cases hfull : j = lf.length
      · subst hfull; rw [List.take_length]; exact Finset.mem_union_right _ hlf
      · have hlf_ne : lf ≠ [] := fun h => Finset.disjoint_left.1 hT.disj hT.root_mem (h ▸ hlf)
        have hdl := hT.par_mem lf (Finset.mem_union_right _ hlf) hlf_ne
        have hpre : lf.take j <+: lf.dropLast := by
          rw [List.dropLast_eq_take]
          have : lf.take j = (lf.take (lf.length - 1)).take j := by
            rw [List.take_take, Nat.min_eq_left (by omega)]
          rw [this]; exact List.take_prefix _ _
        exact Finset.mem_union_left _ (SCCutsPre.prefix_mem_S hT _ hdl _ hpre)
    · intro u hu
      exact Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.mem_filter.1 hu).2.length_le)
    · intro j hj
      exact List.length_take_of_le (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))
    · intro u hu
      exact (SCCutsPre.N.cut_bal_aux.prefix_eq_take (Finset.mem_filter.1 hu).2).symm
    · intro _ _; rfl
  have hstep2 : ∑ lf ∈ T.P, ((d : ℝ)⁻¹) ^ lf.length *
        ∑ j ∈ range (lf.length + 1), SCPos0.posE G d (T.lab (lf.take j)) =
      ∑ u ∈ T.S ∪ T.P, SCPos0.posE G d (T.lab u) *
        ∑ lf ∈ T.P.filter (fun lf => u <+: lf), ((d : ℝ)⁻¹) ^ lf.length := by
    calc ∑ lf ∈ T.P, ((d : ℝ)⁻¹) ^ lf.length *
            ∑ j ∈ range (lf.length + 1), SCPos0.posE G d (T.lab (lf.take j))
        = ∑ lf ∈ T.P, ∑ u ∈ (T.S ∪ T.P).filter (fun u => u <+: lf),
            ((d : ℝ)⁻¹) ^ lf.length * SCPos0.posE G d (T.lab u) := by
          refine Finset.sum_congr rfl fun lf hlf => ?_
          rw [hprefix_sum lf hlf, Finset.mul_sum]
      _ = ∑ lf ∈ T.P, ∑ u ∈ T.S ∪ T.P,
            if u <+: lf then ((d : ℝ)⁻¹) ^ lf.length * SCPos0.posE G d (T.lab u) else 0 :=
          Finset.sum_congr rfl fun lf _ => Finset.sum_filter _ _
      _ = ∑ u ∈ T.S ∪ T.P, ∑ lf ∈ T.P,
            if u <+: lf then ((d : ℝ)⁻¹) ^ lf.length * SCPos0.posE G d (T.lab u) else 0 :=
          Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [Finset.mul_sum, Finset.sum_filter]
          refine Finset.sum_congr rfl fun lf _ => ?_
          split_ifs <;> ring
  have hstep3 : ∀ u ∈ T.S ∪ T.P,
      ∑ lf ∈ T.P.filter (fun lf => u <+: lf), ((d : ℝ)⁻¹) ^ lf.length ≤
        2 * ((d : ℝ)⁻¹) ^ u.length := by
    intro u hu
    rcases Finset.mem_union.1 hu with hS | hP
    · by_cases hnil : u = []
      · subst hnil
        simp only [List.nil_prefix, Finset.filter_true, List.length_nil, pow_zero, mul_one]
        exact hkraft.2
      · exact (hkraft.1 u hS hnil).trans (by linarith [show (0 : ℝ) ≤ ((d : ℝ)⁻¹) ^ u.length by positivity])
    · have hsub : T.P.filter (fun lf => u <+: lf) ⊆ {u} := by
        intro lf hlf
        rw [Finset.mem_filter] at hlf
        obtain ⟨hlfP, ⟨rest, rfl⟩⟩ := hlf
        rw [Finset.mem_singleton]
        rcases rest with _ | ⟨j, rest'⟩
        · simp
        · exfalso
          have hdl := hT.par_mem (u ++ j :: rest') (Finset.mem_union_right _ hlfP) (by simp)
          have hpre : u <+: (u ++ j :: rest').dropLast := by
            rw [List.dropLast_append_of_ne_nil (by simp)]
            exact List.prefix_append _ _
          exact Finset.disjoint_left.1 hT.disj (SCCutsPre.prefix_mem_S hT _ hdl _ hpre) hP
      refine (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans ?_
      rw [Finset.sum_singleton]
      linarith [show (0 : ℝ) ≤ ((d : ℝ)⁻¹) ^ u.length by positivity]
  -- Embed `T.S ∪ T.P` into `(Walks.pfrom G x).filter (·.length ≤ M + 1)` via `route d T`
  have hstep4 : ∑ u ∈ T.S ∪ T.P, ((d : ℝ)⁻¹) ^ u.length * SCPos0.posE G d (T.lab u) ≤
      ∑ j ∈ range (M + 1), ∑ y, Walks.greenLen G d j x y * SCPos0.posE G d y := by
    have hgr : ∑ j ∈ range (M + 1), ∑ y, Walks.greenLen G d j x y * SCPos0.posE G d y =
        ∑ γ ∈ (Walks.pfrom G x).filter (fun γ => γ.length ≤ M + 1),
          ((d : ℝ)⁻¹) ^ (γ.length - 1) * SCPos0.posE G d (γ.getLastD x) := by
      have h1 : ∀ j : ℕ, ∑ y, Walks.greenLen G d j x y * SCPos0.posE G d y =
          ∑ γ ∈ (Walks.pfrom G x).filter (fun γ => γ.length = j + 1),
            ((d : ℝ)⁻¹) ^ (γ.length - 1) * SCPos0.posE G d (γ.getLastD x) := by
        intro j
        rw [← Finset.sum_fiberwise ((Walks.pfrom G x).filter (fun γ => γ.length = j + 1))
          (fun γ => γ.getLastD x)]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [greenLen_eq_sum_pl', Finset.sum_mul]
        have hfilt : ((Walks.pfrom G x).filter (fun γ => γ.length = j + 1)).filter
            (fun γ => γ.getLastD x = y) = (Walks.pl G x y).filter (fun γ => γ.length = j + 1) := by
          rw [Walks.pl_eq_filter, Finset.filter_filter, Finset.filter_filter]
          exact Finset.filter_congr fun _ _ => by tauto
        rw [hfilt]
        refine Finset.sum_congr rfl fun γ hγ => ?_
        have hlen := (Finset.mem_filter.1 hγ).2
        have hlast : γ.getLastD x = y := (Walks.getLastD_eq_iff (Walks.ne_nil_of_head
          (Walks.mem_pl.1 (Finset.mem_filter.1 hγ).1).1)).2
          (Walks.mem_pl.1 (Finset.mem_filter.1 hγ).1).2.1
        rw [hlen, Nat.add_sub_cancel, hlast]
      simp_rw [h1]
      rw [← Finset.sum_biUnion]
      · congr 1; ext γ
        simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
        constructor
        · rintro ⟨j, hj, hγ, hlen⟩; exact ⟨hγ, by omega⟩
        · rintro ⟨hγ, hlen⟩
          have hpos : 1 ≤ γ.length :=
            List.length_pos_iff.2 (Walks.ne_nil_of_head (Walks.mem_pfrom.1 hγ).1)
          exact ⟨γ.length - 1, by omega, hγ, by omega⟩
      · intro j₁ _ j₂ _ hne
        refine Finset.disjoint_left.2 fun γ h1 h2 => hne ?_
        have e1 := (Finset.mem_filter.1 h1).2
        have e2 := (Finset.mem_filter.1 h2).2
        omega
    rw [hgr]
    refine Walks.sum_le_of_inj (SCCutsPre.route d T)
      (fun γ _ => mul_nonneg (by positivity) (SCPos0.posE_nonneg G d _)) ?_
      (fun u₁ h1 u₂ h2 heq => route_injOn hT h1 h2 heq) ?_
    · intro u hu
      refine Finset.mem_filter.2 ⟨SCCutsPre.route_mem_pfrom hT u hu, ?_⟩
      rw [SCCutsPre.length_route]
      rcases Finset.mem_union.1 hu with hS | hP
      · exact Nat.add_le_add_right (depth_S_le hd1 hdep hS) 1
      · exact Nat.add_le_add_right (hdep.1 u hP) 1
    · intro u hu
      have hne : SCCutsPre.route d T u ≠ [] := by
        intro h; have := SCCutsPre.length_route T u; rw [h] at this; simp at this
      have hlast : (SCCutsPre.route d T u).getLastD x = T.lab u :=
        (Walks.getLastD_eq_iff hne).2 (SCCutsPre.route_getLast? T u)
      rw [SCCutsPre.length_route, Nat.add_sub_cancel, hlast]
  calc ∑ lf ∈ T.P, (((d : ℝ)⁻¹) ^ lf.length - SCGen.wtW (SCPos0.posR G d) (SCCutsPre.route d T lf))
      ≤ ∑ u ∈ T.S ∪ T.P, SCPos0.posE G d (T.lab u) *
          ∑ lf ∈ T.P.filter (fun lf => u <+: lf), ((d : ℝ)⁻¹) ^ lf.length :=
        hstep1.trans_eq hstep2
    _ ≤ ∑ u ∈ T.S ∪ T.P, SCPos0.posE G d (T.lab u) * (2 * ((d : ℝ)⁻¹) ^ u.length) :=
        Finset.sum_le_sum fun u hu =>
          mul_le_mul_of_nonneg_left (hstep3 u hu) (SCPos0.posE_nonneg G d _)
    _ = 2 * ∑ u ∈ T.S ∪ T.P, ((d : ℝ)⁻¹) ^ u.length * SCPos0.posE G d (T.lab u) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun u _ => by ring
    _ ≤ 2 * ∑ j ∈ range (M + 1), ∑ y, Walks.greenLen G d j x y * SCPos0.posE G d y :=
        mul_le_mul_of_nonneg_left hstep4 (by norm_num)

/-- Attenuated version of `spW` (`proof/overlap.md:15`). -/
private def spWAtt (O : Finset V) (x z : V) (l : ℕ) : ℝ :=
  ∑ γ ∈ (Walks.pfrom G x).filter
      (fun γ => γ.length = l + 1 ∧ γ.getLastD x = z ∧ ∀ y ∈ γ.tail, y ∉ O),
    SCGen.wtW (SCPos0.posR G d) γ

private lemma spWAtt_nonneg (O : Finset V) (x z : V) (l : ℕ) : 0 ≤ spWAtt G d O x z l :=
  Finset.sum_nonneg fun _ _ => SCGen.wtW_nonneg _ (SCPos0.posR_nonneg G d) _

/-- `attLen` as a sum over `Walks.pl` (`SCTransportBDefs.lean:51`). -/
private lemma attLen_eq_sum_pl (l : ℕ) (x z : V) :
    SCTransportB.attLen G d l x z =
      ∑ γ ∈ (Walks.pl G x z).filter (fun γ => γ.length = l + 1),
        SCGen.wtW (SCPos0.posR G d) γ := by
  unfold SCTransportB.attLen
  refine Finset.sum_bij (fun p _ => p.1.support) ?_ ?_ ?_ ?_
  · intro p hp
    rw [Finset.mem_filter] at hp ⊢
    refine ⟨Walks.mem_pl.2 ⟨?_, ?_, p.2.support_nodup, p.1.isChain_adj_support⟩, ?_⟩
    · rw [List.head?_eq_some_head p.1.support_ne_nil, SimpleGraph.Walk.head_support]
    · rw [List.getLast?_eq_some_getLast p.1.support_ne_nil, SimpleGraph.Walk.getLast_support]
    · rw [SimpleGraph.Walk.length_support, hp.2]
  · intro p _ q _ h
    exact Subtype.ext (SimpleGraph.Walk.support_injective h)
  · intro γ hγ
    rw [Finset.mem_filter, Walks.mem_pl] at hγ
    obtain ⟨⟨hhead, hlast, hnd, hch⟩, hlen⟩ := hγ
    have hne : γ ≠ [] := Walks.ne_nil_of_head hhead
    have h1 : γ.head hne = x := by rw [List.head?_eq_some_head hne] at hhead; simpa using hhead
    have h2 : γ.getLast hne = z := by rw [List.getLast?_eq_some_getLast hne] at hlast; simpa using hlast
    let w : G.Walk x z := (SimpleGraph.Walk.ofSupport γ hne hch).copy h1 h2
    have hw : w.support = γ := by simp [w, SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_ofSupport]
    refine ⟨⟨w, (SimpleGraph.Walk.isPath_def _).2 (hw ▸ hnd)⟩,
      Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, hw⟩
    change w.length = l
    have := w.length_support; rw [hw] at this; omega
  · intro _ _; rfl

/-- Pointwise attenuation loss of `spW` is bounded by `greenLen - attLen` (`proof/overlap.md:15`). -/
private lemma spW_sub_spWAtt_le (O : Finset V) (x z : V) (l : ℕ) :
    0 ≤ spW G d O x z l - spWAtt G d O x z l ∧
    spW G d O x z l - spWAtt G d O x z l ≤
      Walks.greenLen G d l x z - SCTransportB.attLen G d l x z := by
  unfold spW spWAtt
  rw [← Finset.sum_sub_distrib, greenLen_eq_sum_pl', attLen_eq_sum_pl, ← Finset.sum_sub_distrib]
  have hnn : ∀ γ ∈ (Walks.pl G x z).filter (fun γ => γ.length = l + 1),
      0 ≤ ((d : ℝ)⁻¹) ^ l - SCGen.wtW (SCPos0.posR G d) γ := by
    intro γ hγ
    have hlen := (Finset.mem_filter.1 hγ).2
    have h := wtW_posR_le_inv G d γ
    rw [hlen, Nat.add_sub_cancel] at h
    linarith
  have hsub : (Walks.pfrom G x).filter
      (fun γ => γ.length = l + 1 ∧ γ.getLastD x = z ∧ ∀ y ∈ γ.tail, y ∉ O) ⊆
      (Walks.pl G x z).filter (fun γ => γ.length = l + 1) := by
    intro γ hγ
    simp only [Finset.mem_filter] at hγ ⊢
    rw [Walks.pl_eq_filter, Finset.mem_filter]
    exact ⟨⟨hγ.1, hγ.2.2.1⟩, hγ.2.1⟩
  exact ⟨Finset.sum_nonneg fun γ hγ => hnn γ (hsub hγ),
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun γ hγ _ => hnn γ hγ⟩

end attloss

/-! ## Section 5: Attenuated pairs reduction (Piece II.3, `proof/overlap.md:15`) -/

section attpairs

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- `nbKappa d (d⁻¹) j ≤ 2 d^{-j}` for `d ≥ 2` (`SCLargeN_q7_red.lean:77`). -/
private lemma nbKappa_inv_le {d : ℕ} (hd : 2 ≤ d) (j : ℕ) :
    SCGen.nbKappa d ((d : ℝ)⁻¹) j ≤ 2 * ((d : ℝ)⁻¹) ^ j := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  cases j with
  | zero => simp [SCGen.nbKappa]
  | succ k =>
    simp only [SCGen.nbKappa]
    have hpow : ((d : ℝ)⁻¹) ^ (2 * (k + 1)) =
        ((d : ℝ)⁻¹) ^ k * (d : ℝ)⁻¹ * ((d : ℝ)⁻¹) ^ (k + 1) := by
      have h1 : 2 * (k + 1) = k + 1 + (k + 1) := by omega
      rw [h1, pow_add, pow_succ]
    have hcancel : (d : ℝ) ^ k * ((d : ℝ)⁻¹) ^ k = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ hd0.ne', one_pow]
    have hfrac : ((d : ℝ) + 1) * (d : ℝ)⁻¹ ≤ 2 := by
      rw [← div_eq_mul_inv, div_le_iff₀ hd0]; linarith
    have hmul : ((d : ℝ) + 1) * (d : ℝ) ^ k * ((d : ℝ)⁻¹) ^ (2 * (k + 1)) =
        (((d : ℝ) + 1) * (d : ℝ)⁻¹) * ((d : ℝ) ^ k * ((d : ℝ)⁻¹) ^ k) * ((d : ℝ)⁻¹) ^ (k + 1) := by
      rw [hpow]; ring
    rw [hmul, hcancel, mul_one]
    exact mul_le_mul_of_nonneg_right hfrac (by positivity)

/-- Piece II.3: attenuated cut-route × other-route pairs via NB-word reduction
(`proof/overlap.md:15`). -/
private lemma att_pairs_le {d : ℕ} (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1)
    {Kb Ccut : ℕ} {δ : ℝ} {O : Finset V} {W : V → ℝ} {Gm : SimpleGraph V} {a x : V}
    {pre : Option V} {n : ℕ} {Vi : ℝ} {T : SCCutsPre.Cut V d}
    (hT : TRow G d Kb Ccut δ O W Gm a x pre n Vi T) (L : ℕ)
    (hsum : Summable (fun M : ℕ => SCPositive.posUl G d 0 M x x))
    (hdiag : SCPositive.posU G d 0 x x ≤ 1 + SCPos0.posE G d x) :
    ∑ lf ∈ T.P, SCGen.wtW (SCPos0.posR G d) (SCCutsPre.route d T lf) *
        ∑ l ∈ range (L + 1), spWAtt G d O x (T.lab lf) l ≤
      (Ccut : ℝ) * SCCutsPre.Vc G d W x + 8 * ((Kb : ℝ) + 1) * SCPos0.posE G d x := by
  classical
  set s := SCPositive.posS G d 0 with hs_def
  have hs_eq : s = SCPos0.posR G d := by funext u v; simp [s, SCPositive.posS]
  have hs0 : ∀ u v, 0 ≤ s u v := SCPositive.posS_nonneg G d 0
  have hsym : ∀ u v, s u v = s v u := SCPositive.posS_symm G d 0
  have hsσ : ∀ u v, G.Adj u v → s u v ≤ (d : ℝ)⁻¹ := fun u v _ =>
    SCPositive.posS_le G d (fun _ => le_rfl) u v
  -- Collect all `O`-avoiding simple paths of length `≤ L + 1`
  let PO := (Walks.pfrom G x).filter (fun γ => γ.length ≤ L + 1 ∧ ∀ y ∈ γ.tail, y ∉ O)
  have hPO_sum : ∀ z : V,
      ∑ l ∈ range (L + 1), spWAtt G d O x z l =
        ∑ γ ∈ PO.filter (fun γ => γ.getLastD x = z), SCGen.wtW s γ.reverse := by
    intro z
    have heq : ∀ l ∈ range (L + 1), spWAtt G d O x z l =
        ∑ γ ∈ (PO.filter (fun γ => γ.getLastD x = z)).filter (fun γ => γ.length = l + 1),
          SCGen.wtW s γ.reverse := by
      intro l hl
      have hlL : l ≤ L := Nat.lt_succ_iff.1 (Finset.mem_range.1 hl)
      unfold spWAtt
      rw [← hs_eq]
      have hfilt : (Walks.pfrom G x).filter
          (fun γ => γ.length = l + 1 ∧ γ.getLastD x = z ∧ ∀ y ∈ γ.tail, y ∉ O) =
          (PO.filter (fun γ => γ.getLastD x = z)).filter (fun γ => γ.length = l + 1) := by
        ext γ; simp only [PO, Finset.mem_filter]; constructor
        · rintro ⟨h1, h2, h3, h4⟩; exact ⟨⟨⟨h1, by omega, h4⟩, h3⟩, h2⟩
        · rintro ⟨⟨⟨h1, _, h4⟩, h3⟩, h2⟩; exact ⟨h1, h2, h3, h4⟩
      rw [hfilt]
      exact Finset.sum_congr rfl fun γ _ => (SCGen.wtW_reverse s hsym γ).symm
    have hpart : (PO.filter (fun γ => γ.getLastD x = z)) =
        (range (L + 1)).biUnion (fun l =>
          (PO.filter (fun γ => γ.getLastD x = z)).filter (fun γ => γ.length = l + 1)) := by
      ext γ
      simp only [PO, Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
      constructor
      · rintro ⟨⟨h1, hle, hO⟩, hlast⟩
        have hpos : 1 ≤ γ.length :=
          List.length_pos_iff.2 (Walks.ne_nil_of_head (Walks.mem_pfrom.1 h1).1)
        exact ⟨γ.length - 1, by omega, ⟨⟨h1, hle, hO⟩, hlast⟩, by omega⟩
      · rintro ⟨l, -, hmem, -⟩; exact hmem
    rw [hpart, Finset.sum_biUnion]
    · exact Finset.sum_congr rfl fun l hl => heq l hl
    · intro l₁ _ l₂ _ hne
      refine Finset.disjoint_left.2 fun γ h1 h2 => hne ?_
      have e1 := (Finset.mem_filter.1 h1).2
      have e2 := (Finset.mem_filter.1 h2).2
      omega
  set Pairs := Walks.dp T.P (fun lf => PO.filter (fun γ => γ.getLastD x = T.lab lf)) with hPairs_def
  have hLHS : ∑ lf ∈ T.P, SCGen.wtW (SCPos0.posR G d) (SCCutsPre.route d T lf) *
        ∑ l ∈ range (L + 1), spWAtt G d O x (T.lab lf) l =
      ∑ q ∈ Pairs, SCGen.wtW s (SCCutsPre.route d T q.1) * SCGen.wtW s q.2.reverse := by
    rw [Walks.sum_dp, ← hs_eq]
    refine Finset.sum_congr rfl fun lf _ => ?_
    rw [hPO_sum, Finset.mul_sum]
  rw [hLHS]
  -- Split `Pairs` into empty reductions (`length = 1`) and nonempty reductions (`2 ≤ length`)
  set PairsA := Pairs.filter (fun q => (SCGen.nbJoin (SCCutsPre.route d T q.1) q.2.reverse).1.length = 1)
  set PairsB := Pairs.filter (fun q => ¬ (SCGen.nbJoin (SCCutsPre.route d T q.1) q.2.reverse).1.length = 1)
  rw [← Finset.sum_filter_add_sum_filter_not Pairs
    (fun q => (SCGen.nbJoin (SCCutsPre.route d T q.1) q.2.reverse).1.length = 1)]
  -- Helper: NBW membership of `route d T lf` and `γ.reverse`
  have hnbw_pair : ∀ q ∈ Pairs,
      SCCutsPre.route d T q.1 ∈ SCGen.nbw G q.1.length ∧
      q.2.reverse ∈ SCGen.nbw G (q.2.length - 1) ∧
      (SCCutsPre.route d T q.1).getLast? = q.2.reverse.head? ∧
      (SCCutsPre.route d T q.1).head? = some x ∧
      q.2.reverse.getLast? = some x := by
    intro q hq
    rw [Walks.mem_dp] at hq
    obtain ⟨hlf, hγ⟩ := hq
    simp only [PO, Finset.mem_filter, Walks.mem_pfrom] at hγ
    obtain ⟨⟨⟨hhead, hnd, hch⟩, _, _⟩, hlast⟩ := hγ
    have hγne : q.2 ≠ [] := Walks.ne_nil_of_head hhead
    have hγlen : 1 ≤ q.2.length := List.length_pos_iff.2 hγne
    have hrt_mem := SCCutsPre.route_mem_pfrom hT.adm.cut q.1 (Finset.mem_union_right _ hlf)
    obtain ⟨hrt_head, hrt_nd, hrt_ch⟩ := Walks.mem_pfrom.1 hrt_mem
    have hrt_ne : SCCutsPre.route d T q.1 ≠ [] := Walks.ne_nil_of_head hrt_head
    refine ⟨?_, ?_, ?_, hrt_head, ?_⟩
    · rw [SCGen.N.nbJoin_decomp_mem_nbw]
      exact ⟨SCCutsPre.length_route T q.1,
        IntersectionBound.isNBW_of_spath ⟨hrt_ne, hrt_nd, hrt_ch⟩⟩
    · rw [SCGen.N.nbJoin_decomp_mem_nbw]
      refine ⟨by simp; omega, IntersectionBound.isNBW_of_spath ⟨by simpa, List.nodup_reverse.2 hnd,
        List.isChain_reverse.2 (hch.imp fun _ _ h => h.symm)⟩⟩
    · rw [SCCutsPre.route_getLast?, List.head?_reverse, (Walks.getLastD_eq_iff hγne).1 hlast]
    · rw [List.getLast?_reverse]; exact hhead
  -- Case A: empty reductions cost at most `Ccut * Vc G d W x`
  have hCaseA : ∑ q ∈ PairsA, SCGen.wtW s (SCCutsPre.route d T q.1) * SCGen.wtW s q.2.reverse ≤
      (Ccut : ℝ) * SCCutsPre.Vc G d W x := by
    have hinjA : ∀ q₁ ∈ PairsA, ∀ q₂ ∈ PairsA, q₁.1 = q₂.1 → q₁ = q₂ := by
      have heq_rt : ∀ q ∈ PairsA, q.2 = SCCutsPre.route d T q.1 := by
        intro q hq
        have hqP := (Finset.mem_filter.1 hq).1
        have hlen1 := (Finset.mem_filter.1 hq).2
        obtain ⟨h1, h2, hj, -, -⟩ := hnbw_pair q hqP
        obtain ⟨a, b, c, u, hρ, hw1, hw2, -, -, -, -, -⟩ := SCGen.nbJoin_decomp h1 h2 hj
        rw [hρ] at hlen1
        simp only [List.length_append, List.length_cons] at hlen1
        have ha0 : a = [] := List.eq_nil_of_length_eq_zero (by omega)
        have hb0 : b = [] := List.eq_nil_of_length_eq_zero (by omega)
        subst ha0; subst hb0
        have hrev : q.2.reverse = (SCCutsPre.route d T q.1).reverse := by
          rw [hw1, hw2]; simp
        exact List.reverse_injective hrev
      intro q₁ h1 q₂ h2 hfst
      exact Prod.ext hfst (by rw [heq_rt q₁ h1, heq_rt q₂ h2, hfst])
    have hsumA : ∑ q ∈ PairsA, SCGen.wtW s (SCCutsPre.route d T q.1) * SCGen.wtW s q.2.reverse ≤
        ∑ lf ∈ T.P, ((d : ℝ)⁻¹) ^ (2 * lf.length) := by
      refine Walks.sum_le_of_inj Prod.fst (fun _ _ => by positivity)
        (fun q hq => (Walks.mem_dp.1 (Finset.mem_filter.1 hq).1).1) hinjA ?_
      intro q hq
      have hqP := (Finset.mem_filter.1 hq).1
      have hlen1 := (Finset.mem_filter.1 hq).2
      obtain ⟨h1, h2, hj, -, -⟩ := hnbw_pair q hqP
      obtain ⟨a, b, c, u, hρ, hw1, hw2, -, -, -, -, -⟩ := SCGen.nbJoin_decomp h1 h2 hj
      rw [hρ] at hlen1
      simp only [List.length_append, List.length_cons] at hlen1
      have ha0 : a = [] := List.eq_nil_of_length_eq_zero (by omega)
      have hb0 : b = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst ha0; subst hb0
      have hw_eq : q.2.reverse = (SCCutsPre.route d T q.1).reverse := by
        rw [hw1, hw2]; simp
      rw [hw_eq, SCGen.wtW_reverse s hsym, hs_eq]
      have hbd := wtW_posR_le_inv G d (SCCutsPre.route d T q.1)
      rw [SCCutsPre.length_route, Nat.add_sub_cancel] at hbd
      have hnn := SCGen.wtW_nonneg _ (SCPos0.posR_nonneg G d) (SCCutsPre.route d T q.1)
      calc SCGen.wtW (SCPos0.posR G d) (SCCutsPre.route d T q.1) *
              SCGen.wtW (SCPos0.posR G d) (SCCutsPre.route d T q.1)
          ≤ ((d : ℝ)⁻¹) ^ q.1.length * ((d : ℝ)⁻¹) ^ q.1.length :=
            mul_le_mul hbd hbd hnn (by positivity)
        _ = ((d : ℝ)⁻¹) ^ (2 * q.1.length) := by rw [← pow_add, two_mul]
    have hleaf : ∑ lf ∈ T.P, ((d : ℝ)⁻¹) ^ (2 * lf.length) ≤ SCCutsPre.leafMass d pre T := by
      unfold SCCutsPre.leafMass
      have hnn : 0 ≤ ∑ γ ∈ T.S, (SCCutsPre.missing d pre T γ : ℝ) *
          ((d : ℝ)⁻¹) ^ (2 * (γ.length + 1)) := Finset.sum_nonneg fun _ _ => by positivity
      linarith
    exact hsumA.trans (hleaf.trans (hT.adm.mass.trans
      (mul_le_mul_of_nonneg_left hT.vi_le (Nat.cast_nonneg _))))
  -- Case B: nonempty reductions cost at most `8 * (Kb + 1) * posE G d x`
  have hCaseB : ∑ q ∈ PairsB, SCGen.wtW s (SCCutsPre.route d T q.1) * SCGen.wtW s q.2.reverse ≤
      8 * ((Kb : ℝ) + 1) * SCPos0.posE G d x := by
    let Mmax := n + Ccut + L
    let Mset := Finset.Ico 1 (Mmax + 1)
    let Rset (M : ℕ) := (SCGen.nbw G M).filter (fun ρ => ρ.head? = some x ∧ ρ.getLast? = some x)
    let Jset := range (n + Ccut + 1)
    let Eset (ρ : List V) (j : ℕ) := (range ρ.length).filter (fun t => IsElig T pre ρ j t)
    set Cod := Walks.dp (Walks.dp (Walks.dp (Walks.dp Mset Rset) (fun _ => Jset))
      (fun q => Eset q.1.2 q.2)) (fun q => SCGen.nbExt G (q.1.1.2[q.2]?) q.1.2)
    let φ : List (Fin (d + 1)) × List V → (((ℕ × List V) × ℕ) × ℕ) × List V := fun q =>
      let w₁ := SCCutsPre.route d T q.1
      let w₂ := q.2.reverse
      let res := SCGen.nbJoin w₁ w₂
      let t := q.1.length - res.2
      ((((res.1.length - 1, res.1), res.2), t), w₁.drop t)
    have hB1 : ∑ q ∈ PairsB, SCGen.wtW s (SCCutsPre.route d T q.1) * SCGen.wtW s q.2.reverse ≤
        ∑ z ∈ Cod, SCGen.wtW s z.1.1.1.2 * SCGen.wtW s z.2 ^ 2 := by
      refine Walks.sum_le_of_inj φ
        (fun z _ => mul_nonneg (SCGen.wtW_nonneg s hs0 _) (sq_nonneg _)) ?_ ?_ ?_
      · -- `φ` maps `PairsB` into `Cod`
        intro q hq
        have hqP := (Finset.mem_filter.1 hq).1
        have hne1 := (Finset.mem_filter.1 hq).2
        obtain ⟨h1, h2, hj, hrt_head, hγ_last⟩ := hnbw_pair q hqP
        obtain ⟨a, b, c, u, hρ, hw1, hw2, hclen, hal, hbl, hρnbw, huc⟩ := SCGen.nbJoin_decomp h1 h2 hj
        set res := SCGen.nbJoin (SCCutsPre.route d T q.1) q.2.reverse with hres_def
        have hlfP : q.1 ∈ T.P := (Walks.mem_dp.1 hqP).1
        have hγPO : q.2 ∈ PO := (Finset.mem_filter.1 (Walks.mem_dp.1 hqP).2).1
        have hlf_le : q.1.length ≤ n + Ccut := hT.adm.depth.1 q.1 hlfP
        have hγ_le : q.2.length ≤ L + 1 := (Finset.mem_filter.1 hγPO).2.1
        have hρ_len : res.1.length = a.length + 1 + b.length := by rw [hρ]; simp; omega
        have hM_ge1 : 1 ≤ res.1.length - 1 := by omega
        have hM_eq : res.1.length - 1 = q.1.length + (q.2.length - 1) - 2 * res.2 := by omega
        have hM_le : res.1.length - 1 ≤ Mmax := by omega
        have ht_eq : q.1.length - res.2 = a.length := by omega
        have hdrop_eq : (SCCutsPre.route d T q.1).drop (q.1.length - res.2) = u :: c := by
          rw [ht_eq, hw1, List.drop_left' rfl]
        have hget : res.1[q.1.length - res.2]? = some u := by
          rw [ht_eq, hρ, List.getElem?_append_right (le_refl _), Nat.sub_self]; rfl
        have hρ_head : res.1.head? = some x := by
          rw [← hrt_head, hρ, hw1]; cases a <;> simp
        have hρ_last : res.1.getLast? = some x := by
          rw [← hγ_last, hρ, hw2,
            List.getLast?_append_of_ne_nil a (List.cons_ne_nil u b),
            List.getLast?_append_of_ne_nil c.reverse (List.cons_ne_nil u b)]
        have htake_eq : res.1.take (a.length + 1) = (SCCutsPre.route d T q.1).take (a.length + 1) := by
          rw [hρ, hw1, show a ++ u :: b = (a ++ [u]) ++ b by simp,
            show a ++ u :: c = (a ++ [u]) ++ c by simp,
            List.take_left' (by simp), List.take_left' (by simp)]
        have helig : IsElig T pre res.1 res.2 (q.1.length - res.2) := by
          rw [ht_eq]
          refine ⟨by omega, ?_⟩
          by_cases hj0 : res.2 = 0
          · rw [if_pos hj0]
            have ha_full : a.length = q.1.length := by omega
            refine ⟨q.1, hlfP, ?_⟩
            rw [htake_eq, ha_full, List.take_of_length_le (by rw [SCCutsPre.length_route])]
          · rw [if_neg hj0]
            have hlf_ne : q.1 ≠ [] :=
              fun h => Finset.disjoint_left.1 hT.adm.cut.disj hT.adm.cut.root_mem (h ▸ hlfP)
            have hdl := hT.adm.cut.par_mem q.1 (Finset.mem_union_right _ hlfP) hlf_ne
            have hpre_dl : q.1.take a.length <+: q.1.dropLast := by
              rw [List.dropLast_eq_take]
              have : q.1.take a.length = (q.1.take (q.1.length - 1)).take a.length := by
                rw [List.take_take, Nat.min_eq_left (by omega)]
              rw [this]; exact List.take_prefix _ _
            have hvS : q.1.take a.length ∈ T.S :=
              SCCutsPre.prefix_mem_S hT.adm.cut _ hdl _ hpre_dl
            refine ⟨q.1.take a.length, hvS, ?_, ?_⟩
            · rw [route_take_eq T q.1 a.length (by omega), htake_eq]
            · rw [SCCutsPre.N.cut_bal_aux.mem_relDepths]
              left
              refine ⟨q.1, ⟨hlfP, List.take_prefix _ _⟩, ?_⟩
              rw [List.length_take_of_le (by omega)]; omega
        simp only [Cod, φ, Walks.mem_dp, Mset, Rset, Jset, Eset, Finset.mem_Ico, Finset.mem_filter,
          Finset.mem_range]
        rw [← hres_def]
        refine ⟨⟨⟨⟨⟨hM_ge1, by omega⟩, ⟨?_, hρ_head, hρ_last⟩⟩, by omega⟩, ⟨by omega, helig⟩⟩, ?_⟩
        · rw [hM_eq]; exact hρnbw
        · rw [hdrop_eq, hget, ← hclen]; exact huc
      · -- Injectivity of `φ` on `PairsB`
        intro q₁ h1 q₂ h2 hφ
        have h1P := (Finset.mem_filter.1 h1).1
        have h2P := (Finset.mem_filter.1 h2).1
        obtain ⟨hn1a, hn1b, hj1, -, -⟩ := hnbw_pair q₁ h1P
        obtain ⟨hn2a, hn2b, hj2, -, -⟩ := hnbw_pair q₂ h2P
        obtain ⟨a₁, b₁, c₁, u₁, hρ₁, hw1₁, hw2₁, -, hal₁, -, -, -⟩ := SCGen.nbJoin_decomp hn1a hn1b hj1
        obtain ⟨a₂, b₂, c₂, u₂, hρ₂, hw1₂, hw2₂, -, hal₂, -, -, -⟩ := SCGen.nbJoin_decomp hn2a hn2b hj2
        have heq_ρ : (SCGen.nbJoin (SCCutsPre.route d T q₁.1) q₁.2.reverse).1 =
            (SCGen.nbJoin (SCCutsPre.route d T q₂.1) q₂.2.reverse).1 :=
          congrArg (fun z => z.1.1.1.2) hφ
        have heq_t : q₁.1.length - (SCGen.nbJoin (SCCutsPre.route d T q₁.1) q₁.2.reverse).2 =
            q₂.1.length - (SCGen.nbJoin (SCCutsPre.route d T q₂.1) q₂.2.reverse).2 :=
          congrArg (fun z => z.1.2) hφ
        have heq_uc : (SCCutsPre.route d T q₁.1).drop
              (q₁.1.length - (SCGen.nbJoin (SCCutsPre.route d T q₁.1) q₁.2.reverse).2) =
            (SCCutsPre.route d T q₂.1).drop
              (q₂.1.length - (SCGen.nbJoin (SCCutsPre.route d T q₂.1) q₂.2.reverse).2) :=
          congrArg Prod.snd hφ
        have ht1 : q₁.1.length - (SCGen.nbJoin (SCCutsPre.route d T q₁.1) q₁.2.reverse).2 =
            a₁.length := by omega
        have ht2 : q₂.1.length - (SCGen.nbJoin (SCCutsPre.route d T q₂.1) q₂.2.reverse).2 =
            a₂.length := by omega
        have ha_len : a₁.length = a₂.length := by omega
        have hρ_eq : a₁ ++ u₁ :: b₁ = a₂ ++ u₂ :: b₂ := by rw [← hρ₁, ← hρ₂, heq_ρ]
        have ha_eq : a₁ = a₂ := List.append_inj_left hρ_eq ha_len
        have hub_eq : u₁ :: b₁ = u₂ :: b₂ := List.append_inj_right hρ_eq ha_len
        have huc_eq : u₁ :: c₁ = u₂ :: c₂ := by
          rw [ht1, hw1₁, List.drop_left' rfl, ht2, hw1₂, List.drop_left' rfl] at heq_uc
          exact heq_uc
        have hw1_eq : SCCutsPre.route d T q₁.1 = SCCutsPre.route d T q₂.1 := by
          rw [hw1₁, hw1₂, ha_eq, huc_eq]
        have hq1_eq : q₁.1 = q₂.1 :=
          route_injOn hT.adm.cut
            (Finset.mem_union_right _ (Walks.mem_dp.1 h1P).1)
            (Finset.mem_union_right _ (Walks.mem_dp.1 h2P).1) hw1_eq
        have hc_eq : c₁ = c₂ := (List.cons.inj huc_eq).2
        have hw2_eq : q₁.2.reverse = q₂.2.reverse := by
          rw [hw2₁, hw2₂, hc_eq, hub_eq]
        exact Prod.ext hq1_eq (List.reverse_injective hw2_eq)
      · -- Exact weight identity via `SCGen.wtW_append_reverse`
        intro q hq
        have hqP := (Finset.mem_filter.1 hq).1
        obtain ⟨h1, h2, hj, -, -⟩ := hnbw_pair q hqP
        obtain ⟨a, b, c, u, hρ, hw1, hw2, -, hal, -, -, -⟩ := SCGen.nbJoin_decomp h1 h2 hj
        have ht : q.1.length - (SCGen.nbJoin (SCCutsPre.route d T q.1) q.2.reverse).2 = a.length := by
          omega
        dsimp only [φ]
        rw [ht, hρ, hw1, List.drop_left' rfl, hw2]
        exact le_of_eq (SCGen.wtW_append_reverse s hsym a b c u)
    -- Sum over `Cod`
    refine hB1.trans ?_
    simp only [Cod, Walks.sum_dp]
    have hJ : ∀ ρ : List V,
        ∑ j ∈ Jset, ∑ t ∈ Eset ρ j, ∑ uc ∈ SCGen.nbExt G (ρ[t]?) j,
          SCGen.wtW s ρ * SCGen.wtW s uc ^ 2 ≤
        8 * ((Kb : ℝ) + 1) * SCGen.wtW s ρ := by
      intro ρ
      have hρ0 := SCGen.wtW_nonneg s hs0 ρ
      calc ∑ j ∈ Jset, ∑ t ∈ Eset ρ j, ∑ uc ∈ SCGen.nbExt G (ρ[t]?) j,
              SCGen.wtW s ρ * SCGen.wtW s uc ^ 2
          = SCGen.wtW s ρ * ∑ j ∈ Jset, ∑ t ∈ Eset ρ j,
              ∑ uc ∈ SCGen.nbExt G (ρ[t]?) j, SCGen.wtW s uc ^ 2 := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun t _ => ?_
            rw [Finset.mul_sum]
        _ ≤ SCGen.wtW s ρ * ∑ j ∈ Jset, ∑ _t ∈ Eset ρ j, (2 * ((d : ℝ)⁻¹) ^ j) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ =>
              Finset.sum_le_sum fun t _ => ?_) hρ0
            exact (SCGen.nbExt_sum_sq_le hdeg s hs0 hsσ (ρ[t]?) j).trans (nbKappa_inv_le hd j)
        _ ≤ SCGen.wtW s ρ * ∑ j ∈ Jset, (((Kb : ℝ) * j + 1) * (2 * ((d : ℝ)⁻¹) ^ j)) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) hρ0
            rw [Finset.sum_const, nsmul_eq_mul]
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact_mod_cast card_elig_le hT.adm.cut hT.adm.bal ρ j
        _ ≤ SCGen.wtW s ρ * (2 * ((Kb : ℝ) + 1) *
              ∑ j ∈ Jset, ((j : ℝ) + 1) * ((d : ℝ)⁻¹) ^ j) := by
            refine mul_le_mul_of_nonneg_left ?_ hρ0
            rw [Finset.mul_sum]
            refine Finset.sum_le_sum fun j _ => ?_
            have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
            have hKb0 : (0 : ℝ) ≤ Kb := Nat.cast_nonneg Kb
            have hcoeff : ((Kb : ℝ) * j + 1) * 2 ≤ 2 * ((Kb : ℝ) + 1) * ((j : ℝ) + 1) := by
              nlinarith
            calc ((Kb : ℝ) * j + 1) * (2 * ((d : ℝ)⁻¹) ^ j)
                = (((Kb : ℝ) * j + 1) * 2) * ((d : ℝ)⁻¹) ^ j := by ring
              _ ≤ (2 * ((Kb : ℝ) + 1) * ((j : ℝ) + 1)) * ((d : ℝ)⁻¹) ^ j :=
                  mul_le_mul_of_nonneg_right hcoeff (by positivity)
              _ = 2 * ((Kb : ℝ) + 1) * (((j : ℝ) + 1) * ((d : ℝ)⁻¹) ^ j) := by ring
        _ ≤ SCGen.wtW s ρ * (2 * ((Kb : ℝ) + 1) * 4) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              (SCPos0.sum_succ_inv_pow_le hd _) (by positivity)) hρ0
        _ = 8 * ((Kb : ℝ) + 1) * SCGen.wtW s ρ := by ring
    have hMsum : ∑ M ∈ Mset, SCPositive.posUl G d 0 M x x ≤ SCPos0.posE G d x := by
      have h0mem : (0 : ℕ) ∈ range (Mmax + 1) := Finset.mem_range.2 (by omega)
      have hsub : Mset ⊆ (range (Mmax + 1)).erase 0 := by
        intro M hM
        rw [Finset.mem_Ico] at hM
        exact Finset.mem_erase.2 ⟨by omega, Finset.mem_range.2 hM.2⟩
      have h1 : ∑ M ∈ Mset, SCPositive.posUl G d 0 M x x ≤
          ∑ M ∈ (range (Mmax + 1)).erase 0, SCPositive.posUl G d 0 M x x :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub
          (fun M _ _ => SCPositive.posUl_nonneg G d 0 M x x)
      have hsplit := Finset.add_sum_erase (range (Mmax + 1))
        (fun M => SCPositive.posUl G d 0 M x x) h0mem
      rw [SCPositive.posUl_zero_len, if_pos rfl] at hsplit
      have hle : ∑ M ∈ range (Mmax + 1), SCPositive.posUl G d 0 M x x ≤
          SCPositive.posU G d 0 x x :=
        hsum.sum_le_tsum (range (Mmax + 1)) (fun M _ => SCPositive.posUl_nonneg G d 0 M x x)
      linarith
    calc ∑ M ∈ Mset, ∑ ρ ∈ Rset M, ∑ j ∈ Jset, ∑ t ∈ Eset ρ j,
            ∑ uc ∈ SCGen.nbExt G (ρ[t]?) j, SCGen.wtW s ρ * SCGen.wtW s uc ^ 2
        ≤ ∑ M ∈ Mset, ∑ ρ ∈ Rset M, (8 * ((Kb : ℝ) + 1) * SCGen.wtW s ρ) :=
          Finset.sum_le_sum fun M _ => Finset.sum_le_sum fun ρ _ => hJ ρ
      _ = 8 * ((Kb : ℝ) + 1) * ∑ M ∈ Mset, SCPositive.posUl G d 0 M x x := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun M _ => ?_
          rw [← Finset.mul_sum]; rfl
      _ ≤ 8 * ((Kb : ℝ) + 1) * SCPos0.posE G d x :=
          mul_le_mul_of_nonneg_left hMsum (by positivity)
  linarith

end attpairs

/-! ## Section 6: Assembly of `N.d1_proof` (`proof/overlap.md:9-15`) -/

/-- **[D1]** (`SCOverlapNodes.lean:20`, `proof/overlap.md:9-15`). -/
theorem N.d1_proof {d : ℕ} (hd : 2 ≤ d) (hP4 : SCCutsPre.P4Stmt d) : D1Stmt d := by
  intro δ Cs Kb Ccut hδ hCs
  obtain ⟨C1, hC1, H1⟩ := d1_part1 hd hP4 δ Cs Kb Ccut hδ hCs
  obtain ⟨CP4, _h0, hCP4, hP4all⟩ := hP4
  obtain ⟨Ch, hCh, hCharge⟩ := SCCutsPre.N.p4_charge_proof hd (SCCutsPre.N.p4_fail_proof hd)
  obtain ⟨C0, hC0, Hv0⟩ := SCTransport.v0_bundle hd Ch
  obtain ⟨Catt, hCatt, Hatt⟩ := SCTransportB.q7_att_proof hd Ch hCh
  obtain ⟨_, _, Huexc⟩ := SCPositive.u_exc_proof hd
  have hd1 : (1 : ℝ) < d := by exact_mod_cast (show 1 < d by omega)
  have hd0 : (0 : ℝ) < d := by linarith
  obtain ⟨M6, hM6, hpoly6⟩ := poly_le_rpow hd1 6 (show (0 : ℝ) < 1 / 8 by norm_num)
  obtain ⟨M7, hM7, hpoly7⟩ := poly_le_rpow hd1 7 (show (0 : ℝ) < 1 / 2 by norm_num)
  set K_p1 : ℝ := C1 * (2 * C0 * CP4 * (1 + (Ccut : ℝ) + 1 / δ) ^ 6) * M6
  set K_p2 : ℝ := ((d : ℝ) + 1) * Real.sqrt ((Ccut : ℝ) * (d : ℝ)) *
    Catt * (1 + Cs) ^ 7 * M7
  set K_p3 : ℝ := (Ccut : ℝ) + 8 * ((Kb : ℝ) + 1) * C0
  set C2 : ℝ := K_p1 + K_p2 + K_p3
  refine ⟨1 / 8, max C1 C2, by norm_num, le_trans hC1 (le_max_left _ _), ?_⟩
  intro V _ _ G _ hdeg O W Gm a x pre n Vi T hW hT
  have hpart1 := H1 V G hdeg O W Gm a x pre n Vi T hW hT
  refine ⟨fun lf hlf => (hpart1 lf hlf).trans
    (mul_le_mul_of_nonneg_right (le_max_left C1 C2) (by positivity)), ?_⟩
  -- Part II: bound by `C2 * Vc G d W x ≤ max C1 C2 * Vc G d W x`
  have hvc0 : 0 ≤ SCCutsPre.Vc G d W x := (lt_of_lt_of_le hT.vi_pos hT.vi_le).le
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right C1 C2) hvc0)
  set r := SCCutsPre.rx G d W x with hr_def
  set L := ⌊Cs * ((r : ℝ) + 1)⌋₊ with hL_def
  obtain ⟨hch_bd, hch_G, -⟩ := hCharge V G hdeg
  obtain ⟨hv0_bd, hv0_e, -, -, -⟩ := Hv0 V G hdeg (SCCutsPre.cutCharge G d) hch_bd hch_G
  obtain ⟨hsumU, -, hdiagU⟩ := Huexc V G hdeg
  have hV0_nn : 0 ≤ SCCutsPre.V0c G d x :=
    le_trans (inv_nonneg.2 (Nat.cast_nonneg _)) (hv0_bd x).1
  -- Split LHS into Pieces II.1 (cut loss), II.2 (other-path loss), II.3 (attenuated pairs)
  have hdecomp :
      ∑ lf ∈ T.P, ((d : ℝ)⁻¹) ^ lf.length *
          ∑ l ∈ range (L + 1), spW G d O x (T.lab lf) l ≤
      (∑ lf ∈ T.P, (((d : ℝ)⁻¹) ^ lf.length -
          SCGen.wtW (SCPos0.posR G d) (SCCutsPre.route d T lf)) *
          ∑ l ∈ range (L + 1), spW G d O x (T.lab lf) l) +
      (∑ lf ∈ T.P, ((d : ℝ)⁻¹) ^ lf.length *
          ∑ l ∈ range (L + 1), (spW G d O x (T.lab lf) l - spWAtt G d O x (T.lab lf) l)) +
      (∑ lf ∈ T.P, SCGen.wtW (SCPos0.posR G d) (SCCutsPre.route d T lf) *
          ∑ l ∈ range (L + 1), spWAtt G d O x (T.lab lf) l) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun lf _ => ?_
    have hwt_le : SCGen.wtW (SCPos0.posR G d) (SCCutsPre.route d T lf) ≤
        ((d : ℝ)⁻¹) ^ lf.length := by
      have h := wtW_posR_le_inv G d (SCCutsPre.route d T lf)
      rwa [SCCutsPre.length_route, Nat.add_sub_cancel] at h
    have hdiff_nn : 0 ≤ ∑ l ∈ range (L + 1),
        (spW G d O x (T.lab lf) l - spWAtt G d O x (T.lab lf) l) :=
      Finset.sum_nonneg fun l _ => (spW_sub_spWAtt_le G d O x (T.lab lf) l).1
    rw [Finset.sum_sub_distrib] at hdiff_nn ⊢
    nlinarith
  -- Piece II.1: cut attenuation loss
  have hP1 : ∑ lf ∈ T.P, (((d : ℝ)⁻¹) ^ lf.length -
        SCGen.wtW (SCPos0.posR G d) (SCCutsPre.route d T lf)) *
        ∑ l ∈ range (L + 1), spW G d O x (T.lab lf) l ≤
      K_p1 * SCCutsPre.Vc G d W x := by
    have hloss_nn : ∀ lf ∈ T.P, 0 ≤ ((d : ℝ)⁻¹) ^ lf.length -
        SCGen.wtW (SCPos0.posR G d) (SCCutsPre.route d T lf) := fun lf _ => by
      have h := wtW_posR_le_inv G d (SCCutsPre.route d T lf)
      rw [SCCutsPre.length_route, Nat.add_sub_cancel] at h; linarith
    have hcut_loss := cut_att_loss_le G hd hdeg hT.adm.cut hT.adm.depth
    have hgreen_e : ∑ j ∈ range (n + Ccut + 1),
          ∑ y, Walks.greenLen G d j x y * SCPos0.posE G d y ≤
        C0 * CP4 * (1 + (n : ℝ) + (Ccut : ℝ)) ^ 6 * SCCutsPre.Vc G d W x := by
      calc ∑ j ∈ range (n + Ccut + 1), ∑ y, Walks.greenLen G d j x y * SCPos0.posE G d y
          ≤ ∑ j ∈ range (n + Ccut + 1),
              ∑ y, Walks.greenLen G d j x y * (C0 * SCCutsPre.Vc G d W y) := by
            refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun y _ =>
              mul_le_mul_of_nonneg_left ?_ (SCPos0.greenLen_nonneg G d j x y)
            exact (hv0_e y).1.trans (mul_le_mul_of_nonneg_left (V0c_le_Vc hW y) (by linarith))
        _ = C0 * ∑ j ∈ range (n + Ccut + 1),
              ∑ y, Walks.greenLen G d j x y * SCCutsPre.Vc G d W y := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ => by ring
        _ ≤ C0 * ∑ j ∈ range (n + Ccut + 1),
              (CP4 * (1 + (j : ℝ)) ^ 5 * SCCutsPre.Vc G d W x) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ =>
              (hP4all V G hdeg).2.1 W hW j x) (by linarith)
        _ ≤ C0 * ∑ _j ∈ range (n + Ccut + 1),
              (CP4 * (1 + (n : ℝ) + (Ccut : ℝ)) ^ 5 * SCCutsPre.Vc G d W x) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j hj => ?_) (by linarith)
            have hjle : (j : ℝ) ≤ (n : ℝ) + (Ccut : ℝ) := by
              exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (by positivity) (by linarith) 5) hCP4) hvc0
        _ = C0 * CP4 * (1 + (n : ℝ) + (Ccut : ℝ)) ^ 6 * SCCutsPre.Vc G d W x := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
    have hn_le : (n : ℝ) ≤ (r : ℝ) / δ := by
      have hcomp : δ * (n : ℝ) ≤ (r : ℝ) := hT.comp
      exact (le_div_iff₀ hδ).2 (by linarith)
    have hpoly_n : 1 + (n : ℝ) + (Ccut : ℝ) ≤ (1 + (Ccut : ℝ) + 1 / δ) * (1 + (r : ℝ)) := by
      have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
      have h1d : 0 ≤ 1 / δ := by positivity
      have hC0' : (0 : ℝ) ≤ Ccut := Nat.cast_nonneg Ccut
      have : (r : ℝ) / δ = (1 / δ) * (r : ℝ) := by ring
      nlinarith
    have hpow6 : (1 + (n : ℝ) + (Ccut : ℝ)) ^ 6 ≤
        (1 + (Ccut : ℝ) + 1 / δ) ^ 6 * (1 + (r : ℝ)) ^ 6 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hpoly_n 6
    have hcancel : (d : ℝ) ^ (-((1 / 8 : ℝ) * (r : ℝ))) * (1 + (r : ℝ)) ^ 6 ≤ M6 := by
      have hp := hpoly6 r
      have h1 : (d : ℝ) ^ (-((1 / 8 : ℝ) * (r : ℝ))) * (d : ℝ) ^ ((1 / 8 : ℝ) * (r : ℝ)) = 1 := by
        rw [← Real.rpow_add hd0, neg_add_cancel, Real.rpow_zero]
      calc (d : ℝ) ^ (-((1 / 8 : ℝ) * (r : ℝ))) * (1 + (r : ℝ)) ^ 6
          ≤ (d : ℝ) ^ (-((1 / 8 : ℝ) * (r : ℝ))) *
              (M6 * (d : ℝ) ^ ((1 / 8 : ℝ) * (r : ℝ))) :=
            mul_le_mul_of_nonneg_left hp (by positivity)
        _ = M6 * ((d : ℝ) ^ (-((1 / 8 : ℝ) * (r : ℝ))) *
              (d : ℝ) ^ ((1 / 8 : ℝ) * (r : ℝ))) := by ring
        _ = M6 := by rw [h1, mul_one]
    calc ∑ lf ∈ T.P, (((d : ℝ)⁻¹) ^ lf.length -
            SCGen.wtW (SCPos0.posR G d) (SCCutsPre.route d T lf)) *
            ∑ l ∈ range (L + 1), spW G d O x (T.lab lf) l
        ≤ ∑ lf ∈ T.P, (((d : ℝ)⁻¹) ^ lf.length -
            SCGen.wtW (SCPos0.posR G d) (SCCutsPre.route d T lf)) *
            (C1 * (d : ℝ) ^ (-((1 / 8 : ℝ) * (r : ℝ)))) :=
          Finset.sum_le_sum fun lf hlf =>
            mul_le_mul_of_nonneg_left (hpart1 lf hlf) (hloss_nn lf hlf)
      _ = (C1 * (d : ℝ) ^ (-((1 / 8 : ℝ) * (r : ℝ)))) *
            ∑ lf ∈ T.P, (((d : ℝ)⁻¹) ^ lf.length -
              SCGen.wtW (SCPos0.posR G d) (SCCutsPre.route d T lf)) := by
          rw [← Finset.sum_mul, mul_comm]
      _ ≤ (C1 * (d : ℝ) ^ (-((1 / 8 : ℝ) * (r : ℝ)))) *
            (2 * (C0 * CP4 * (1 + (n : ℝ) + (Ccut : ℝ)) ^ 6 * SCCutsPre.Vc G d W x)) :=
          mul_le_mul_of_nonneg_left (hcut_loss.trans
            (mul_le_mul_of_nonneg_left hgreen_e (by norm_num))) (by positivity)
      _ ≤ (C1 * (d : ℝ) ^ (-((1 / 8 : ℝ) * (r : ℝ)))) *
            (2 * (C0 * CP4 * ((1 + (Ccut : ℝ) + 1 / δ) ^ 6 * (1 + (r : ℝ)) ^ 6) *
              SCCutsPre.Vc G d W x)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hpow6 (by positivity)) hvc0) (by norm_num)) (by positivity)
      _ = C1 * (2 * C0 * CP4 * (1 + (Ccut : ℝ) + 1 / δ) ^ 6) *
            ((d : ℝ) ^ (-((1 / 8 : ℝ) * (r : ℝ))) * (1 + (r : ℝ)) ^ 6) *
            SCCutsPre.Vc G d W x := by ring
      _ ≤ K_p1 * SCCutsPre.Vc G d W x := by
          dsimp only [K_p1]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hcancel (by positivity)) hvc0
  -- Piece II.2: other-path attenuation loss via `SCTransportB.q7_att_proof`
  have hP2 : ∑ lf ∈ T.P, ((d : ℝ)⁻¹) ^ lf.length *
        ∑ l ∈ range (L + 1), (spW G d O x (T.lab lf) l - spWAtt G d O x (T.lab lf) l) ≤
      K_p2 * SCCutsPre.Vc G d W x := by
    have hA_unif : ∀ z : V,
        ∑ lf ∈ T.P.filter (fun lf => T.lab lf = z), ((d : ℝ)⁻¹) ^ lf.length ≤
          ((d : ℝ) + 1) * Real.sqrt ((Ccut : ℝ) * (d : ℝ)) * (d : ℝ) ^ (-((r : ℝ) / 2)) := by
      intro z
      calc ∑ lf ∈ T.P.filter (fun lf => T.lab lf = z), ((d : ℝ)⁻¹) ^ lf.length
          ≤ ∑ _lf ∈ T.P.filter (fun lf => T.lab lf = z),
              (Real.sqrt ((Ccut : ℝ) * (d : ℝ)) * (d : ℝ) ^ (-((r : ℝ) / 2))) :=
            Finset.sum_le_sum fun lf hlf => leaf_inv_pow_le hd hT (Finset.mem_filter.1 hlf).1
        _ = ((T.P.filter (fun lf => T.lab lf = z)).card : ℝ) *
              (Real.sqrt ((Ccut : ℝ) * (d : ℝ)) * (d : ℝ) ^ (-((r : ℝ) / 2))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((d : ℝ) + 1) * (Real.sqrt ((Ccut : ℝ) * (d : ℝ)) * (d : ℝ) ^ (-((r : ℝ) / 2))) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast leaf_mult_le hdeg hT.adm.cut z)
              (by positivity)
        _ = ((d : ℝ) + 1) * Real.sqrt ((Ccut : ℝ) * (d : ℝ)) * (d : ℝ) ^ (-((r : ℝ) / 2)) := by
            ring
    have hB_loss : ∑ z : V, ∑ l ∈ range (L + 1),
          (spW G d O x z l - spWAtt G d O x z l) ≤
        Catt * (1 + Cs) ^ 7 * (1 + (r : ℝ)) ^ 7 * SCCutsPre.Vc G d W x := by
      rw [Finset.sum_comm]
      have hL_le : (L : ℝ) ≤ Cs * ((r : ℝ) + 1) := Nat.floor_le (by positivity)
      have h1L : 1 + (L : ℝ) ≤ (1 + Cs) * (1 + (r : ℝ)) := by nlinarith [Nat.cast_nonneg (α := ℝ) r]
      have hpow7 : (1 + (L : ℝ)) ^ 7 ≤ (1 + Cs) ^ 7 * (1 + (r : ℝ)) ^ 7 := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) h1L 7
      calc ∑ l ∈ range (L + 1), ∑ z : V, (spW G d O x z l - spWAtt G d O x z l)
          ≤ ∑ l ∈ range (L + 1),
              ∑ z : V, (Walks.greenLen G d l x z - SCTransportB.attLen G d l x z) :=
            Finset.sum_le_sum fun l _ => Finset.sum_le_sum fun z _ =>
              (spW_sub_spWAtt_le G d O x z l).2
        _ ≤ ∑ l ∈ range (L + 1), (Catt * (1 + (l : ℝ)) ^ 6 * SCCutsPre.V0c G d x) :=
            Finset.sum_le_sum fun l _ =>
              (Hatt V G hdeg (SCCutsPre.cutCharge G d) hch_bd hch_G x l).2
        _ ≤ ∑ _l ∈ range (L + 1), (Catt * (1 + (L : ℝ)) ^ 6 * SCCutsPre.Vc G d W x) := by
            refine Finset.sum_le_sum fun l hl => ?_
            have hlL : (l : ℝ) ≤ L := by exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hl)
            have hpow6 : (1 + (l : ℝ)) ^ 6 ≤ (1 + (L : ℝ)) ^ 6 :=
              pow_le_pow_left₀ (by positivity) (by linarith) 6
            exact mul_le_mul (mul_le_mul_of_nonneg_left hpow6 hCatt)
              (V0c_le_Vc (G := G) (d := d) hW x) hV0_nn (by positivity)
        _ = Catt * (1 + (L : ℝ)) ^ 7 * SCCutsPre.Vc G d W x := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
        _ ≤ Catt * ((1 + Cs) ^ 7 * (1 + (r : ℝ)) ^ 7) * SCCutsPre.Vc G d W x :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow7 hCatt) hvc0
        _ = Catt * (1 + Cs) ^ 7 * (1 + (r : ℝ)) ^ 7 * SCCutsPre.Vc G d W x := by ring
    have hcancel7 : (d : ℝ) ^ (-((r : ℝ) / 2)) * (1 + (r : ℝ)) ^ 7 ≤ M7 := by
      have hp := hpoly7 r
      have h1 : (d : ℝ) ^ (-((r : ℝ) / 2)) * (d : ℝ) ^ ((1 / 2 : ℝ) * (r : ℝ)) = 1 := by
        rw [← Real.rpow_add hd0, show -((r : ℝ) / 2) + (1 / 2 : ℝ) * (r : ℝ) = 0 by ring,
          Real.rpow_zero]
      calc (d : ℝ) ^ (-((r : ℝ) / 2)) * (1 + (r : ℝ)) ^ 7
          ≤ (d : ℝ) ^ (-((r : ℝ) / 2)) * (M7 * (d : ℝ) ^ ((1 / 2 : ℝ) * (r : ℝ))) :=
            mul_le_mul_of_nonneg_left hp (by positivity)
        _ = M7 * ((d : ℝ) ^ (-((r : ℝ) / 2)) * (d : ℝ) ^ ((1 / 2 : ℝ) * (r : ℝ))) := by ring
        _ = M7 := by rw [h1, mul_one]
    have hfiber : ∑ lf ∈ T.P, ((d : ℝ)⁻¹) ^ lf.length *
          ∑ l ∈ range (L + 1), (spW G d O x (T.lab lf) l - spWAtt G d O x (T.lab lf) l) =
        ∑ z : V, (∑ lf ∈ T.P.filter (fun lf => T.lab lf = z), ((d : ℝ)⁻¹) ^ lf.length) *
          ∑ l ∈ range (L + 1), (spW G d O x z l - spWAtt G d O x z l) := by
      rw [← Finset.sum_fiberwise T.P T.lab]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun lf hlf => ?_
      rw [(Finset.mem_filter.1 hlf).2]
    rw [hfiber]
    calc ∑ z : V, (∑ lf ∈ T.P.filter (fun lf => T.lab lf = z), ((d : ℝ)⁻¹) ^ lf.length) *
            ∑ l ∈ range (L + 1), (spW G d O x z l - spWAtt G d O x z l)
        ≤ ∑ z : V, (((d : ℝ) + 1) * Real.sqrt ((Ccut : ℝ) * (d : ℝ)) * (d : ℝ) ^ (-((r : ℝ) / 2))) *
            ∑ l ∈ range (L + 1), (spW G d O x z l - spWAtt G d O x z l) :=
          Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_right (hA_unif z)
            (Finset.sum_nonneg fun l _ => (spW_sub_spWAtt_le G d O x z l).1)
      _ = (((d : ℝ) + 1) * Real.sqrt ((Ccut : ℝ) * (d : ℝ)) * (d : ℝ) ^ (-((r : ℝ) / 2))) *
            ∑ z : V, ∑ l ∈ range (L + 1), (spW G d O x z l - spWAtt G d O x z l) := by
          rw [← Finset.mul_sum]
      _ ≤ (((d : ℝ) + 1) * Real.sqrt ((Ccut : ℝ) * (d : ℝ)) * (d : ℝ) ^ (-((r : ℝ) / 2))) *
            (Catt * (1 + Cs) ^ 7 * (1 + (r : ℝ)) ^ 7 * SCCutsPre.Vc G d W x) :=
          mul_le_mul_of_nonneg_left hB_loss (by positivity)
      _ = ((d : ℝ) + 1) * Real.sqrt ((Ccut : ℝ) * (d : ℝ)) * Catt * (1 + Cs) ^ 7 *
            ((d : ℝ) ^ (-((r : ℝ) / 2)) * (1 + (r : ℝ)) ^ 7) * SCCutsPre.Vc G d W x := by ring
      _ ≤ K_p2 * SCCutsPre.Vc G d W x := by
          dsimp only [K_p2]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hcancel7 (by positivity)) hvc0
  -- Piece II.3: attenuated pairs
  have hP3 : ∑ lf ∈ T.P, SCGen.wtW (SCPos0.posR G d) (SCCutsPre.route d T lf) *
        ∑ l ∈ range (L + 1), spWAtt G d O x (T.lab lf) l ≤
      K_p3 * SCCutsPre.Vc G d W x := by
    have h1 := att_pairs_le hd hdeg hT L (hsumU x x) (hdiagU x)
    have h2 : SCPos0.posE G d x ≤ C0 * SCCutsPre.Vc G d W x :=
      (hv0_e x).1.trans (mul_le_mul_of_nonneg_left (V0c_le_Vc hW x) (by linarith))
    dsimp only [K_p3]
    calc _ ≤ (Ccut : ℝ) * SCCutsPre.Vc G d W x + 8 * ((Kb : ℝ) + 1) * SCPos0.posE G d x := h1
      _ ≤ (Ccut : ℝ) * SCCutsPre.Vc G d W x +
            8 * ((Kb : ℝ) + 1) * (C0 * SCCutsPre.Vc G d W x) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left h2 (by positivity))
      _ = ((Ccut : ℝ) + 8 * ((Kb : ℝ) + 1) * C0) * SCCutsPre.Vc G d W x := by ring
  dsimp only [C2]
  linarith

end CritFPTAS.SCOverlap
