import CritFPTAS.CA1V2_P15_Base
import CritFPTAS.SCCutsPreN_cut_complete
import CritFPTAS.SCCutsPreN_p8_ext

/-!
# CA-1 v2, P15. Certificates for the actual promoted tree

Adapt ConcreteCA1S2RowsPromotion, Balance, N_promote, N_finish and
N_cutRows to the finite D6 selector. Keep the constants explicit throughout.
The promotion can decrease a positive relative depth by one, so the
balance factor of the forward tree becomes eight before completion.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P15.Certs
open Finset ConcreteD SCLevels SCCutsPre SCTransport SC.Phi ReadoutAsm CA2 AH
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

section
open Finset SCCutsPre SCCutsPre.N.cut_ext_aux SCCutsPre.N.cut_bal_aux SCLevels
variable {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}
    {G : SimpleGraph V} [DecidableRel G.Adj] {x : V} {pre : Option V} {T : Cut V d}
    {pm : V → V → Bool}

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem parent_mem (hT : IsCut G d x pre T) : promPar T pm ⊆ T.S := by
  intro γ hγ
  obtain ⟨δ,hδ,rfl⟩ := mem_image.mp hγ
  obtain ⟨hδ,hn,_⟩ := mem_filter.mp hδ
  exact hT.par_mem _ (mem_union_right _ hδ) hn

theorem prom_stop (hT : IsCut G d x pre T) (hr : [] ∈ (promCut T pm).S) :
    promCut T pm = stopAt T ((promPar T pm).image T.lab) := by
  let A := promPar T pm
  let U := A.image T.lab
  have hn : [] ∉ A := fun h => (mem_filter.mp hr).2 _ h List.nil_prefix
  have ha : A ⊆ T.S := parent_mem hT
  have hA (γ : Wd d) (hγ : γ ∈ T.S) : T.lab γ ∈ U ↔ γ ∈ A := by
    constructor
    · intro h
      obtain ⟨δ,hδ,he⟩ := mem_image.mp h
      exact hT.inj (ha hδ) hγ he ▸ hδ
    · exact mem_image_of_mem _
  have hs (γ : Wd d) : γ ∈ (stopAt T U).S ↔ γ ∈ T.S ∧ ∀ q ∈ A, ¬ q <+: γ := by
    rw [mem_stopAt_S]
    constructor
    · rintro ⟨hγ,h⟩
      exact ⟨hγ,fun q hq hp => h q hp (fun he => hn (he ▸ hq)) (mem_image_of_mem _ hq)⟩
    · rintro ⟨hγ,h⟩
      exact ⟨hγ,fun δ hp _ he => h _ ((hA δ (SCCutsPre.prefix_mem_S hT _ hγ _ hp)).mp he) hp⟩
  have eS : (promCut T pm).S = (stopAt T U).S := by
    ext γ
    exact mem_filter.trans (hs γ).symm
  have hc := stopAt_isCut (U := U) hT
  have eP : (promCut T pm).P = (stopAt T U).P := by
    ext γ
    change γ ∈ T.P.filter (fun γ => ∀ q ∈ A, ¬ q <+: γ) ∪
      A.filter (fun γ => ∀ q ∈ A, q <+: γ → q = γ) ↔ _
    rw [mem_union,mem_filter,mem_filter]
    constructor
    · intro h
      have hsp : γ ∈ T.S ∪ T.P := h.elim (fun g => mem_union_right _ g.1)
        (fun g => mem_union_left _ (ha g.1))
      have hne : γ ≠ [] := by
        rintro rfl
        exact h.elim (fun g => disjoint_left.mp hT.disj hT.root_mem g.1) (fun g => hn g.1)
      have hpar : γ.dropLast ∈ (stopAt T U).S := by
        refine (hs _).mpr ⟨hT.par_mem γ hsp hne,?_⟩
        intro q hq hp
        have hg := hp.trans (SCCutsPre.N.cut_bal_aux.dropLast_prefix γ)
        rcases h with h|h
        · exact h.2 q hq hg
        · have hh := h.2 q hq hg
          have hl := hp.length_le
          rw [hh,List.length_dropLast] at hl
          have := List.length_pos_iff.mpr hne
          omega
      rcases mem_union.mp ((mem_stopAt_SP_iff_of_ne_nil hT hne).mpr ⟨hsp,hpar⟩) with hγ|hγ
      · obtain ⟨hg,hp⟩ := (hs _).mp hγ
        exact (h.elim (fun g => disjoint_left.mp hT.disj hg g.1)
          (fun g => hp γ g.1 (List.prefix_refl _))).elim
      · exact hγ
    · intro h
      obtain ⟨hm,hne,_,hp⟩ := mem_stopAt_P.mp h
      have hpar := ((hs _).mp (hc.par_mem γ (mem_union_right _ h) hne)).2
      have he (q) (hq : q ∈ A) (hg : q <+: γ) : q = γ :=
        Classical.byContradiction fun h' => hpar q hq (SCCutsPre.N.cut_bal_aux.prefix_dropLast_of_ne hg h')
      rcases mem_union.mp hm with hm|hm
      · exact Or.inr ⟨(hA γ hm).mp (hp.resolve_left (disjoint_left.mp hT.disj hm)),he⟩
      · exact Or.inl ⟨hm,fun q hq hg => disjoint_left.mp hT.disj ((he q hq hg) ▸ ha hq) hm⟩
  exact congrArg₂ (fun s p => Cut.mk (d := d) s p T.lab) eS eP

omit [Fintype V] [DecidableEq V] in
theorem parent_mass (hd : 2 ≤ d) (pre : Option V) (T : Cut V d) (pm : V → V → Bool) :
    ∑ γ ∈ promPar T pm, ((d : ℝ)⁻¹) ^ (2 * γ.length) ≤
      (d : ℝ)^2 * leafMass d pre T := by
  classical
  have hf (γ) (hγ : γ ∈ promPar T pm) : ∃ δ ∈ T.P, δ ≠ [] ∧ δ.dropLast = γ := by
    obtain ⟨δ,hδ,rfl⟩ := mem_image.mp hγ
    exact ⟨δ,(mem_filter.mp hδ).1,(mem_filter.mp hδ).2.1,rfl⟩
  choose! f hmem hne he using hf
  have hi : Set.InjOn f ↑(promPar T pm) := fun i h j hj hh =>
    (he i h).symm.trans ((congrArg List.dropLast hh).trans (he j hj))
  have hs : (promPar T pm).image f ⊆ T.P := by
    intro δ hδ
    obtain ⟨γ,hγ,rfl⟩ := mem_image.mp hδ
    exact hmem γ hγ
  have hm : ∑ δ ∈ (promPar T pm).image f, ((d : ℝ)⁻¹) ^ (2 * δ.length) ≤ leafMass d pre T :=
    (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)).trans
      (le_add_of_nonneg_right (sum_nonneg fun _ _ => by positivity))
  apply le_trans _ (mul_le_mul_of_nonneg_left hm (by positivity))
  rw [sum_image hi, mul_sum]
  apply sum_le_sum
  intro γ hγ
  have hl := congrArg List.length (he γ hγ)
  rw [List.length_dropLast] at hl
  have := List.length_pos_iff.mpr (hne γ hγ)
  rw [show 2 * (f γ).length = 2 + 2 * γ.length by omega,pow_add,← mul_assoc,
    inv_pow,inv_pow,mul_inv_cancel₀ (by positivity : (d : ℝ)^2 ≠ 0),one_mul]

end

section
open Finset SCCutsPre SCCutsPre.N.cut_ext_aux SCCutsPre.N.cut_bal_aux SCLevels
variable {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}
    {G : SimpleGraph V} [DecidableRel G.Adj] {x : V} {pre : Option V} {T : Cut V d}

private theorem old_or_new (hT : IsCut G d x pre T) {A : Finset (Wd d)}
    (ha : A ⊆ T.S) {v : Wd d} {k : ℕ}
    (hk : k ∈ relDepths d pre (stopAt T (A.image T.lab)) v) :
    k ∈ relDepths d pre T v ∨ ∃ γ ∈ A, v <+: γ ∧ γ.length - v.length = k := by
  rcases mem_relDepths.mp hk with ⟨γ,⟨hγ,hp⟩,rfl⟩ | ⟨γ,⟨hγ,hp,hm⟩,rfl⟩
  · obtain ⟨h,_,_,hh⟩ := mem_stopAt_P.mp hγ
    rcases mem_union.mp h with h|h
    · obtain ⟨δ,hδ,he⟩ := mem_image.mp (hh.resolve_left (disjoint_left.mp hT.disj h))
      exact Or.inr ⟨γ,hT.inj (ha hδ) h he ▸ hδ,hp,rfl⟩
    · exact Or.inl (mem_relDepths.mpr (Or.inl ⟨γ,⟨h,hp⟩,rfl⟩))
  · rw [stopAt_missing hT hγ] at hm
    exact Or.inl (mem_relDepths.mpr (Or.inr ⟨γ,⟨stopAt_S_sub hγ,hp,hm⟩,rfl⟩))

private theorem old_upper (hd : 1 ≤ d) (hT : IsCut G d x pre T) {A : Finset (Wd d)}
    (ha : A ⊆ T.S) {v : Wd d} {k : ℕ}
    (hk : k ∈ relDepths d pre (stopAt T (A.image T.lab)) v) :
    ∃ j ∈ relDepths d pre T v, k ≤ j := by
  rcases old_or_new hT ha hk with h|⟨γ,hγ,hp,rfl⟩
  · exact ⟨_,h,le_rfl⟩
  rcases exists_leaf_below hd pre T (ha hγ) with ⟨δ,hδ,h⟩|⟨δ,hδ,h,hm⟩
  · exact ⟨_,mem_relDepths.mpr (Or.inl ⟨δ,⟨hδ,hp.trans h⟩,rfl⟩),Nat.sub_le_sub_right h.length_le _⟩
  · exact ⟨_,mem_relDepths.mpr (Or.inr ⟨δ,⟨hδ,hp.trans h,hm⟩,rfl⟩),
      Nat.sub_le_sub_right (h.length_le.trans (Nat.le_succ _)) _⟩

theorem balance_cap (hd : 1 ≤ d) (hT : IsCut G d x pre T) (hb : IsBal d pre 4 T)
    {r : ℕ} (hr : 0 < r) : IsBal d pre 4 (truncCut T r) := by
  intro v hv a ha b h
  have hv' := (mem_filter.mp hv).1
  have hau : a ≤ r - v.length := by
    rcases mem_relDepths.mp ha with ⟨γ,⟨hγ,_⟩,rfl⟩|⟨γ,⟨hγ,_,_⟩,rfl⟩
    · rcases mem_union.mp hγ with hγ|hγ
      · exact Nat.sub_le_sub_right (mem_filter.mp hγ).2 _
      · exact Nat.sub_le_sub_right (mem_filter.mp hγ).2.le _
    · exact Nat.sub_le_sub_right (mem_filter.mp hγ).2 _
  rw [trunc_stop hT hr] at ha h
  let A := T.S.filter (fun γ => γ.length = r)
  have hs : A ⊆ T.S := filter_subset _ _
  rcases old_or_new hT hs h with h|⟨γ,hγ,_,rfl⟩
  · obtain ⟨j,hj,he⟩ := old_upper hd hT hs ha
    exact he.trans (hb v hv' j hj b h)
  · rw [(mem_filter.mp hγ).2]
    omega

theorem balance_prom (hd : 1 ≤ d) (hT : IsCut G d x pre T) (hb : IsBal d pre 4 T)
    {pm : V → V → Bool} (hr : [] ∈ (promCut T pm).S) : IsBal d pre 8 (promCut T pm) := by
  rw [prom_stop hT hr]
  intro v hv a ha b h
  have hs : promPar T pm ⊆ T.S := parent_mem hT
  obtain ⟨j,hj,he⟩ := old_upper hd hT hs ha
  have hf := hb v (stopAt_S_sub hv) j hj
  have h1 := one_le_of_mem_relDepths (stopAt_isCut hT) hv h
  rcases old_or_new hT hs h with h|⟨γ,hγ,hp,hh⟩
  · have := hf b h
    omega
  · obtain ⟨δ,hδ,rfl⟩ := mem_image.mp hγ
    obtain ⟨hδ,hn,_⟩ := mem_filter.mp hδ
    have ht := hf _ (mem_relDepths.mpr (.inl ⟨δ,⟨hδ,
      hp.trans (SCCutsPre.N.cut_bal_aux.dropLast_prefix δ)⟩,rfl⟩))
    rw [List.length_dropLast] at hh
    omega

/-- A new pin can invalidate balance four only if its child was a
real boundary word at least three levels before the cap. This test
uses just the original cut and the cap. -/
def EarlyPins (pre : Option V) (T : Cut V d) (r : ℕ) : Prop :=
  ∀ γ ∈ T.P, 2 ≤ γ.length → γ.length + 3 ≤ r →
    ∀ v ∈ T.S, v <+: γ.dropLast → v.length < γ.dropLast.length →
      ∀ a ∈ relDepths d pre (truncCut T r) v, a ≤ 4 * (γ.dropLast.length - v.length)

theorem balance_of_early (hd : 1 ≤ d) (hT : IsCut G d x pre T) (hb : IsBal d pre 4 T)
    {r : ℕ} (he : EarlyPins pre T r) {pm : V → V → Bool}
    (hroot : [] ∈ (promCut (truncCut T r) pm).S) :
    IsBal d pre 4 (promCut (truncCut T r) pm) := by
  let Y := truncCut T r
  have hr : 0 < r := (mem_filter.mp (mem_filter.mp hroot).1).2
  have hY : IsCut G d x pre Y := by
    unfold Y
    rw [trunc_stop hT hr]
    exact stopAt_isCut hT
  rw [prom_stop hY hroot]
  intro v hv a ha b h
  have hv' : v ∈ Y.S := stopAt_S_sub hv
  have hs : promPar Y pm ⊆ Y.S := parent_mem hY
  obtain ⟨j,hj,hle⟩ := old_upper hd hY hs ha
  rcases old_or_new hY hs h with h'|⟨γ,hγ,hp,hh⟩
  · exact hle.trans (balance_cap hd hT hb hr v hv' j hj b h')
  obtain ⟨δ,hδ,rfl⟩ := mem_image.mp hγ
  have h1 := one_le_of_mem_relDepths (stopAt_isCut hY) hv h
  have hlen := List.length_dropLast (xs := δ)
  by_cases hshort : δ.length + 3 ≤ r
  · have hδ' : δ ∈ T.P := by
      rcases mem_union.mp (mem_filter.mp hδ).1 with hu | hu
      · exact (mem_filter.mp hu).1
      · have := (mem_filter.mp hu).2
        omega
    rw [← hh]
    exact hle.trans (he δ hδ' (by omega) hshort v (mem_filter.mp hv').1 hp (by omega) j hj)
  have hj' : j ≤ r - v.length := by
    rcases mem_relDepths.mp hj with ⟨q,⟨hq,_⟩,rfl⟩|⟨q,⟨hq,_,_⟩,rfl⟩
    · rcases mem_union.mp hq with hq|hq
      · exact Nat.sub_le_sub_right (mem_filter.mp hq).2 _
      · exact Nat.sub_le_sub_right (mem_filter.mp hq).2.le _
    · exact Nat.sub_le_sub_right (mem_filter.mp hq).2 _
  omega

private theorem mass_identity (hd : 2 ≤ d) (hdeg : ∀ u, G.degree u ≤ d+1)
    {a : V} (hxa : G.Adj x a) (hT : IsCut G d x (some a) T) :
    leafMass d (some a) T + (1 - (d : ℝ)⁻¹) *
      (∑ γ ∈ T.S, ((d : ℝ)⁻¹) ^ (2 * γ.length)) = 1 := by
  let f (γ : Wd d) := ((d : ℝ)⁻¹) ^ (2 * γ.length)
  let A := (T.S ∪ T.P).erase []
  have hmap (γ : Wd d) (h : γ ∈ A) : γ.dropLast ∈ T.S :=
    hT.par_mem γ (mem_erase.mp h).2 (mem_erase.mp h).1
  have hsum : ∑ γ ∈ A, f γ =
      ∑ v ∈ T.S, (kidCount d T v : ℝ) * ((d : ℝ)⁻¹) ^ (2 * (v.length+1)) := by
    rw [← sum_fiberwise_of_maps_to hmap]
    refine sum_congr rfl fun v _ => ?_
    let I := univ.filter fun i : Fin (d+1) => v ++ [i] ∈ T.S ∪ T.P
    have hh : A.filter (fun γ => γ.dropLast = v) = I.image (fun i => v ++ [i]) := by
      ext γ
      simp only [A,I,mem_filter,mem_erase,mem_image,mem_univ,true_and]
      constructor
      · rintro ⟨⟨hne,hγ⟩,rfl⟩
        exact ⟨γ.getLast hne,by rwa [List.dropLast_append_getLast hne],
          List.dropLast_append_getLast hne⟩
      · rintro ⟨i,hi,rfl⟩
        exact ⟨⟨by simp,hi⟩,by simp⟩
    rw [hh,sum_image (by intro i _ j _ hij; simpa using hij)]
    simp [f, I, kidCount]
  have htot : ∑ γ ∈ A, f γ + 1 = ∑ γ ∈ T.S, f γ + ∑ γ ∈ T.P, f γ := by
    rw [← sum_union hT.disj]
    simpa only [A,show f [] = 1 by simp [f]] using
      sum_erase_add _ f (mem_union_left T.P hT.root_mem)
  have hk : ∑ γ ∈ A, f γ + (∑ v ∈ T.S, (missing d (some a) T v : ℝ) *
      ((d : ℝ)⁻¹) ^ (2 * (v.length+1))) = (d : ℝ)⁻¹ * ∑ v ∈ T.S, f v := by
    rw [hsum,← sum_add_distrib,mul_sum]
    refine sum_congr rfl fun v hv => ?_
    have hle := SCCutsPre.N.p8_ext_aux.kidCount_le_d hdeg hT hxa hv
    have hne : (d : ℝ) ≠ 0 := by positivity
    simp only [missing,slotCount,reduceCtorEq,and_false,if_false,Nat.cast_sub hle,
      ← add_mul,add_sub_cancel,f,Nat.mul_add,Nat.mul_one,pow_add]
    field_simp
  change (∑ γ ∈ T.P, f γ) + _ + (1 - (d : ℝ)⁻¹) * ∑ γ ∈ T.S, f γ = 1
  linarith only [hk,htot]

/-- Shortening a forward cut loses exactly the contribution of the
deleted interior vertices in the mass identity. -/
theorem mass_mono (hd : 2 ≤ d) (hdeg : ∀ u, G.degree u ≤ d+1) {a : V} (hxa : G.Adj x a)
    {U : Cut V d} (hT : IsCut G d x (some a) T) (hU : IsCut G d x (some a) U)
    (hs : U.S ⊆ T.S) : leafMass d (some a) T ≤ leafMass d (some a) U := by
  have hle := sum_le_sum_of_subset_of_nonneg (f := fun γ => ((d : ℝ)⁻¹) ^ (2 * γ.length))
    hs (fun _ _ _ => by positivity)
  have h0 : 0 ≤ 1 - (d : ℝ)⁻¹ := sub_nonneg.mpr
    (inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ d)))
  linarith only [mass_identity hd hdeg hxa hT,mass_identity hd hdeg hxa hU,
    mul_le_mul_of_nonneg_left hle h0]

end

section
open Finset SCCutsPre SCCutsPre.N.cut_ext_aux SCLevels SCTransport
variable {d : ℕ}

private theorem cap_le (hd : 2 ≤ d) {W : ℝ} {r : ℕ} (h : r ≤ rIdx d W) :
    r ≤ rIdx d (max W (((d : ℝ)⁻¹)^r)) := by
  rcases le_total (((d : ℝ)⁻¹)^r) W with he|he
  · rwa [max_eq_left he]
  rw [max_eq_right he]
  have hw := SCCutsPre.N.cut_ext_aux.inv_pow_rIdx_le hd
    (by positivity : 0 < ((d : ℝ)⁻¹)^r)
  rw [inv_pow,inv_pow,inv_le_inv₀ (by positivity) (by positivity)] at hw
  rw [inv_pow]
  exact (pow_le_pow_iff_right₀ (by exact_mod_cast (by omega : 1 < d) : (1:ℝ) < d)).mp hw

private theorem sub_nil {V : Type} (T : Cut V d) : subCut T [] = T := by
  have h (s : Finset (Wd d)) :
      (s.filter (fun γ => [] <+: γ)).image (fun γ => γ.drop 0) = s := by simp
  exact congrArg₂ (fun s p => Cut.mk (d := d) s p T.lab) (h _) (h _)

section
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {x a : V} {T : Cut V d}

/-- Promote all parents except the root itself. -/
def allParents (x : V) (T : Cut V d) (r : ℕ) :=
  promCut (truncCut T r) (fun _ y => decide (y ≠ x))

private theorem parents_cut (hT : IsCut G d x (some a) T) {r : ℕ} (hr : 0 < r) :
    IsCut G d x (some a) (allParents x T r) := by
  have hY : IsCut G d x (some a) (truncCut T r) := by
    rw [trunc_stop hT hr]
    exact stopAt_isCut hT
  have hroot : [] ∈ (allParents x T r).S := by
    refine mem_filter.mpr ⟨hY.root_mem,?_⟩
    intro q hq hp
    obtain ⟨δ,hδ,rfl⟩ := mem_image.mp hq
    exact (of_decide_eq_true (mem_filter.mp hδ).2.2) ((List.prefix_nil.mp hp) ▸ hY.root_lab)
  unfold allParents at hroot ⊢
  rw [prom_stop hY hroot]
  exact stopAt_isCut hY

theorem initial_le_parents (hd : 2 ≤ d) (hdeg : ∀ u, G.degree u ≤ d+1) (hxa : G.Adj x a)
    (hT : IsCut G d x (some a) T) {r : ℕ} (hr : 0 < r) :
    leafMass d (some a) T ≤ leafMass d (some a) (allParents x T r) :=
  mass_mono hd hdeg hxa hT (parents_cut hT hr)
    ((filter_subset _ _).trans (filter_subset _ _))

/-- The largest squared mass among surviving promotions is attained
by a single table. The cap and the booked tree determine that table. -/
theorem promoted_le_parents (hd : 2 ≤ d) (hdeg : ∀ u, G.degree u ≤ d+1) (hxa : G.Adj x a)
    (hT : IsCut G d x (some a) T) {r : ℕ} {pm : V → V → Bool}
    (hroot : [] ∈ (promCut (truncCut T r) pm).S) :
    leafMass d (some a) (promCut (truncCut T r) pm) ≤
      leafMass d (some a) (allParents x T r) := by
  let Y := truncCut T r
  have hr : 0 < r := (mem_filter.mp (mem_filter.mp hroot).1).2
  have hY : IsCut G d x (some a) Y := by
    unfold Y
    rw [trunc_stop hT hr]
    exact stopAt_isCut hT
  have hP : IsCut G d x (some a) (promCut Y pm) := by
    rw [prom_stop hY hroot]
    exact stopAt_isCut hY
  apply mass_mono hd hdeg hxa hP (parents_cut hT hr)
  intro γ hγ
  obtain ⟨hγ,hq⟩ := mem_filter.mp hγ
  refine mem_filter.mpr ⟨hγ,fun q hpar hp => hq q ?_ hp⟩
  have hne : Y.lab q ≠ x := by
    intro he
    have hq0 := hY.inj (parent_mem hY hpar) hY.root_mem (he.trans hY.root_lab.symm)
    exact (mem_filter.mp hroot).2 q hpar (List.prefix_nil.mpr hq0)
  obtain ⟨δ,hδ,rfl⟩ := mem_image.mp hpar
  obtain ⟨hδ,hn,_⟩ := mem_filter.mp hδ
  exact mem_image.mpr ⟨δ,mem_filter.mpr ⟨hδ,hn,decide_eq_true hne⟩,rfl⟩

theorem uniform_forward (hd : 2 ≤ d) (hdeg : ∀ u, G.degree u ≤ d+1) (hxa : G.Adj x a)
    (hT : IsCut G d x (some a) T) (hb : IsBal d (some a) 4 T)
    {r : ℕ} {b : ℝ} (h : 0 < r → EarlyPins (some a) T r ∧
      leafMass d (some a) (allParents x T r) ≤ b) (pm : V → V → Bool) :
    [] ∈ (treeP T [] pm r).S → IsBal d (some a) 4 (treeP T [] pm r) ∧
      leafMass d (some a) (treeP T [] pm r) ≤ b := by
  unfold treeP treeU
  rw [sub_nil]
  intro hr
  obtain ⟨he,hm⟩ := h (mem_filter.mp (mem_filter.mp hr).1).2
  exact ⟨balance_of_early (by omega) hT hb he hr,
    (promoted_le_parents hd hdeg hxa hT hr).trans hm⟩

end

/-- The same estimate for every promotion table. No condition on the spin. -/
private theorem promoted (hd : 2 ≤ d) (C : ℕ) :
    ∀ (V: Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d)
    (x a : V), P.GS.Adj x a → ∀ W : ℝ, V0c P.GS d x ≤ W → W ≤ 1 →
    ∀ T : Cut V d, IsAdmCut P.GS d P.GS 4 C x (some a) (rIdx d W) W T →
    ∀ (r : ℕ), r ≤ rIdx d W → ∀ (pm : V → V → Bool),
      let R := SCLevels.treeP T [] pm r
      let v := max W (((d : ℝ)⁻¹) ^ r)
      [] ∈ R.S → IsAdmCut P.GS d P.GS 8 ((1 + d^2) * (C + 2)) x (some a) (rIdx d v) v R ∧
        IsShortening d R T ∧ DepthLe d (some a) R (rIdx d v) := by
  let D := (1 + d^2) * (C + 2)
  have hd1 : 1 ≤ d := by omega
  intro V _ _ P x a _ W _ _ T ht r hr pm R v hroot
  let Y := truncCut T r
  have he : R = promCut Y pm := by unfold R treeP treeU; rw [sub_nil]
  rw [he] at hroot ⊢
  have hy0 : [] ∈ Y.S := (mem_filter.mp hroot).1
  have hr0 : 0 < r := (mem_filter.mp hy0).2
  have hY : IsCut P.GS d x (some a) Y := by
    unfold Y
    rw [trunc_stop ht.cut hr0]
    exact stopAt_isCut ht.cut
  have hZ : IsCut P.GS d x (some a) (promCut Y pm) := by
    rw [prom_stop hY hroot]
    exact stopAt_isCut hY
  have hs : IsShortening d (promCut Y pm) T := by
    rw [prom_stop hY hroot]
    refine ⟨stopAt_S_sub.trans (filter_subset _ _),stopAt_P_sub.trans ?_,fun _ _ => rfl⟩
    unfold Y
    rw [trunc_stop ht.cut hr0]
    exact stopAt_SP_sub
  have hdepth : DepthLe d (some a) (promCut Y pm) (rIdx d v) := by
    have hdep : DepthLe d (some a) Y r := by
      constructor
      · intro γ hγ
        rcases mem_union.mp hγ with h|h
        · exact (mem_filter.mp h).2
        · exact (mem_filter.mp h).2.le
      · intro γ hγ _
        exact (mem_filter.mp hγ).2
    rw [prom_stop hY hroot]
    exact SCCutsPre.N.cut_ext_aux.depthLe_mono (stopAt_depthLe hd1 hY hdep)
      (cap_le hd hr)
  refine ⟨⟨hZ,SCCutsPre.N.cut_ext_aux.isGeod_of_shortening hs ht.geod,
    balance_prom hd1 hY (balance_cap hd1 ht.cut ht.bal hr0) hroot,
    SCCutsPre.depthLe_mono hdepth (Nat.le_add_right _ _),?_⟩,hs,hdepth⟩
  · have hmass : leafMass d (some a) Y ≤ ((C : ℝ)+2) * v := by
      rw [add_mul]
      exact (trunc_mass hd P.GS_degree_le ht.cut hr0).trans (add_le_add
        (ht.mass.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (Nat.cast_nonneg C)))
        (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)))
    rw [prom_stop hY hroot]
    apply (stop_mass hY (parent_mem hY)).trans
    apply (add_le_add le_rfl (parent_mass hd (some a) Y pm)).trans
    change _ ≤ (D : ℝ) * v
    unfold D
    push_cast
    rw [← one_add_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left hmass (by positivity)

end

section
open Finset SCCutsPre SCCutsPre.N.cut_complete_aux SCTransport

variable {d : ℕ}

def markC (hd : 2 ≤ d) := 2 * ((SCCutsPre.p1 hd).choose + 3)
def promC (hd : 2 ≤ d) := (1 + d^2) * (markC hd + 2)
def finishC (hd : 2 ≤ d) (C : ℕ) := C + (SCCutsPre.p1 hd).choose + 1
def finishK (hd : 2 ≤ d) (C : ℕ) := 2 * finishC hd C + 8

/-- Parameters covering all D6 cuts independently of the cap and spin. -/
def certRows (hd : 2 ≤ d) (cp : ℕ) : RowCst :=
  { D0.rawRows hd cp with Cadm := markC hd, C₂ := finishC hd (promC hd), K₂ := finishK hd (promC hd) }

private theorem finish (hd : 2 ≤ d) (X : Instc d) (C : ℕ)
    (x a : X.V) (hxa : X.P.GS.Adj x a) (v : ℝ) (hv : V0c X.P.GS d x ≤ v) (hv1 : v ≤ 1)
    (T : Cut X.V d) (hshort : IsShortening d T (D6.forward X a x))
    (hT : IsAdmCut X.P.GS d X.P.GS 8 C x (some a) (rIdx d v) v T) :
    ∃ Tc : Cut X.V d, IsAdmCut X.P.GS d X.P.GS (finishK hd C) (finishC hd C)
        x none (rIdx d v) v Tc ∧ CutEq d (fwdPart d Tc a) T := by
  let P := X.P
  let U := D6.original X x
  have ho := (D6.original_spec X hd x).1
  have h0 : IsCut P.GS d x none U := ho.cut
  have hxa' : P.GS.Adj (U.lab []) a := h0.root_lab.symm ▸ hxa
  obtain ⟨i, hi, he⟩ : ∃ i : Fin (d + 1), [i] ∈ U.S ∪ U.P ∧ U.lab [i] = a := by
    rcases h0.complete [] h0.root_mem a hxa' with ⟨hne, -⟩ | ⟨-, hnone⟩ | ⟨i, hi, he⟩
    · exact absurd rfl hne
    · cases hnone
    · exact ⟨i, by simpa using hi, by simpa using he⟩
  have h : Setup P.GS x a U T i := ⟨h0,hT.cut,hshort,hi,he⟩
  let n := rIdx d v
  let D := finishC hd C
  let R := SCCutsPre.N.cut_complete_aux.compl U T i n
  have hpos := (V0c_pos hd X.V P.GS P.GS_degree_le x).trans_le hv
  have hdep : DepthLe d none R (n + D) :=
    h.depthLe n (by unfold D finishC; omega) (by unfold D finishC; omega) hT.depth
  have hmass : leafMass d none R ≤ (D : ℝ) * v := by
    apply (h.leafMass_le n hd P.GS_degree_le).trans
    have hm : leafMass d none U ≤ ((SCCutsPre.p1 hd).choose : ℝ) * v :=
      ho.mass.trans (mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg _))
    apply (add_le_add (add_le_add hT.mass hm) (inv_pow_rIdx_le hd hpos)).trans
    unfold D finishC
    push_cast
    exact le_of_eq (by ring)
  refine ⟨R, ⟨h.isCut n, isGeod_of_shortening (h.shortening n) ho.geod, ?_, hdep, hmass⟩,
    h.cutEq n⟩
  intro b hb r hr s hs
  unfold finishK
  by_cases hb0 : b = []
  · subst b
    have hl := root_bal hd (h.isCut n).root_mem (h.isCut n).disj hdep hmass
      (SCCutsPre.N.rIdx_upper hd hpos hv1) r hr s hs
    exact hl.trans (Nat.mul_le_mul_right _ (by unfold D; omega))
  · simp only [R, SCCutsPre.N.cut_complete_aux.compl, mem_union, mem_filter] at hb
    rcases hb with hbf | ⟨hbu, hbi, hbl⟩
    · rw [h.relDepths_f_sub n hbf hb0] at hr hs
      exact (hT.bal b hbf r hr s hs).trans (Nat.mul_le_mul_right _ (by omega))
    · obtain ⟨hrD, r', hr', -, hrle⟩ := h.relDepths_br_cases n (by omega) hbu hbi hbl hr
      obtain ⟨-, s', hs', hse, -⟩ := h.relDepths_br_cases n (by omega) hbu hbi hbl hs
      have h4 : r ≤ 4 * s := by
        rcases hse with rfl | hD
        · exact hrle.trans (ho.bal b hbu r' hr' _ hs')
        · omega
      exact h4.trans (Nat.mul_le_mul_right _ (by omega))

end

variable {d : ℕ} (hd : 2 ≤ d) (x : Instc d)

/-- Apply the completion theorem at the original P1 price. Only the
forward part has to be checked after promotion. The geodesic, depth
and shortening clauses hold for every status table. -/
theorem original_complete (u a : x.V) (hadj : x.P.GS.Adj a u)
    (W : ℝ) (hlo : V0c x.P.GS d u ≤ W) (hhi : W ≤ 1)
    (T : Cut x.V d) (hT : IsAdmCut x.P.GS d x.P.GS 4 (SCCutsPre.p1 hd).choose u
      (some a) (rIdx d W) W T)
    (hsub : IsShortening d T (D6.forward x a u))
    (r : ℕ) (hr : r ≤ rIdx d W) (pm : x.V → x.V → Bool) :
    let C := (SCCutsPre.p1 hd).choose
    let U := treeP T [] pm r
    let v := max W (((d : ℝ)⁻¹) ^ r)
    [] ∈ U.S → IsBal d (some a) 4 U → leafMass d (some a) U ≤ (C : ℝ) * v →
    ∃ Tc : Cut x.V d,
      IsAdmCut x.P.GS d x.P.GS (SCCutsPre.cut_complete hd C).choose
        (SCCutsPre.cut_complete hd C).choose_spec.choose u none (rIdx d v) v Tc ∧
      CutEq d (fwdPart d Tc a) U := by
  intro C U v hroot hbal hmass
  obtain ⟨hu,hs,hdepth⟩ := promoted hd C x.V x.P u a hadj.symm W hlo hhi T hT r hr pm hroot
  have hU : IsAdmCut x.P.GS d x.P.GS 4 C u (some a) (rIdx d v) v U :=
    ⟨hu.cut,hu.geod,hbal,SCCutsPre.depthLe_mono hdepth (Nat.le_add_right _ _),hmass⟩
  have h0 := (D6.original_spec x hd u).1
  have hv : V0c x.P.GS d u ≤ v := hlo.trans (le_max_left _ _)
  have hv1 : v ≤ 1 := max_le hhi (pow_le_one₀ (by positivity)
    (inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ d))))
  have hpos := SCCutsPre.V0c_pos hd x.V x.P.GS x.P.GS_degree_le u
  have hidx : rIdx d v ≤ D6.originalDepth x u :=
    Nat.ceil_mono (Real.logb_le_logb_of_le (by exact_mod_cast (by omega : 1 < d) : (1:ℝ) < d)
      (one_div_pos.mpr (hpos.trans_le hv)) (one_div_le_one_div_of_le hpos hv))
  have hbound : leafMass d none (D6.original x u) ≤ (C : ℝ) *
      (V0c x.P.GS d u + ((d : ℝ)⁻¹) ^ (D6.originalDepth x u + C)) :=
    h0.mass.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity))
      (Nat.cast_nonneg C))
  obtain ⟨Tc,hc,he,_⟩ := (SCCutsPre.cut_complete hd C).choose_spec.choose_spec
    x.V x.P.GS x.P.GS_degree_le u a hadj.symm _ _ h0.cut h0.geod h0.bal h0.depth
    hbound v hv hv1 (hidx.trans (Nat.le_add_right _ _)) U (shorter hs hsub) hU
  exact ⟨Tc,hc,he⟩

theorem initial (ht : 1 ≤ x.t) (w : Word d x.t) (hw : (x.P.bareRun w).isSome)
    (L : Plan d) (s : D6.Status x) (i : D6.Index d x.t)
    (hi : i ∈ rowsL (D6.auxiliary x w L s)) :
    RowOK x.P.GS d (bbOf x.P w) x.t 4 (markC hd) 3 1
      (D6.auxiliary x w L s).F i ∧
    (let F := (D6.auxiliary x w L s).F
     IsShortening d (F.T i) (D6.forward x (bbOf x.P w (F.pos i)) (F.x i))) := by
  classical
  let rp := D6.auxiliary x w L s
  have hn : D6.weight x w i (D6.book x w i) ≠ 1 := of_decide_eq_false (mem_filter.mp hi).2
  obtain ⟨a,u,ha,hu,hj⟩ := chosen_slot x w i hn
  obtain ⟨hadj,hfw⟩ := chosen_adj x ht w hw a u hu hj
  have hpos : rp.F.pos i = a.1 := by
    change ((D6.book x w i).map Prod.fst).getD i.st = _
    rw [ha]
    rfl
  have hwu : V0c x.P.GS d u ≤ rp.F.W i ∧ rp.F.W i ≤ 1 := by
    have h1 : V0c x.P.GS d u ≤ 1 := min_le_left _ _
    change V0c x.P.GS d u ≤ D6.weight x w i (D6.book x w i) ∧
      D6.weight x w i (D6.book x w i) ≤ 1
    rw [ha]
    cases i with
    | inr q =>
      simp only [D6.weight,hu]
      exact ⟨le_rfl,h1⟩
    | inl p =>
      simp only [D6.weight,hu]
      exact ⟨le_min h1 (le_add_of_nonneg_right (D6.markSum_nonneg ..)),min_le_left _ _⟩
  have hadm : IsAdmCut x.P.GS d x.P.GS 4 (markC hd) u
      (some (D6.vertex x w a.1)) (rp.F.R i) (rp.F.W i) (rp.F.T i) ∧
      IsShortening d (rp.F.T i) (D6.forward x (D6.vertex x w a.1) u) := by
    change IsAdmCut _ _ _ _ _ _ _ (rIdx d (D6.weight x w i (D6.book x w i)))
      (D6.weight x w i (D6.book x w i)) (D6.cut x w i (D6.book x w i)) ∧
      IsShortening d (D6.cut x w i (D6.book x w i)) (D6.forward x (D6.vertex x w a.1) u)
    have he := hpos.symm.trans (book_pos x w s L i hi)
    rw [ha] at hn ⊢
    cases i with
    | inr q =>
      simp only [D6.cut,if_neg hn]
      simp only [D6.weight,hu,D6.tree]
      have hf := forward hd x _ u hadj
      have hC : (SCCutsPre.p1 hd).choose ≤ markC hd := by unfold markC; omega
      refine ⟨⟨hf.cut,hf.geod,hf.bal,
        SCCutsPre.N.cut_ext_aux.depthLe_mono hf.depth (Nat.add_le_add_left hC _),
        hf.mass.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hC)
          (V0c_nonneg x.P.GS hd x.P.GS_degree_le _))⟩,
        Subset.rfl,subset_union_right,fun _ _ => rfl⟩
    | inl p =>
      have hw' : D6.weight x w (.inl p) (some a) < 1 := by
        apply lt_of_le_of_ne _ hn
        simp only [D6.weight,hu]
        exact min_le_left _ _
      obtain ⟨hc,hs⟩ := marked_cut hd x w p a u hu hadj hw'
      simp only [D6.tree,hu] at hs
      exact ⟨hc,hs⟩
  obtain ⟨hadm,hshort⟩ := hadm
  have hx : rp.F.x i = u := hadm.cut.root_lab
  constructor
  swap
  · change IsShortening d (rp.F.T i) (D6.forward x (bbOf x.P w (rp.F.pos i)) (rp.F.x i))
    rw [← D6.vertex_eq x w hw,hpos,hx]
    exact hshort
  change RowOK _ _ _ _ _ _ _ _ rp.F i
  rw [← D6.vertex_eq x w hw]
  refine ⟨hpos.le.trans hj, ?_, ?_, ?_, hwu.2, ?_, hadm.cut.root_mem, Nat.zero_le _⟩
  · rw [hx,hpos]; exact hadj
  · rw [hx,hpos]; exact hfw
  · rw [hx]; exact hwu.1
  · rw [hx,hpos]; exact hadm
theorem rep_ok (ht : 1 ≤ x.t) (w : Word d x.t) (hw : (x.P.bareRun w).isSome)
    (L : Plan d) (s : D6.Status x) (cp : ℕ)
    (hp : LayerPrice hd x w)
    :
    RepOK (P := x.P) (certRows hd cp) w (D6.auxiliary x w L s) := by
  classical
  let rp := D6.auxiliary x w L s
  have hprice (η : ℝ) (hη : 0 < η) (n o : ℕ) (S : Finset (D6.Index d x.t))
      (hS : S ⊆ layer d x.t n o) :
      ∑ i ∈ S, rp.F.W i ≤ D0.coeff3 hd η * Real.exp (η * n) *
        D0.rowPath hd x.V x.P.GS (SCLevels.bbList (bbOf x.P w) x.t) := by
    refine le_trans (sum_le_sum_of_subset_of_nonneg hS
      (fun i _ _ => weight_nn hd x w i (D6.book x w i))) ?_
    exact le_trans (le_of_eq (sum_congr rfl fun i _ => D6.book_weight x w i)) (hp η hη n o)
  dsimp only [RepOK,certRows,D0.rawRows]
  refine ⟨fun i hi => (initial hd x ht w hw L s i hi).1, fun _ _ => rfl, multiplicity x w s L, ?_, ?_, ?_⟩
  · intro η hη n o
    apply hprice η hη n o
    intro i hi
    obtain ⟨hi,hh⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨(mem_filter.mp hi).1,hh⟩
  · intro η hη n o
    let S := (rowsV d x.t 1 (D0.roles d)).filter (fun i =>
      rp.stat i = true ∧ i.len = n ∧ i.off = o)
    have hS : S ⊆ layer d x.t n o := by
      intro i hi
      obtain ⟨hi,_,hh⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨hi,hh⟩
    apply le_trans _ (hprice η hη n o S hS)
    change (S.card : ℝ) ≤ _
    rw [← mul_one (S.card : ℝ),← nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun i hi => le_of_eq
      (of_decide_eq_true (show decide (D6.weight x w i (D6.book x w i) = 1) = true from
        (mem_filter.mp hi).2.1)).symm

  · intro i hi hroot
    let F := rp.F
    let cm := (certRows hd cp).Cm
    let r := Geo3.rhoN4 x.P.GS (bbOf x.P w) (F.R i) cm cp x.t (F.pos i)
    let v := vAct x.P.GS (bbOf x.P w) x.t cm cp F i
    obtain ⟨h,hs⟩ := initial hd x ht w hw L s i hi
    have hr : r ≤ rIdx d (F.W i) := Probe3LEVELS.rhoCap_le _ _ _
    obtain ⟨ha,hb,_⟩ := promoted hd (markC hd) x.V x.P (F.x i)
      (bbOf x.P w (F.pos i)) h.adj.symm (F.W i) h.wlo h.whi (F.T i) h.adm r hr (F.pm i) hroot
    have hv : v ≤ 1 := by
      have hd1 : 1 ≤ (d : ℝ) := by exact_mod_cast (by omega : 1 ≤ d)
      exact max_le h.whi (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hd1))
    exact finish hd x (promC hd) (F.x i) _ h.adj.symm v (h.wlo.trans (le_max_left _ _))
      hv _ (shorter hb hs) ha

end CritFPTAS.CA1V2J.P15.Certs
end
