import CritFPTAS.CA1V2_P15_Base

/-!
# CA-1 v2, P15. Early truncations survive late marks

Each new balancing cap is witnessed by an old terminal or a late mark.
-/
noncomputable section
namespace CritFPTAS.CA1V2J.P15
open SCCutsPre SCCutsPre.N.cut_ext_aux SCCutsPre.N.cut_bal_aux SCLevels Finset
variable {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}
    {G : SimpleGraph V} [DecidableRel G.Adj] {x : V} {pre : Option V} {T : Cut V d}

private theorem old_depth (hd : 1 ≤ d) (hc : IsCut G d x pre T) (hb : IsBal d pre 4 T)
    {v γ : Wd d} (hp : v <+: γ) (hγ : γ ∈ T.S)
    {k : ℕ} (hk : k ∈ relDepths d pre T v) : γ.length < v.length + 4*k := by
  have hv := SCCutsPre.prefix_mem_S hc _ hγ _ hp
  rcases exists_leaf_below hd pre T hγ with ⟨δ,hδ,h⟩|⟨δ,hδ,h,hm⟩
  · have := hb v hv _ (mem_relDepths.mpr (Or.inl ⟨δ,⟨hδ,hp.trans h⟩,rfl⟩)) k hk
    have hne : γ ≠ δ := by rintro rfl; exact disjoint_left.mp hc.disj hγ hδ
    have hl : γ.length ≠ δ.length := fun he => hne (h.eq_of_length he)
    have := h.length_le
    omega
  · have := hb v hv _ (mem_relDepths.mpr (Or.inr ⟨δ,⟨hδ,hp.trans h,hm⟩,rfl⟩)) k hk
    have := h.length_le
    omega

private theorem early_kept (hd : 1 ≤ d) (hc : IsCut G d x pre T) (hb : IsBal d pre 4 T)
    {U : Finset V} {j R : ℕ} (hj : 0 < j) (hr : j ≤ R)
    (hu : ∀ γ ∈ T.S, γ.length < j → T.lab γ ∉ U)
    {γ : Wd d} (hγ : γ ∈ T.S) (hl : γ.length < j) :
    Kept d pre (truncCut (stopAt T U) R) γ := by
  intro v hv hp
  have hm := rho_mem (pre := pre) hd hv
  generalize rho d pre (truncCut (stopAt T U) R) v = k at hm ⊢
  rcases mem_relDepths.mp hm with ⟨δ,⟨hδ,hp'⟩,rfl⟩|⟨δ,⟨hδ,hp',hmiss⟩,rfl⟩
  · by_cases h : δ.length < j
    · apply old_depth hd hc hb hp hγ
      refine mem_relDepths.mpr (Or.inl ⟨δ,⟨?_,hp'⟩,rfl⟩)
      rcases mem_union.mp hδ with hδ|hδ
      · obtain ⟨ha,_,_,ha'⟩ := mem_stopAt_P.mp (mem_filter.mp hδ).1
        rcases mem_union.mp ha with hs|hq
        · exact ha'.resolve_right (hu δ hs h)
        · exact hq
      · have := (mem_filter.mp hδ).2
        omega
    · omega
  · rw [trunc_stop (stopAt_isCut hc) (hj.trans_le hr)] at hδ hmiss
    rw [stopAt_missing (stopAt_isCut hc) hδ,stopAt_missing hc (stopAt_S_sub hδ)] at hmiss
    exact old_depth hd hc hb hp hγ (mem_relDepths.mpr
      (Or.inr ⟨δ,⟨stopAt_S_sub (stopAt_S_sub hδ),hp',hmiss⟩,rfl⟩))

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private theorem pin_iff (hc : IsCut G d x pre T) (j : ℕ) (γ : Wd d) :
    γ ∈ (truncCut T j).P ↔ γ ∈ T.S ∪ T.P ∧ γ.length ≤ j ∧ γ ∉ (truncCut T j).S := by
  simp only [truncCut,mem_union,mem_filter,not_and]
  constructor
  · rintro (⟨h,h'⟩|⟨h,h'⟩)
    · exact ⟨Or.inr h,h',fun hs => (disjoint_left.mp hc.disj hs h).elim⟩
    · exact ⟨Or.inl h,h'.le,fun _ => h'.not_lt⟩
  · rintro ⟨h|h,h',hm⟩
    · exact Or.inr ⟨h,le_antisymm h' (le_of_not_gt (hm h))⟩
    · exact Or.inl ⟨h,h'⟩

theorem early_cut (hd : 1 ≤ d) (hc : IsCut G d x pre T) (hb : IsBal d pre 4 T)
    {U : Finset V} {j R : ℕ} (hj : 0 < j) (hr : j ≤ R)
    (hu : ∀ γ ∈ T.S, γ.length < j → T.lab γ ∉ U) :
    truncCut (balCut d pre (truncCut (stopAt T U) R)) j = truncCut T j := by
  let Y := stopAt T U
  let Z := truncCut Y R
  let B := balCut d pre Z
  have ez : Z = _ := trunc_stop (T := Y) (stopAt_isCut hc) (hj.trans_le hr)
  have hZ : IsCut G d x pre Z := by rw [ez]; exact stopAt_isCut (stopAt_isCut hc)
  have hs (γ : Wd d) (hγ : γ ∈ T.S) (hl : γ.length < j) : γ ∈ Y.S :=
    mem_stopAt_S.mpr ⟨hγ,fun δ hp _ =>
      hu δ (SCCutsPre.prefix_mem_S hc _ hγ _ hp) (hp.length_le.trans_lt hl)⟩
  have hk {γ : Wd d} := early_kept hd hc hb hj hr hu (γ := γ)
  have hS : (truncCut B j).S = (truncCut T j).S := by
    ext γ
    rw [show γ ∈ (truncCut B j).S ↔ γ ∈ B.S ∧ γ.length < j from mem_filter,
      mem_balCut_S,show γ ∈ (truncCut T j).S ↔ γ ∈ T.S ∧ γ.length < j from mem_filter]
    exact ⟨fun h => ⟨stopAt_S_sub (mem_filter.mp h.1.1).1,h.2⟩, fun h =>
      ⟨⟨mem_filter.mpr ⟨hs γ h.1 h.2,h.2.trans_le hr⟩,hk h.1 h.2⟩,h.2⟩⟩
  have hP : (truncCut B j).P = (truncCut T j).P := by
    ext γ
    rw [pin_iff (balCut_isCut hd hZ),pin_iff hc,hS]
    constructor
    · rintro ⟨h,hl,hn⟩
      have hm : γ ∈ Z.S ∪ Z.P := balCut_SP_sub h
      rw [ez] at hm
      have hy : γ ∈ Y.S ∪ Y.P :=
        (mem_union.mp hm).elim (fun h => mem_union_left _ (stopAt_S_sub h)) (fun h => stopAt_P_sub h)
      exact ⟨(mem_union.mp hy).elim (fun h => mem_union_left _ (stopAt_S_sub h))
        (fun h => stopAt_P_sub h),hl,hn⟩
    · rintro ⟨h,hl,hn⟩
      have hne : γ ≠ [] := by rintro rfl; exact hn (mem_filter.mpr ⟨hc.root_mem,hj⟩)
      have hm := hc.par_mem _ h hne
      have hl' : γ.dropLast.length < j := by rw [List.length_dropLast]; omega
      have hY : γ ∈ Y.S ∪ Y.P := (mem_stopAt_SP_iff_of_ne_nil hc hne).mpr ⟨h,hs _ hm hl'⟩
      refine ⟨(mem_balCut_SP_iff_of_kept_dropLast (hk hm hl')).mpr ?_,hl,hn⟩
      have hpar : γ.dropLast ∈ Z.S := mem_filter.mpr ⟨hs _ hm hl',hl'.trans_le hr⟩
      change γ ∈ Z.S ∪ Z.P
      rw [ez] at hpar ⊢
      exact (mem_stopAt_SP_iff_of_ne_nil (stopAt_isCut hc) hne).mpr ⟨hY,hpar⟩
  exact congrArg₂ (fun s p => Cut.mk (d := d) s p T.lab) hS hP

end CritFPTAS.CA1V2J.P15
end
