import CritFPTAS.CA1V2_P16K3_LinkCode

/-! The issuing pivots of an isolated block are distinct sites in its footprint.
This proof allows empty-permanent replays even if the path has permanent sites. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.LinkForm
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words D4 P21 P12 P16 altAgy altAgy.W2
set_option maxHeartbeats 480000
set_option maxRecDepth 4096
variable {d : ℕ}

theorem free_pivot_mem (hd : 2 ≤ d) {L : Plan d} {p : Par} {x : Instc d}
    (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g) {idx : P21.Path.Index d x.t} {I : Part d x.t}
    (hF : FreeIso L p x idx I) (k : Fin x.t) (hk : k.val ∈ I.recd.base.strPiv) :
    k.castSucc ∈ Fibre.footprint L [I] := by
  obtain ⟨B, v, ha, _, _, _, _, _, hw, ht, hs, hp, _, _, _, _, ho⟩ :=
    free_one_part hd hr hg hF
  let a := P21.Path.replayAt L p x ∅ idx
  have hinv : SC.Phi.Inv L.block.g a.work :=
    (P23.sentinel_valid L p x (n := rounds L p x ∅) hr hg ha).1
  have hb (u : WWord d) (hu : u ∈ B.stretch ++ [v]) :
      u.s ≤ P12.pivot u ∧ P12.pivot u ≤ u.e := by
    have hmem : u ∈ SC.Phi.words a.work := hw.symm ▸ hu
    have he : u.s ≤ u.e := hinv.lohi _ (SC.Phi.N.lemmaN_mem_words.mp hmem)
    have h := (hinv.pos u hmem).2
    unfold WWord.StPos at h
    unfold P12.pivot
    cases eq : u.st <;> simp [eq, WSt.cdPiv] at h ⊢ <;> first | exact h | exact he
  have hsite : k.castSucc ∈ Fibre.sites L I := by
    refine sites_mem_of_supp (L := L) (I := I) k.isLt.le
      (mem_union_left _ (mem_union_left _ ?_))
    rw [hp] at hk
    refine mem_pad_of_Icc (f := I.recd.base.first) (l := I.recd.base.last) (m := k.val)
      (show 1 ≤ L.block.g by omega) ?_ ?_
    · rw [IRec.first, hs]
      cases hu : B.stretch with
      | nil => simp [hu] at hk
      | cons u us =>
        have hu' := (hb u (by simp [hu])).1
        change u.s ≤ k.val
        rw [hu, List.map_cons] at hk ho
        rcases List.mem_cons.mp hk with he | hm
        · exact hu'.trans_eq he.symm
        · exact hu'.trans ((List.pairwise_cons.mp ho).1 _ (List.mem_append_left _ hm)).le
    · rw [IRec.last, ht]
      exact ((List.pairwise_append.mp ho).2.2 _ hk _ List.mem_cons_self).le.trans
        (hb v (by simp)).2
  exact footprint_subset_of_mem List.mem_cons_self hsite

section
variable (hd : 2 ≤ d) (L : Plan d) (p : Par) (x : Instc d)
  (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g) (w : Word d x.t)
  (z : P12.Profile d) (j : Fin x.t)
  (S : Finset (P21.Path.Index d x.t × Part d x.t))
  (hS : ∀ y ∈ S, FreeIso L p x y.1 y.2 ∧ [y.2] ∈ D4.decorate L p x w [y.2.hist] ∧
    isOptPart L p x y.2 ∧ NoShort y.2 ∧ P12.FitsProfile y.2 z ∧ y.2.recd.base.tmark = j.val)
  (hne : S.Nonempty)
include hd hr hg hS hne

theorem issue_sites :
    Function.Injective (fun i => (issue z j i).castSucc) ∧
      ∀ y ∈ S, ∀ i, (issue z j i).castSucc ∈ Fibre.footprint L [y.2] := by
  have hs (y : P21.Path.Index d x.t × Part d x.t) (hy : y ∈ S) :
      StrictMono (fun i => (issue z j i).castSucc) ∧
        ∀ i, (issue z j i).castSucc ∈ Fibre.footprint L [y.2] := by
    obtain ⟨hF, hdec, hopt, hns, hfit, htm⟩ := hS y hy
    obtain ⟨_, _, _, hp, _, front, qb, hrows⟩ :=
      part_structure hd L p x hr hg w hF.1 hF.2.1 hdec hopt hns
    have hk := hrows.issue_val hfit hp htm
    constructor
    · intro i i' hi
      change (issue z j i).val < (issue z j i').val
      rw [hk i, hk i']
      exact List.pairwise_iff_getElem.mp (List.pairwise_append.mp hp).1 i.val i'.val
        (by rw [← hrows.length, hrows.length_eq hfit]; exact i.isLt)
        (by rw [← hrows.length, hrows.length_eq hfit]; exact i'.isLt) hi
    · intro i
      exact free_pivot_mem hd hr hg hF (issue z j i) (by rw [hk i]; exact List.getElem_mem _)
  obtain ⟨y, hy⟩ := hne
  exact ⟨(hs y hy).1.injective, fun y hy => (hs y hy).2⟩

theorem issue_sites' :
    Function.Injective (fun i => (Sum.inl (issue z j i).castSucc : Site' x)) ∧
      ∀ y ∈ S, ∀ i, Sum.inl (issue z j i).castSucc ∈ footprint' L x [y.2] := by
  obtain ⟨hinj, hmem⟩ := issue_sites hd L p x hr hg w z j S hS hne
  refine ⟨fun _ _ he => hinj (Sum.inl.inj he), ?_⟩
  intro y hy i
  rw [footprint'_eq_union]
  exact mem_union_left _ (mem_image_of_mem Sum.inl (hmem y hy i))

end

end CritFPTAS.CA1V2J.P16.P16K3.LinkForm
end
