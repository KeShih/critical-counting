import CritFPTAS.CA1V2_P22K_A1_2_Cover
import CritFPTAS.CA1V2_P16_alt_agy_W2Decor

/-!
# CA-1 v2, P22K-A1_2. Structural locality of the parts of a record; the cover factor

Status report: `scratch/p7k-status/P22-A1_2.md`.

Every part of a record is the restriction of a final replay to one block of `D4.group`
(`D4.restrictTo`), decorated by `D4.frames`/`D4.wire`/`D4.emit`. So its fixed spans are enclosed
in the block span, its wall terminal keeps only attachments enclosed in its slice
(`D4.sliceItem`), its terminal record is `D4.termRec` of the block terminal, and the block span
is `[first, last]` (`P5.Shape`). The marks and row positions lie in the pad
(`P16.altAgy.W2.inPad_of_placed`).

Proved here: `coverLocalAll : CoverLocalAll`, hence **`facCover : FacCover`**, and the combined
assemblies `a1_2t_of_rest : FacReplay → FacRows → A1_2t` and
`transplant_of_rest : A1_1 → FacReplay → FacRows → A1_3t → PieceA1'`.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P22.K.A1.P2
open Finset AH AH.N ReadoutAsm CA2 SC.Phi SC.Words D4
open D10 (Trial Code)
open private P5.in_product P5.group_proper P5.Before P5.Proper P5.shape_of_frame
  P5.Shape P5.Shape.first P5.Shape.last P5.terminal_local from CritFPTAS.CA1V2_P5
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

section Group
variable {d t : ℕ}

/-- A wall terminal of a block keeps only attachments enclosed in its slice. -/
theorem att_enclosed (g : ℕ) (a : CA2.Replay d t) :
    ∀ (xs : List (Item d)) (ws : List (WWord d)), ∀ bs ∈ D4.group g a xs ws, ∀ B ∈ bs,
      ∀ f e att, B.terminal = .ob f e att → ∀ r ∈ att, f ≤ r.s ∧ r.e ≤ e := by
  intro xs
  induction xs with
  | nil =>
    intro ws bs hbs B hB
    simp only [D4.group] at hbs
    split at hbs
    · rw [List.mem_singleton.mp hbs] at hB; simp at hB
    · simp at hbs
  | cons y ys ih =>
    intro ws bs hbs B hB f e att hT r hr
    cases y with
    | ob lo hi att0 =>
      simp only [D4.group] at hbs
      obtain ⟨bs',hbs',rfl⟩ := List.mem_map.mp hbs
      rcases List.mem_append.mp hB with hB|hB
      · unfold D4.wallBlocks at hB
        split at hB
        · simp at hB
        · rename_i z zs _
          have hw : ∀ u : D2.Span, ∀ bl : List (WWord d),
              (⟨bl, D4.sliceItem att0 u⟩ : Block d).terminal = .ob f e att →
                f ≤ r.s ∧ r.e ≤ e := by
            intro u bl h
            simp only [D4.sliceItem,Item.ob.injEq] at h
            obtain ⟨rfl,rfl,rfl⟩ := h
            have := (List.mem_filter.mp hr).2
            simp only [D4.enclosed,decide_eq_true_eq] at this
            exact this
          rcases List.mem_cons.mp hB with rfl|hB
          · exact hw z ws hT
          · obtain ⟨u,_,rfl⟩ := List.mem_map.mp hB
            exact hw u [] hT
      · exact ih [] bs' hbs' B hB f e att hT r hr
    | wd v =>
      simp only [D4.group] at hbs
      split at hbs
      · simp at hbs
      · have hclose : ∀ bs ∈ (D4.group g a ys []).map (⟨ws, .wd v⟩ :: ·), ∀ B ∈ bs,
            B.terminal = .ob f e att → f ≤ r.s ∧ r.e ≤ e := by
          intro bs hbs B hB hT
          obtain ⟨bs',hbs',rfl⟩ := List.mem_map.mp hbs
          rcases List.mem_cons.mp hB with rfl|hB
          · simp at hT
          · exact ih [] bs' hbs' B hB f e att hT r hr
        split at hbs
        · rcases List.mem_append.mp hbs with hbs|hbs
          · exact hclose bs hbs B hB hT
          · exact ih _ bs hbs B hB f e att hT r hr
        · exact hclose bs hbs B hB hT

end Group

section Records
variable {d : ℕ} (L : Plan d) (p : Par) (x : Instc d) (w : Word d x.t)

/-- **Structural locality of the parts of a placement.** -/
theorem coverLocal_of_placement (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    {c : List (CA2.Part d x.t)} (hc : c ∈ D8.placements L p x w)
    {I : CA2.Part d x.t} (hi : I ∈ c) : CoverLocal L x I := by
  classical
  -- pad clauses
  obtain ⟨z,hz,hzc⟩ := List.mem_map.mp ((P21.Occurrence.placed_map L p x w).symm ▸ hc :
    c ∈ (P21.Occurrence.placed L p x w).map Prod.snd)
  have hin : P16.altAgy.W2.InPad L I := P16.altAgy.W2.inPad_of_placed hr hg
    (show (z.1, c) ∈ P21.Occurrence.placed L p x w by rw [← hzc]; exact hz) hi
  have hv := P7.valid_of_placement L p x w hc (List.ne_nil_of_mem hi)
  have hwf := (hv.1 I hi).1
  have hlast := hwf.last_le (by omega : 1 ≤ L.block.g)
  have hgg : L.block.toV1.g = L.block.g := rfl
  have pad_of {m : ℕ} (hm : m ∈ I.recd.base.pad L.block.toV1) :
      I.recd.base.first - 1 ≤ m ∧ m ≤ I.recd.base.last + L.block.g - 1 := by
    simp only [IRec.pad,padIv,mem_Icc,ell0] at hm
    omega
  have hpiv : ∀ i ∈ I.recd.base.strPiv.head?, I.recd.base.first - 1 ≤ i := by
    intro i hi'
    have hm : i ∈ I.recd.base.marks := by
      unfold IRec.marks
      refine mem_insert_of_mem (List.mem_toFinset.mpr ?_)
      cases hp : I.recd.base.strPiv with
      | nil => simp [hp] at hi'
      | cons j js => simp [hp] at hi'; subst hi'; exact List.mem_cons_self
    exact (pad_of (hin.marks_sub i hm)).1
  have hmark : I.recd.base.tmark ≤ I.recd.base.last + L.block.g - 1 :=
    (pad_of (hin.marks_sub _ (mem_insert_self _ _))).2
  have hrows : ∀ q ∈ D4.rows I.recd, I.recd.base.first - 1 ≤ q.1.pos ∧
      q.1.pos ≤ I.recd.base.last + L.block.g - 1 :=
    fun q hq => pad_of (hin.pos_sub q.1 (List.of_mem_zip hq).1)
  -- block clauses
  obtain ⟨a,ha,hs⟩ := List.mem_flatMap.mp (List.mem_filter.mp hc).1
  have hinv := (P3.layer_valid p x L w (n := rounds L p x (permanents x.P w)) hr hg ha).1
  unfold split at hs
  split at hs
  · contradiction
  split at hs
  · simp at hs; simp [hs] at hi
  obtain ⟨bs,hbs,hm⟩ := List.mem_flatMap.mp hs
  obtain ⟨v,_,hv'⟩ := mem_biUnion.mp (mem_toList.mp (List.mem_filter.mp hm).1)
  obtain ⟨fs,hfs,hw⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp hv')
  obtain ⟨wired,hwire,he⟩ := List.mem_filterMap.mp hw
  dsimp only at he
  split at he
  · cases he
    obtain ⟨G,hG,rfl⟩ := List.mem_map.mp hi
    obtain ⟨F,hF,hG⟩ := P5.in_product hwire hG
    obtain ⟨a',ha',hF⟩ := P5.in_product hfs hF
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha'
    obtain ⟨qs,hqs,rfl⟩ := List.mem_map.mp hG
    have hproper := P5.group_proper (P3.Barrier.all_gaps hinv.gap hinv.lohi) hinv.lohi
      (by simp [P5.Before]) bs hbs b hb
    have hshape := P5.shape_of_frame p x L v a b qs (D4.matrix wired) hF
    have hfirst := P5.Shape.first hshape
    have hlast' := P5.Shape.last hshape
    obtain ⟨slot,_,hF1⟩ := List.mem_flatMap.mp hF
    obtain ⟨front,_,hF2⟩ := List.mem_flatMap.mp hF1
    obtain ⟨back,_,rfl⟩ := List.mem_map.mp hF2
    have ht : D4.terminal (D4.restrictTo L.block.g p.R a b) = b.terminal := P5.terminal_local ..
    have hlo : b.span.1 ≤ b.terminal.lo := hproper.1
    have hspan2 : b.span.2 = b.terminal.hi := rfl
    refine ⟨hpiv,hmark,?_,?_,hrows,?_,hlast⟩
    · intro z hz
      have hz' := (List.mem_filter.mp hz).1
      have he := (List.mem_filter.mp hz).2
      simp only [Bool.and_eq_true,D4.enclosed,decide_eq_true_eq] at he
      rw [hfirst,hlast']
      exact he.1
    · intro f e att hT r hr'
      change D4.terminal (D4.restrictTo L.block.g p.R a b) = _ at hT
      rw [ht] at hT
      obtain ⟨h1,h2⟩ := att_enclosed L.block.g a a.work [] bs hbs b hb f e att hT r hr'
      rw [hfirst,hlast',hspan2,hT]
      rw [hT] at hlo
      exact ⟨hlo.trans h1,h2⟩
    · rw [hfirst]
      change b.span.1 ≤ (D4.termRec p.R (D4.restrictTo L.block.g p.R a b).src
        (D4.terminal (D4.restrictTo L.block.g p.R a b))).s
      rw [ht]
      cases hT : b.terminal with
      | ob lo hi att => rw [hT] at hlo; exact hlo
      | wd u => rw [hT] at hlo; exact hlo
  · contradiction

theorem coverLocalAll : CoverLocalAll := by
  intro d L p x w q hr hg hq I hI
  exact coverLocal_of_placement L p x w hr hg (placement_of_records L p x hq) hI

/-- **FacCover**, proved. -/
theorem facCover : FacCover := facCover_of_local coverLocalAll

/-- **What is left of the value half**: the replay and row factors. -/
theorem a1_2t_of_rest (hR : FacReplay) (hW : FacRows) : A1_2t :=
  a1_2t_of_factors hR facCover facEmit hW

/-- **What is left of `PieceA1'`** along the twin split. -/
theorem transplant_of_rest (h1 : A1_1) (hR : FacReplay) (hW : FacRows) (h3 : A1_3t) :
    PieceA1' :=
  transplant_of_twins h1 (a1_2t_of_rest hR hW) h3

#print axioms coverLocalAll
#print axioms facCover
#print axioms a1_2t_of_rest
#print axioms transplant_of_rest

end Records

end CritFPTAS.CA1V2J.P22.K.A1.P2
end
