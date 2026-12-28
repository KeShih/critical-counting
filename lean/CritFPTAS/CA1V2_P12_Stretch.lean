import CritFPTAS.CA1V2_P7_Slots
import CritFPTAS.CA1V2_P21_Length
import CritFPTAS.CA1V2_P12_Profile

/-!
# P12. Stretch profiles of actual D4 outputs

Use the pre-compatibility group, so the construction applies also
to D9.singles. The integer links are differences of consecutive
pivots, including the final jump to the terminal mark.
-/
noncomputable section
namespace CritFPTAS.CA1V2J.P12
open Finset AH CA2 ReadoutAsm SC.Words SC.Phi D4
variable {d t g : ℕ}
set_option maxHeartbeats 850000

private theorem stopped_words {a : Replay d t} {ys : List (Item d)} {ws : List (WWord d)}
    {bs : List (Block d)} {b : Block d} (hs : bs ∈ group g a ys ws)
    (hb : b ∈ bs) (hw : ∀ v ∈ ws, v.st.cdPiv.isSome) :
    ∀ v ∈ b.stretch, v.st.cdPiv.isSome := by
  induction ys generalizing ws bs with
  | nil => rw [group] at hs; split at hs <;> simp_all
  | cons y ys ih =>
    have later {cs} (hc : cs ∈ group g a ys []) (h : b ∈ cs) :=
      ih hc h (by simp)
    cases y with
    | ob lo hi att =>
      rw [group] at hs
      obtain ⟨cs,hc,rfl⟩ := List.mem_map.mp hs
      rcases List.mem_append.mp hb with h | h
      · unfold wallBlocks at h
        split at h
        · contradiction
        rcases List.mem_cons.mp h with rfl | h
        · exact hw
        obtain ⟨z,_,rfl⟩ := List.mem_map.mp h
        simp
      · exact later hc h
    | wd v =>
      have close (hh : bs ∈ (group g a ys []).map (⟨ws, .wd v⟩ :: ·)) :
          ∀ u ∈ b.stretch, u.st.cdPiv.isSome := by
        obtain ⟨cs,hc,rfl⟩ := List.mem_map.mp hh
        rcases List.mem_cons.mp hb with rfl|h
        · exact hw
        · exact later hc h
      rw [group] at hs
      split at hs
      · contradiction
      split at hs
      · rename_i hv
        rcases List.mem_append.mp hs with h|h
        · exact close h
        · refine ih h hb ?_
          intro u hu
          rcases List.mem_append.mp hu with hu|hu
          · exact hw u hu
          · cases List.mem_singleton.mp hu; exact hv
      · exact close hs

def pivot (w : WWord d) := w.st.cdPiv.getD w.s

theorem split_marks {L : Plan d} {p : Par} {x : Instc d} {a : Replay d x.t}
    {c : List (Part d x.t)} {I : Part d x.t}
    (hc : c ∈ split L p x a) (hi : I ∈ c) (hf : I.recd.base.tkind ≠ .wall) :
    ∃ u, terminal I.hist = .wd u ∧ I.hist.work = ((stretch I.hist) ++ [u]).map Item.wd ∧
      I.recd.base.str = (stretch I.hist).map WWord.toRec ∧ I.recd.base.term = u.toRec ∧
      I.recd.base.strPiv = (stretch I.hist).map pivot ∧ I.recd.base.tmark = pivot u := by
  classical
  unfold split at hc
  split at hc
  · contradiction
  split at hc
  · simp at hc; simp [hc] at hi
  obtain ⟨bs,hbs,hm⟩ := List.mem_flatMap.mp hc
  obtain ⟨w,_,hw⟩ := Finset.mem_biUnion.mp (Finset.mem_toList.mp (List.mem_filter.mp hm).1)
  obtain ⟨fs,hfs,hw⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp hw)
  obtain ⟨wired,hwire,he⟩ := List.mem_filterMap.mp hw
  dsimp only at he
  split at he
  · cases he
    obtain ⟨G,hG,rfl⟩ := List.mem_map.mp hi
    obtain ⟨F,hF,hG⟩ := P7.component_mem hwire hG
    obtain ⟨r,hr,hF⟩ := P7.component_mem hfs hF
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hr
    obtain ⟨qs,_,rfl⟩ := List.mem_map.mp hG
    obtain ⟨s,_,hs⟩ := List.mem_flatMap.mp hF
    obtain ⟨front,_,hF⟩ := List.mem_flatMap.mp hs
    obtain ⟨back,_,rfl⟩ := List.mem_map.mp hF
    let z := restrictTo L.block.g p.R a b
    have ht : terminal z = b.terminal := by
      change (b.stretch.map Item.wd ++ [b.terminal]).getLast?.getD _ = _
      simp
    have hz : stretch z = b.stretch := by
      change SC.Phi.words (b.stretch.map Item.wd ++ [b.terminal]).dropLast = _
      rw [List.dropLast_concat]
      simp [SC.Phi.words,List.filterMap_map]
    change D4.kind (terminal z) ≠ .wall at hf
    rw [ht] at hf
    cases hu : b.terminal with
    | ob => simp [hu,D4.kind] at hf
    | wd u =>
      have huv := ht.trans hu
      refine ⟨u,huv,?_,rfl,?_,?_,?_⟩
      · change b.stretch.map Item.wd ++ [b.terminal] = (stretch z ++ [u]).map Item.wd
        simp [hz,hu]
      · change termRec p.R z.src (terminal z) = u.toRec
        rw [huv]; rfl
      · change (stretch z).map (fun v => v.st.cdPiv.getD 0) = (stretch z).map pivot
        rw [hz]
        refine List.map_congr_left fun v hv => ?_
        have hp := stopped_words hbs hb (by simp) v hv
        unfold pivot
        cases eq : v.st.cdPiv <;> simp_all only [Option.isSome_none, Bool.false_eq_true,
          Option.getD_some]
      · change D4.mark (terminal z) = pivot u
        rw [huv]; rfl
  · contradiction

def gaps (m : ℕ) : List ℕ → List ℕ
  | [] => []
  | i :: is => (is.head?.getD m - i) :: gaps m is

theorem gaps_spec (m : ℕ) (is : List ℕ) (ho : (is ++ [m]).Pairwise (· < ·)) :
    (gaps m is).length = is.length ∧ (∀ g ∈ gaps m is, 1 ≤ g) ∧
    (gaps m is).sum = m - is.head?.getD m := by
  induction is with
  | nil => simp [gaps]
  | cons i is ih =>
    rw [List.cons_append,List.pairwise_cons] at ho
    have hlo : i < is.head?.getD m := ho.1 _ (by cases is <;> simp)
    have hhi : is.head?.getD m ≤ m := by
      cases is with
      | nil => exact le_rfl
      | cons j js => exact Nat.le_of_lt ((List.pairwise_cons.mp ho.2).1 m (by simp))
    obtain ⟨ha,hb,hc⟩ := ih ho.2
    simp only [gaps,List.length_cons,ha,List.mem_cons,List.sum_cons,List.head?_cons,Option.getD_some]
    exact ⟨trivial,fun g hg => hg.elim (by rintro rfl; omega) (hb g),by omega⟩

theorem pivot_order {a : Replay d t} (ha : Inv g a.work)
    {vs : List (WWord d)} {l r : List (Item d)} (hs : a.work = l ++ vs.map Item.wd ++ r) :
    (vs.map pivot).Pairwise (· < ·) := by
  have hsub (v : WWord d) (hv : v ∈ vs) : Item.wd v ∈ a.work := by
    rw [hs]
    exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨v,hv,rfl⟩))
  have hp (v : WWord d) (hv : v ∈ vs) : v.s ≤ pivot v ∧ pivot v ≤ v.e := by
    have he : v.s ≤ v.e := ha.lohi _ (hsub v hv)
    have h := (ha.pos v (mem_words (hsub v hv))).2
    unfold WWord.StPos at h
    unfold pivot
    cases eq : v.st <;> simp_all [WSt.cdPiv]
  have hh := P3.separated ha.gap ha.lohi
  rw [hs] at hh
  have hb := (List.pairwise_append.mp (List.pairwise_append.mp hh).1).2.1
  rw [List.pairwise_map] at hb ⊢
  refine hb.imp_of_mem ?_
  intro u v hu hv h
  change u.e + g < v.s at h
  exact (hp u hu).2.trans_lt (lt_of_lt_of_le (lt_of_le_of_lt (Nat.le_add_right _ _) h) (hp v hv).1)

def FitsProfile (I : Part d t) (p : Profile d) : Prop :=
  (∃ u, D4.terminal I.hist = .wd u ∧ List.ofFn p.2.2.2.2 =
    (u :: D4.stretch I.hist).map descOf) ∧
    List.ofFn p.2.2.2.1 = gaps I.recd.base.tmark I.recd.base.strPiv

theorem fibre_profile {L : Plan d} {p : Par} {x : Instc d} {a : Replay d x.t}
    {I : Part d x.t} (ha : Inv L.block.g a.work) (hc : [I] ∈ split L p x a)
    (hf : I.recd.base.tkind ≠ .wall) (hd : 2 ≤ d) (ε : ℝ) (h : 0 < ε)
    (hw : ∀ v ∈ SC.Phi.words I.hist.work, descOf v ∈ descriptions hd ε h v.deg v.l) :
    ∃ z ∈ profiles hd ε h I.recd.base.kDeg I.recd.base.lCont I.recd.base.Gst, FitsProfile I z := by
  obtain ⟨u,hu,he,hstr,hterm,hpiv,hmark⟩ := split_marks hc List.mem_cons_self hf
  obtain ⟨_,l,r,hs⟩ := P21.split_segment hc List.mem_cons_self hf
  rw [he] at hs
  have ho := pivot_order ha hs
  rw [List.map_append,List.map_singleton,← hpiv,← hmark] at ho
  obtain ⟨hn,hpos,hsum⟩ := gaps_spec _ _ ho
  rw [show I.recd.base.strPiv.length = (stretch I.hist).length by rw [hpiv,List.length_map]] at hn
  let ws := stretch I.hist
  have hdsc (v) (hv : v ∈ u :: ws) := hw v (by
    rw [he]
    simp only [SC.Phi.words,List.filterMap_map]
    simpa [ws,or_comm] using hv)
  have hdeg : ∀ v ∈ u :: ws, 1 ≤ v.deg := by
    intro v hv
    obtain ⟨c,f,w,hinit,hfin,hw',hdeg,_,_⟩ := (describes hd ε h).mp (hdsc v hv)
    have hg : 2 ≤ D0.gap d (D0.small hd ε) :=
      (show 2 ≤ 6 by decide).trans (le_max_left _ _)
    rw [← hdeg]
    exact ((lemmaC_bound hinit hg hfin).1 w hw').2
  have hg : (gaps I.recd.base.tmark I.recd.base.strPiv).sum = I.recd.base.Gst := by
    rw [hsum,IRec.Gst]
    cases I.recd.base.strPiv <;> simp
  obtain ⟨z,hz,hv,he'⟩ := profile_exists hd ε h u ws _ hdeg hdsc hpos hn
  refine ⟨z,?_,⟨u,hu,hv⟩,he'⟩
  rw [IRec.kDeg,IRec.lCont,hstr,hterm,← hg,List.map_map,List.map_map]
  exact hz

end CritFPTAS.CA1V2J.P12
end
