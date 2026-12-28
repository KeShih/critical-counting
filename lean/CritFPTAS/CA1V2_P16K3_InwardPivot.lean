import CritFPTAS.CA1V2_P16K3_Inward
import CritFPTAS.CA1V2_P16_alt_agy_OptPolicy
import CritFPTAS.CA1V2_P7K_S4_c_OtherRows
import CritFPTAS.CA1V2_P7K_S1_Frames
import CritFPTAS.CA1V2_P7_Address

/-! Chronology and the directional replay for the independent empty blocks. -/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.Inward
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words P16 altAgy altAgy.W2 P21 P7K D4
open AH.N.RD8S (slotL)
open Classical
open private altAgy.gaps_words_of_pairwise from CritFPTAS.CA1V2_P16_alt_agy_OptPred
open private P7.rids_of_rows from CritFPTAS.CA1V2_P7_Address

set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 4096
variable {d t : ℕ} {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t}
  {z : Tag d x.t} {I : Part d x.t}

theorem Allowed.source (hz : Allowed L p x w z) (hI : I ∈ z.2) :
    ∃ B : D4.Block d, ∃ idx : Slice.Grouped L p x ∅ [B],
      I.hist = D4.restrictTo L.block.g p.R (Path.replayAt L p x ∅ idx.val) B := by
  obtain ⟨gis, -, he⟩ := hz.1
  have hi : I.hist ∈ z.2.map Part.hist := List.mem_map_of_mem hI
  rw [he] at hi
  obtain ⟨k,hk⟩ := List.mem_ofFn.mp hi
  exact ⟨_,gis k,hk.symm⟩

theorem Allowed.opt (hz : Allowed L p x w z) : isOpt L p x z.2 :=
  hz.2.2.2.2.2.2.1

theorem Allowed.decor (hz : Allowed L p x w z) :
    z.2 ∈ D4.decorate L p x w (z.2.map Part.hist) :=
  hz.2.2.2.2.2.2.2.2.2.1

theorem Allowed.valid (hz : Allowed L p x w z) :
    SC.KID.ValidR2NoL3 L.block (D4.placed z.2) (D4.filterPair L x w) univ :=
  hz.2.2.2.2.2.2.2.2.2.2.2.2

/-- A designated slot at the back and actual slots at the preceding stops. -/
theorem Allowed.frame (hz : Allowed L p x w z) (hI : I ∈ z.2) :
    ∃ (v : WWord d), D4.terminal I.hist = .wd v ∧ v.st = .CD I.recd.base.tmark ∧
    I.recd.base.strPiv = (D4.stretch I.hist).map (fun u => u.st.cdPiv.getD 0) ∧
    ∃ front ∈ D4.product (D4.stopMenus L x w I.recd.base),
      ∃ q ∈ D4.atSlot L x w I.recd.base.tmark I.recd.base.tmark none I.recd.base.tslot,
        List.Forall₂ S3w.Same (front ++ [q]) (D4.rows I.recd) := by
  have hk := (hz.opt I hI).1
  obtain ⟨fs, wired, hf, hw, -, hc⟩ := S1.mem_decorate.mp hz.decor
  rw [hc] at hI
  obtain ⟨G,hG,rfl⟩ := List.mem_map.mp hI
  obtain ⟨F,hF,hwF⟩ := S3w.forall₂_mem hw hG
  obtain ⟨H,_,hfH⟩ := S3w.forall₂_mem hf hF
  obtain ⟨qs,hqs,rfl⟩ := S1.mem_wire.mp hwF
  obtain ⟨s,-,front, hfront, back,hback,rfl⟩ := S1.mem_frames.mp hfH
  change D4.kind (D4.terminal H) = .D at hk
  obtain ⟨v, htv⟩ : ∃ v, D4.terminal H = .wd v := by
    cases ht : D4.terminal H with
    | wd v => exact ⟨v,rfl⟩
    | ob => rw [ht] at hk; contradiction
  rw [htv] at hk
  obtain ⟨i,hi⟩ : ∃ i, v.st = .CD i := by
    cases ht : v.st <;> simp [D4.kind, kindOf, ht] at hk ⊢
  have hm : D4.mark (D4.terminal H) = i := by simp [htv,D4.mark,hi,WSt.cdPiv]
  simp only [D4.terminalRows, htv, hi] at hback
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hback
  refine ⟨v,htv,?_,rfl,front,hfront,q,?_,?_⟩
  · exact hi.trans (congrArg WSt.CD hm.symm)
  · change q ∈ D4.atSlot L x w (D4.mark (D4.terminal H)) (D4.mark (D4.terminal H)) none s
    rwa [hm]
  · rw [S4c.rows_emit_project]
    dsimp only at hqs
    rw [S4.rows_project] at hqs
    exact S3w.forall₂_imp (S3w.product_map_iff.mp hqs) (fun _ _ _ _ h => S3w.arrows_same h)

theorem Allowed.pivots (hz : Allowed L p x w z)
    (hd : 2 ≤ d) (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g) (hI : I ∈ z.2) :
    I.recd.base.tmark < x.t ∧ (I.recd.base.strPiv ++ [I.recd.base.tmark]).Pairwise (· < ·) := by
  obtain ⟨B,idx,he⟩ := hz.source hI
  obtain ⟨v,ht,hv,hp,-⟩ := hz.frame hI
  rw [he, RiskD9.terminal_restrict] at ht
  obtain ⟨-, hj,-, horder,-⟩ := empty_single_cd_pivots hd L p x hr hg idx.property.1 idx.property.2 ht hv
  rw [hp, he]
  exact ⟨hj,horder⟩

theorem Allowed.strict (hz : Allowed L p x w z)
    (hd : 2 ≤ d) (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g) :
    ∀ I ∈ z.2, ∀ i ∈ I.recd.base.strPiv, i < I.recd.base.tmark :=
  fun _ hI i hi =>
    (List.pairwise_append.mp (hz.pivots hd hr hg hI).2).2.2 i hi _ List.mem_cons_self

theorem Allowed.replay_true (hz : Allowed L p x w z)
    (hd : 2 ≤ d) (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g) (hI : I ∈ z.2)
    (y : Word d x.t) (η : Ω L p x) :
    D9.replay L p x y η false I = D9.replay L p x y η true I := by
  symm
  obtain ⟨b,idx,hhist⟩ := hz.source hI
  let a := P21.Path.replayAt L p x ∅ idx.val
  have ha : a ∈ finals L p x ∅ := P21.Slice.final_mem idx.property.1
  have hbs := idx.property.2
  obtain ⟨v,hterm_I,hv,-⟩ := hz.frame hI
  have hbt : b.terminal = .wd v := by rwa [hhist, RiskD9.terminal_restrict] at hterm_I
  have hvcd : v.st.cdPiv.isSome = true := by rw [hv]; rfl
  have hsides : D8.sides I.hist = [] := by simp [D8.sides,hterm_I,hv,D3.keptSides]
  have hres : D8.resolved I = [] := by
    have hem := List.isEmpty_iff.mp (hz.opt I hI).2.1
    refine List.filterMap_eq_nil_iff.mpr ?_
    intro e he
    cases hn : e.2.nm with
    | none => rfl
    | some nm =>
      have hmem : (e.1.pos, [if nm.role = .oB then 1 else 0]) ∈ emissions x I :=
        List.mem_filterMap.mpr ⟨e, he, by simp [D5.emission, hn]⟩
      rw [hem] at hmem
      cases hmem
  obtain ⟨hwords, hstr, hclean, hcov⟩ := P23.single_free hd L p x hr hg ha hbs hbt
  refine RiskD9.replay_true_eq_false L p x y η I hsides hres ?_
  have ha_s : a ∈ P23.sentinel L p x (rounds L p x ∅) := ha
  have hv' := (P23.sentinel_valid L p x hr hg ha_s).1
  have hp := altAgy.gaps_words_of_pairwise (P3.Barrier.all_gaps hv'.gap hv'.lohi)
  rw [hwords] at hp
  have hin : ∀ u ∈ SC.Phi.words a.work, b.span.1 ≤ u.s ∧ u.e ≤ b.span.2 := by
    have hlast := (List.pairwise_append.mp hp).2.2
    have ho : ∀ u ∈ b.stretch ++ [v], u.s ≤ u.e := by
      rw [← hwords]
      intro u hu
      obtain ⟨z, hz, hz'⟩ := List.mem_filterMap.mp hu
      cases z <;> simp at hz'
      subst u
      exact hv'.lohi _ hz
    rw [hwords]
    intro u hu
    refine ⟨?_, ?_⟩
    · unfold D4.Block.span
      rw [hbt]
      cases he : b.stretch with
      | nil =>
        rw [he] at hu; simp at hu; subst hu; simp [Item.lo]
      | cons z zs =>
        rw [he, List.cons_append] at hp ho hu
        change z.s ≤ u.s
        rcases List.mem_cons.mp hu with rfl | h'
        · exact le_rfl
        · exact (ho z List.mem_cons_self).trans ((List.pairwise_cons.mp hp).1 u h').le
    · unfold D4.Block.span
      rw [hbt]
      change u.e ≤ v.e
      rcases List.mem_append.mp hu with h' | h'
      · exact (hlast _ h' _ List.mem_cons_self).le.trans (ho v (by simp))
      · rw [List.mem_singleton.mp h']
  have hleq := P23.RiskD9.layer_restrict L p x hd hr hg ha hclean hcov b hin
  intro l hl σ τ
  rw [hhist, hleq] at hl
  have hconst := RiskD9.single_constCD hd L p x hr hg ha_s hclean l hl
  obtain ⟨_, l', hl', hw', hf', _⟩ := P23.local_clean L p x hd hr hg ha_s hclean
  cases Option.some.inj (hl.symm.trans hl')
  have hIw : SC.Phi.words I.hist.work = b.stretch ++ [v] := by
    rw [hhist]
    change SC.Phi.words (b.stretch.map Item.wd ++ [b.terminal]) = _
    simp [SC.Phi.words, hbt, List.filterMap_map]
  unfold D9.evaluate
  rw [hf']
  simp only [List.map_nil, List.prod_nil, mul_one]
  congr 1
  apply List.map_congr_left
  intro u hu
  rw [hIw] at hu
  have hcd : u.st.cdPiv.isSome := by
    rcases List.mem_append.mp hu with h' | h'
    · exact hstr u h'
    · rw [List.mem_singleton.mp h']; exact hvcd
  have hmem : Item.wd u ∈ l.work := by
    rw [hw']
    rw [← hwords] at hu
    obtain ⟨z, hz, hz'⟩ := List.mem_filterMap.mp hu
    cases z <;> simp at hz'
    subst u
    exact hz

  exact hconst u hmem hcd σ τ

theorem Allowed.distinct (hz : Allowed L p x w z) :
    ((P7.ordered x z.2).map (fun a => a.2.2.rid)).Nodup := by
  let c := z.2
  have hf : ∀ I ∈ c, WF4 L.block x.t I.recd := hz.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨_,_,_,_,_,hn,hd,_⟩ := hz.valid
  unfold P7.ordered
  simp only [List.map_flatMap,List.map_map,Function.comp_def]
  apply List.nodup_flatMap.mpr
  constructor
  · intro a ha
    rw [P7.rids_of_rows L x (hf a ha)]
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp ha
    exact hn i (mem_univ _)
  · apply List.pairwise_iff_get.mpr
    intro i j hij
    have hs := hd i (mem_univ _) j (mem_univ _) (ne_of_lt hij)
    intro k hk hk'
    dsimp only at hk hk'
    rw [P7.rids_of_rows L x (hf _ (List.get_mem c i))] at hk
    rw [P7.rids_of_rows L x (hf _ (List.get_mem c j))] at hk'
    exact Finset.disjoint_left.mp hs (List.mem_toFinset.mpr hk) (List.mem_toFinset.mpr hk')


/-- The clean directional menu contains just static entries and A-forecast increments. -/
private def Menu (r : RowD) : Prop :=
  r.term = .static ∨ (r.ch = .fore ∧ ∃ j, r.term = .n16A j) ∨ r.term = .z4 ∨
    (∃ g j, r.term = .u4E g j) ∨ (∃ j, r.term = .n16E j) ∨
    (D4.short r = true ∧ (r.term = .u2lo ∨ ∃ j, r.term = .u2hi j))

private theorem menu_of_terms {r t : RowD} {s : Fin d} {g : ℕ} (hst : r.term = .static)
    (h : t ∈ D4.terms L x w s true g r) : Menu t := by
  unfold D4.terms at h
  dsimp only at h
  rcases List.mem_cons.mp h with rfl | h
  · exact .inl hst
  rcases List.mem_append.mp h with h | h
  · cases hc : r.ch <;> simp only [hc, ↓reduceIte, List.nil_append] at h
    · obtain ⟨j, -, hj⟩ := List.mem_flatMap.mp h
      rcases List.mem_cons.mp hj with rfl | h'
      · exact .inr (.inl ⟨rfl,j,rfl⟩)
      · obtain rfl := List.mem_singleton.mp h'
        exact .inr (.inr (.inr (.inr (.inl ⟨j,rfl⟩))))
    · obtain ⟨j, -, rfl⟩ := List.mem_map.mp h
      exact .inr (.inr (.inr (.inl ⟨g,j,rfl⟩)))
    all_goals
      right; right; right; right; right
      rcases List.mem_cons.mp h with rfl | h'
      · exact ⟨rfl, Or.inl rfl⟩
      · obtain ⟨j,-,rfl⟩ := List.mem_map.mp h'
        exact ⟨rfl, Or.inr ⟨j,rfl⟩⟩
  · obtain ⟨j, -, rfl⟩ := List.mem_map.mp h
    exact .inr (.inr (.inl rfl))

private theorem slot_menu {i : ℕ} {s : Fin d} {q : D4.Inc d}
    (hq : q ∈ D4.atSlot L x w i i none s) :
    Menu q.1 ∧ (∀ g b, q.1.alt = some (g,b) → 1 ≤ g) := by
  obtain ⟨ℓ,hℓ,t,ht,rfl⟩ := S1.mem_atSlot hq
  obtain ⟨v,hv,h⟩ := List.mem_flatMap.mp ht
  obtain ⟨a,rfl,ha⟩ := S1.mem_alternatives hv
  obtain ⟨hst,hn,-⟩ := S1.label_props hℓ
  refine ⟨menu_of_terms (r := {ℓ with alt := a}) hst h, ?_⟩
  intro g b hb
  have he : a = some (g,b) := (S1.alt_of_mem_terms h).symm.trans hb
  rcases ha with he' | ⟨-,-,g',b',he',hg',-⟩
  · rw [he',hn] at he; contradiction
  · cases Option.some.inj (he'.symm.trans he)
    exact hg'

private theorem stop_menu {ij : D2.Span} {q : D4.Inc d}
    (hq : q ∈ D4.stopped L x w ij) : Menu q.1 := by
  unfold D4.stopped at hq
  dsimp only at hq
  split at hq
  · obtain ⟨t, ht,rfl⟩ := List.mem_map.mp hq
    exact menu_of_terms rfl ht
  · cases hq

private theorem Allowed.cleanTerm (hz : Allowed L p x w z) (hI : I ∈ z.2)
    {q q' : D4.Inc d} (hq : q ∈ D4.rows I.recd)
    (hs : S3w.Same q' q) (hm : Menu q'.1) :
    q.1.term = .static ∨ (q.1.ch = .fore ∧ ∃ j, q.1.term = .n16A j) := by
  have hc : Clean z.2 := hz.2.2.2.2.2.2.2.2.1
  have hm' : Menu q.1 := by
    unfold Menu D4.short at hm ⊢
    rw [hs.term,hs.ch]; exact hm
  rcases hm' with h | h | h | h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · exact ((hz.opt I hI).2.2.2 q hq h).elim
  · exact (hc (Or.inl ⟨I,hI,q,hq,Or.inl h⟩)).elim
  · exact (hc (Or.inr ⟨I,hI,q,hq,h⟩)).elim
  · exact (hc (Or.inl ⟨I,hI,q,hq,Or.inr h⟩)).elim


theorem Allowed.row (hz : Allowed L p x w z) (hd : 2 ≤ d) (hr : 1 ≤ p.R)
    (hg : 2 ≤ L.block.g) (hI : I ∈ z.2) {q : D4.Inc d} (hq : q ∈ D4.rows I.recd) :
    q.1.pos ≤ I.recd.base.tmark ∧ q.2.nm = none ∧ q.2.rid = q.1.pos * (d+5) ∧
      (∃ s : Fin d, q.1.slot = some s.val) ∧
      (∀ g b, q.1.alt = some (g,b) → 1 ≤ g) ∧
      (q.1.ch = .stop → q.1.pos + D5.stopGap I.recd.base q.1.pos ≤ I.recd.base.tmark) ∧
      (q.1.term = .static ∨ (q.1.ch = .fore ∧ ∃ j, q.1.term = .n16A j)) := by
  obtain ⟨-, -, -, -, front,hfront,r,hr',hrows⟩ := hz.frame hI
  obtain ⟨u,hu,hs⟩ := S3w.forall₂_mem hrows hq
  rcases List.mem_append.mp hu with hu | hu
  · unfold D4.stopMenus at hfront
    obtain ⟨⟨a,b⟩, hab,hi⟩ := P7.component_mem hfront hu
    obtain ⟨hgap, hab',hb⟩ := stopGap_of_pairwise (hz.pivots hd hr hg hI).2 hab
    obtain ⟨-,hn,hpos,-,halt,hf⟩ := S3w.stopped_facts hi
    obtain ⟨ha,-,-,-,hslt⟩ := S4c.stopped_data L x w hi
    have he : q.1.pos = a := hs.pos.trans hpos
    refine ⟨he.le.trans (hab'.le.trans hb),hs.nm.trans hn,?_,
      ⟨_,hs.slot.trans hslt⟩,?_,?_,hz.cleanTerm hI hq hs (stop_menu hi)⟩
    · simp [hs.rid,hf.rid,hs.pos,S3w.roleField,hn]
    · simp [hs.alt,halt]
    · intro _
      rw [he,hgap]; omega
  · obtain rfl := List.mem_singleton.mp hu
    obtain ⟨-,hn,hpos,hc,hf⟩ := S3w.atSlot_facts hr'
    obtain ⟨hm,hg'⟩ := slot_menu hr'
    refine ⟨(hs.pos.trans hpos).le,hs.nm.trans hn,?_,
      ⟨_,hs.slot.trans (S1.atSlot_row hr').1⟩,?_,?_,hz.cleanTerm hI hq hs hm⟩
    · simp [hs.rid,hf.rid,hs.pos,S3w.roleField,hn]
    · rw [hs.alt]; exact hg'
    · rw [hs.ch]; exact fun he => (hc he).elim

def lastMark (c : List (Part d t)) : ℕ :=
  c.toFinset.sup (fun I => I.recd.base.tmark)

theorem le_lastMark {c : List (Part d t)} {I : Part d t} (hI : I ∈ c) :
    I.recd.base.tmark ≤ lastMark c :=
  le_sup (f := fun I : Part d t => I.recd.base.tmark) (List.mem_toFinset.mpr hI)

theorem Allowed.last_row (hz : Allowed L p x w z) (hd : 2 ≤ d) (hr : 1 ≤ p.R)
    (hg : 2 ≤ L.block.g) :
    lastMark z.2 < x.t ∧ ∃ k : P7.Occ x z.2,
      ((P7.ordered x z.2).get k).2.1.pos = lastMark z.2 ∧
      ∃ s : Fin d, ((P7.ordered x z.2).get k).2.1.slot = some s.val := by
  have hl : 2 ≤ z.2.length := hz.2.2.2.2.2.1
  have hn : z.2.toFinset.Nonempty := ⟨_,List.mem_toFinset.mpr
    (List.get_mem z.2 ⟨0,by omega⟩)⟩
  obtain ⟨I,hI,hm⟩ := exists_mem_eq_sup _ hn (fun I : Part d x.t => I.recd.base.tmark)
  have hi := List.mem_toFinset.mp hI
  have he : lastMark z.2 = I.recd.base.tmark := hm
  obtain ⟨-, -, -, -, front, -,r,hr',hrows⟩ := hz.frame hi
  obtain ⟨q,hq,hs⟩ := S3w.forall₂_mem_left hrows (List.mem_append.mpr
    (Or.inr (show r ∈ [r] from List.mem_cons_self)))
  have hmem : (I.recd,q) ∈ P7.ordered x z.2 :=
    List.mem_flatMap.mpr ⟨I,hi,List.mem_map.mpr ⟨q,hq,rfl⟩⟩
  obtain ⟨k,hk⟩ := List.mem_iff_get.mp hmem
  rw [he]
  refine ⟨(hz.pivots hd hr hg hi).1,k,?_⟩
  rw [hk]
  exact ⟨hs.pos.trans (S1.atSlot_row hr').2.1,_,hs.slot.trans (S1.atSlot_row hr').1⟩

theorem Allowed.pos_inj (hz : Allowed L p x w z) (hd : 2 ≤ d) (hr : 1 ≤ p.R)
    (hg : 2 ≤ L.block.g) :
    Function.Injective (fun k : P7.Occ x z.2 => ((P7.ordered x z.2).get k).2.1.pos) := by
  have h (a : P7.Entry d) (ha : a ∈ P7.ordered x z.2) : a.2.2.rid = a.2.1.pos * (d+5) := by
    obtain ⟨I, hi, q, hq, rfl⟩ := S4c.mem_ordered x ha
    exact (hz.row hd hr hg hi hq).2.2.1
  intro i j hij
  apply Fin.ext
  apply (hz.distinct.getElem_inj_iff (i := i.val) (j := j.val)
    (hi := by simpa only [List.length_map] using i.isLt)
    (hj := by simpa only [List.length_map] using j.isLt)).mp
  simp only [List.getElem_map]
  exact (h _ (List.get_mem _ i)).trans ((congrArg (· * (d+5)) hij).trans
    (h _ (List.get_mem _ j)).symm)

end CritFPTAS.CA1V2J.P16.P16K3.Inward
end
