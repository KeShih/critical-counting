import CritFPTAS.CA1V2_P16K3_Multi
import CritFPTAS.CA1V2_P16_alt_agy_W2_Cut
import CritFPTAS.CA1V2_P7K_S1_1a
import CritFPTAS.CA1V2_P7K_S1_1b_Geo
import CritFPTAS.CA1V2_P7K_S1_Bridge
import CritFPTAS.CA1V2_P7K_S3w_Gen
import CritFPTAS.CA1V2_P7K_S3w_Valid
import CritFPTAS.CA1V2_P7_Blockers
import CritFPTAS.CA1V2_P7_alt_agy_Geom

/-! An endpoint strictly before the first mark admits both signs. Changing
just its sign does not move the interval, the support, or the grade. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.Multi.B22
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words P7K P7K.S1 P21 P16 altAgy altAgy.W2
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 4096
variable {d t m : ℕ}

/-- The finite windows that survive cancellation all end on marks. -/
def Hits (M : Finset ℕ) (c : List (Part d t)) : Prop :=
  ∀ I ∈ c, ∀ q ∈ D4.rows I.recd, ∀ g b, q.1.alt = some (g,b) →
    b = true ∧ q.1.pos + g ∈ P7.Stretch.allMarks M c

theorem hits_recd (M : Finset ℕ) {c c' : List (Part d t)}
    (h : c.map Part.recd = c'.map Part.recd) : Hits M c ↔ Hits M c' := by
  have hm : P7.Stretch.allMarks M c = P7.Stretch.allMarks M c' := by
    have he := congrArg (List.map (fun J : IRec2 d => J.base.marks)) h
    simp only [List.map_map, Function.comp_def] at he
    rw [P7.Stretch.allMarks, P7.Stretch.allMarks, he]
  unfold Hits
  rw [hm]
  constructor
  · intro H I hi
    have hmem : I.recd ∈ c.map Part.recd := by rw [h]; exact List.mem_map_of_mem hi
    obtain ⟨J,hj,e⟩ := List.mem_map.mp hmem
    rw [← e]
    exact H J hj
  · intro H I hi
    have hmem : I.recd ∈ c'.map Part.recd := by rw [← h]; exact List.mem_map_of_mem hi
    obtain ⟨J,hj,e⟩ := List.mem_map.mp hmem
    rw [← e]
    exact H J hj

def toggle (r : RowD) := {r with alt := r.alt.map fun u : ℕ × Bool => (u.1,!u.2)}

theorem toggle_shape (r : RowD) :
    toggle (toggle r) = r ∧ (toggle r).suppWin = r.suppWin ∧ (toggle r).kappa = r.kappa := by
  refine ⟨?_,?_,?_⟩
  · cases r; simp [toggle,Option.map_map,Function.comp_def]
  · unfold RowD.suppWin toggle; cases r.alt <;> rfl
  · unfold RowD.kappa toggle; cases r.alt <;> rfl

/-! The two alternatives differ in the raw validity test only at their endpoints. -/
section Placement
variable {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t}

theorem terms_toggle (L : Plan d) (x : Instc d) (w : Word d x.t)
    (s : Fin d) (dir : Bool) (r : RowD) :
    D4.terms L x w s dir 0 (toggle r) = (D4.terms L x w s dir 0 r).map toggle := by
  have hch : (toggle r).ch = r.ch := rfl
  have ht : legsEdgeCount (toggle r) = legsEdgeCount r := rfl
  have hp : (toggle r).pos = r.pos := rfl
  unfold D4.terms
  dsimp only
  rw [ht,hp,hch]
  cases hc : r.ch <;> cases dir <;>
    simp [toggle,List.map_flatMap,D4.lowRange,Option.map_map,Function.comp_def]

theorem toggle_mem {s : Fin d} {dir : Bool} {q : RowD}
    (hq : q ∈ rowMenu L x w s dir q) : toggle q ∈ rowMenu L x w s dir q := by
  have toggle_mem_alt {r v : RowD} {n : ℕ} {dir : Bool}
      (hr : r.alt = none) (hv : v ∈ D4.alternatives n dir r) :
      toggle v ∈ D4.alternatives n dir r := by
    unfold D4.alternatives at *
    rcases List.mem_cons.mp hv with h | hv
    · subst v
      exact List.mem_cons.mpr (.inl (by cases r; simp_all [toggle]))
    refine List.mem_cons.mpr (.inr ?_)
    split at hv
    · rename_i hdir
      rw [if_pos hdir]
      obtain ⟨i,hi,hv⟩ := List.mem_flatMap.mp hv
      refine List.mem_flatMap.mpr ⟨i,hi,?_⟩
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hv ⊢
      rcases hv with rfl | rfl
      · exact .inr rfl
      · exact .inl rfl
    · simp at hv
  obtain ⟨r,hr,ht⟩ := List.mem_flatMap.mp hq
  exact List.mem_flatMap.mpr ⟨toggle r, toggle_mem_alt rfl hr, by
    rw [terms_toggle]; exact List.mem_map_of_mem ht⟩

variable {c : List (Part d x.t)} {a k : ℕ} {P : Part d x.t} {q : D4.Inc d}
  {g : ℕ} {b : Bool}

theorem alt_short (hc : c ∈ D4.decorate L p x w (c.map Part.hist))
    (hP : P ∈ c) (hq : q ∈ D4.rows P.recd) (halt : q.1.alt = some (g,b)) :
    D4.short q.1 = true := by
  obtain ⟨fs,wired,hf,hw,_,hc'⟩ := S1.mem_decorate.mp hc
  rw [hc'] at hP
  obtain ⟨G,hG,rfl⟩ := List.mem_map.mp hP
  obtain ⟨F,hF,hg⟩ := S3w.forall₂_mem hw hG
  obtain ⟨_,_,hfr⟩ := S3w.forall₂_mem hf hF
  change q ∈ D4.rows G.recd at hq
  obtain ⟨qs,hqs,rfl⟩ := S3w.wire_rows hg
  change q ∈ D4.rows (D4.project F.recd.base qs) at hq
  rw [S3w.rows_project] at hq
  obtain ⟨e,he,ha⟩ := S3w.forall₂_mem hqs hq
  obtain ⟨heq,_⟩ := S1.arrows_shape x w _ _ ha
  have halt' : e.1.alt = some (g,b) := by rw [heq] at halt; exact halt
  rcases S1.Geo.frame_row_shape x w hfr he with hstop | ⟨wd,nm,s,hslot,_⟩
  · rw [((S3w.frame_gen hfr).stop e he hstop.1).1] at halt'
    contradiction
  rcases alt_of_mem (atSlot_row hslot).2.2.2.2.1 with hn | ⟨_,hs,_⟩
  · rw [hn] at halt'; contradiction
  rw [heq]; exact hs

theorem alt_range (hc : c ∈ D4.decorate L p x w (c.map Part.hist))
    (hP : c[a]? = some P) (hq : (D4.rows P.recd)[k]? = some q)
    (halt : q.1.alt = some (g,b)) : 1 ≤ g ∧ q.1.pos + g ≤ x.t := by
  have hs := alt_short hc (List.mem_of_getElem? hP) (List.mem_of_getElem? hq) halt
  obtain ⟨⟨_,_,hm⟩,_⟩ := row_self hc hP hq hs
  rcases alt_of_mem hm with hn | ⟨_,_,g',b',he,h1,h2⟩
  · rw [hn] at halt; contradiction
  cases halt.symm.trans he
  exact ⟨h1,h2⟩

theorem win_iff (x : Instc d) (w : Word d x.t) (c : List (Part d x.t)) (r : RowD) :
    winOK x w c r ↔ Disjoint (P7.Stretch.allMarks (permanents x.P w) c) r.forbWin := by
  rw [winOK_iff_marksOf,marksOf,P7.Stretch.allMarks,wallMk,union_comm]

theorem win_toggle_of_miss (hw : winOK x w c q.1) (halt : q.1.alt = some (g,b))
    (hm : q.1.pos + g ∉ P7.Stretch.allMarks (permanents x.P w) c) :
    winOK x w c (toggle q.1) := by
  rw [win_iff,disjoint_left] at hw ⊢
  intro j hj hmem
  refine hw hj ?_
  have hne : j ≠ q.1.pos + g := by rintro rfl; contradiction
  cases b <;> simp only [toggle,RowD.forbWin,halt,Option.map_some,Bool.not_true,Bool.not_false,
    mem_Icc] at hmem ⊢ <;> omega

theorem placed_toggle (hC : 1 ≤ L.block.Caux) {i : P21.Path.Index d x.t}
    (hc : (i,c) ∈ P21.Occurrence.placed L p x w)
    (hP : c[a]? = some P) (hq : (D4.rows P.recd)[k]? = some q)
    (halt : q.1.alt = some (g,b)) (hm : q.1.pos + g ∉ P7.Stretch.allMarks (permanents x.P w) c) :
    (i,S1.swap L x c a k (toggle q.1)) ∈ P21.Occurrence.placed L p x w := by
  classical
  have hn : c ≠ [] := by rintro rfl; simp at hP
  obtain ⟨⟨hi,hsp⟩,hc'⟩ := (P21.Occurrence.placed_mem L p x w).mp hc
  obtain ⟨hd,hv⟩ := hc'.resolve_left hn
  have hs := alt_short hd (List.mem_of_getElem? hP) (List.mem_of_getElem? hq) halt
  obtain ⟨⟨s,hsl,hm'⟩,_⟩ := row_self hd hP hq hs
  have ht := toggle_mem hm'
  have hdec := decorate_swap hd hP hq hs hsl ht
  have hvo := (S1.valid_iff c).mp hv
  have hwin := win_toggle_of_miss (q := q) (winOK_self hvo.1 hP hq) halt hm
  have hv' := (S1.valid_iff _).mpr ⟨validNF_swap hC hvo.1 hP hq hs ht hwin,
    (C5_swap (piece1a_proof L x w) hP hq (show er (toggle q.1) = er q.1 from rfl)).mpr hvo.2⟩
  apply (P21.Occurrence.placed_mem L p x w).mpr
  refine ⟨⟨hi,?_⟩,.inr ⟨?_,hv'⟩⟩
  · obtain ⟨bs,hbs,hl⟩ := P21.Occurrence.layout_of_split (P3.perm_bound x w) hi hsp
    refine P21.Occurrence.split_of_nonempty (P3.perm_bound x w) ⟨i,hi,hbs⟩ ?_ ?_ ?_
    · unfold P21.Occurrence.Layout
      rw [swap_hist]; exact hl
    · intro he
      have he' := congrArg List.length he
      rw [length_swap,List.length_nil] at he'
      exact hn (List.eq_nil_of_length_eq_zero he')
    · exact mem_biUnion.mpr ⟨w,mem_univ _,List.mem_toFinset.mpr (by rw [swap_hist]; exact hdec)⟩
  · dsimp only
    rw [swap_hist]; exact hdec



end Placement

theorem prod_modify {α : Type} (l : List α) (k : ℕ) (f : α → ℂ) (g : α → α)
    {e : α} (he : l[k]? = some e) (hg : f (g e) = -f e) :
    ((l.modify k g).map f).prod = -(l.map f).prod := by
  induction l generalizing k with
  | nil => simp at he
  | cons a l ih =>
    cases k with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at he
      subst a
      rw [List.modify_zero_cons,List.map_cons,List.prod_cons,hg,List.map_cons,List.prod_cons,neg_mul]
    | succ k =>
      simp only [List.getElem?_cons_succ] at he
      rw [List.modify_succ_cons,List.map_cons,List.prod_cons,ih _ he,List.map_cons,List.prod_cons,mul_neg]

theorem u2_neg (A : ℕ → ℂ) (ρ S ℓ N R : ℕ) (term : CTerm) :
    (SC.KID.RowSplitKind.u2 (fun n => -A n) ρ S ℓ N R).termVal 0 term =
      -((SC.KID.RowSplitKind.u2 A ρ S ℓ N R).termVal 0 term) := by
  cases term <;> simp only [SC.KID.RowSplitKind.termVal, neg_zero]
  all_goals split_ifs <;> ring

/-! Both terms of the finite endpoint difference share the same matrix output.
The sign change passes through the U2 split and through the entire product. -/
section Rows
variable (L : Plan d) (p : Par) (x : Instc d) (w : Word d x.t) (hd : 2 ≤ d)
    (η : D6.Sample L p x) (I : IRec2 d) (r : RowD)
    {g : ℕ} {b : Bool}

theorem depth_neg (i : D6.Index d x.t) (n : ℕ) (hs : D4.short r = true)
    (ha : r.alt = some (g,b)) :
    unitAtDepth L p x w η I (toggle r) i n none = -unitAtDepth L p x w η I r i n none := by
  have ht : (toggle r).ch = r.ch := rfl
  have hm : D4.mainLeg (toggle r) = D4.mainLeg r := rfl
  have hu : unitOutput L p x η (toggle r) = unitOutput L p x η r := rfl
  have hsucc : D8.successor x w (toggle r) = D8.successor x w r := rfl
  have halt : (toggle r).alt = some (g,!b) := by simp [toggle,ha]
  have hshort := hs
  cases hc : r.ch <;> simp only [D4.short,hc,Bool.false_eq_true] at hshort
  all_goals
    simp only [unitAtDepth, ht, hc, hm, hu]
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun z _ => ?_
    cases b <;> simp [D8.endpoint,ha,halt,hsucc] <;> split_ifs <;> simp

theorem before_neg (i : D6.Index d x.t) (hs : D4.short r = true)
    (ha : r.alt = some (g,b)) :
    unitBefore L p x w η I (toggle r) i = -unitBefore L p x w η I r i := by
  have ht : (toggle r).ch = r.ch := rfl
  have hm : (toggle r).term = r.term := rfl
  have hp : (toggle r).pos = r.pos := rfl
  have hj : (toggle r).traj = r.traj := rfl
  have hal : ((toggle r).alt.map Prod.fst).getD 0 = (r.alt.map Prod.fst).getD 0 := by
    simp [toggle,ha]
  have hn : D4.lowRange L (toggle r) = D4.lowRange L r := by
    unfold D4.lowRange; simp only [hj,hal]
  have hshort := hs
  cases hc : r.ch <;> simp only [D4.short,hc,Bool.false_eq_true] at hshort
  all_goals
    simp only [unitBefore,ht,hc,hm,hp,hj,hal,hn,depth_neg L p x w η I r i _ hs ha]
    cases r.term <;> simp only [u2_neg] <;> split_ifs <;> simp

theorem fixed_neg (q : D4.Inc d) (hs : D4.short q.1 = true) (hz : q.1.term ≠ .z4)
    (ha : q.1.alt = some (g,b)) :
    unitFixedRow L p x w hd η (I,swapInc q (toggle q.1)) =
      -unitFixedRow L p x w hd η (I,q) := by
  classical
  have hi : D6.index x I (swapInc q (toggle q.1)) = D6.index x I q := rfl
  have hm : D8.multiplier x w (swapInc q (toggle q.1)) = D8.multiplier x w q := rfl
  have hr : (swapInc q (toggle q.1)).1 = toggle q.1 := rfl
  have ht : (toggle q.1).term = q.1.term := rfl
  unfold unitFixedRow
  simp only [hi,hm,hr,ht,if_neg hz]
  cases D6.index x I q with
  | none => simp
  | some i =>
    simp only [before_neg L p x w η I q.1 i hs ha, mul_neg]

theorem fixed_rec (k : ℕ) (e : D4.Inc d) (hz : e.1.term ≠ .z4) :
    unitFixedRow L p x w hd η (swapRec I k r,e) = unitFixedRow L p x w hd η (I,e) := by
  classical
  have hi : D6.index x (swapRec I k r) e = D6.index x I e := rfl
  have hA (i : D6.Index d x.t) :
      unitBefore L p x w η (swapRec I k r) e.1 i = unitBefore L p x w η I e.1 i := rfl
  simp only [unitFixedRow,hi,if_neg hz,hA]

def blockProd (P : Part d x.t) :=
  ((D4.rows P.recd).map fun e => unitFixedRow L p x w hd η (P.recd,e)).prod

theorem stopped_blocks (c : List (Part d x.t)) (v : ℂ) (hop : isOpt L p x c) :
    unitStoppedRows L p x w c hd η v = (c.map (blockProd L p x w hd η)).prod := by
  classical
  have he : P7.activeReaders L p x w c hd
      (P7.Matrix.env L p x η (P7.Matrix.initial L p x)) = ∅ := by
    refine eq_empty_of_forall_notMem fun j hj => ?_
    have hz := (mem_filter.mp hj).2.2.1
    have hmem := List.get_mem (P7.ordered x c) j
    obtain ⟨I,hI,hmem'⟩ := List.mem_flatMap.mp hmem
    obtain ⟨e,he,heq⟩ := List.mem_map.mp hmem'
    rw [← heq] at hz
    exact (hop I hI).2.2.2 e he hz
  rw [unitStoppedRows,he,prod_empty,mul_one]
  have hfin (l : List (P7.Entry d)) (f : P7.Entry d → ℂ) :
      (∏ j : Fin l.length, f (l.get j)) = (l.map f).prod := by
    rw [← List.ofFn_getElem_eq_map,Fin.prod_ofFn]; rfl
  unfold unitFixedProduct P7.Occ
  rw [hfin]
  unfold P7.ordered
  clear he hop
  induction c with
  | nil => rfl
  | cons I c ih => rw [List.flatMap_cons,List.map_append,List.prod_append,ih,List.map_map,
      List.map_cons,List.prod_cons]; rfl

theorem block_neg {P : Part d x.t} {k : ℕ} {q : D4.Inc d}
    (hq : (D4.rows P.recd)[k]? = some q) (hs : D4.short q.1 = true)
    (ha : q.1.alt = some (g,b)) (hz : z4FreePart P) :
    blockProd L p x w hd η (swapPart L x P k (toggle q.1)) =
      -blockProd L p x w hd η P := by
  let I' := swapRec P.recd k (toggle q.1)
  let f : D4.Inc d → ℂ := fun e => unitFixedRow L p x w hd η (I',e)
  change ((D4.rows (swapRec P.recd k (toggle q.1))).map f).prod = _
  have hzq := hz q (List.mem_of_getElem? hq)
  rw [rows_swapRec,prod_modify _ _ _ _ hq (fixed_neg L p x w hd η I' q hs hzq ha)]
  exact congrArg Neg.neg (congrArg List.prod (List.map_congr_left fun e he =>
    fixed_rec L p x w hd η P.recd (toggle q.1) k e (hz e he)))

end Rows

section Invariance

variable {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t} {c : List (Part d x.t)}
    {P : Part d x.t} {a k : ℕ} {q : D4.Inc d}

theorem tgt_toggle (hq : (D4.rows P.recd)[k]? = some q) :
    (swapRec P.recd k (toggle q.1)).base.tgts = P.recd.base.tgts :=
  tgts_swapRec _ _ _ fun hk => by rw [(List.getElem_of_getElem? (getElem?_zip_some hq).1).choose_spec]; rfl

theorem arrows_toggle (L : Plan d) (hP : c[a]? = some P) (hq : (D4.rows P.recd)[k]? = some q) :
    (swap L x c a k (toggle q.1)).map (fun I => (I.recd.base.tmark,I.recd.base.tgts)) =
      c.map (fun I => (I.recd.base.tmark,I.recd.base.tgts)) := by
  apply map_swap_of
  intro ha
  rw [(List.getElem_of_getElem? hP).choose_spec]
  exact Prod.ext rfl (tgt_toggle hq)

theorem sites_toggle (L : Plan d) (hP : c[a]? = some P) (hq : (D4.rows P.recd)[k]? = some q) :
    (swap L x c a k (toggle q.1)).map (Fibre.sites L) = c.map (Fibre.sites L) := by
  apply map_swap_of
  intro ha
  rw [(List.getElem_of_getElem? hP).choose_spec]
  let J := swapRec P.recd k (toggle q.1)
  have hw : J.base.wins = P.recd.base.wins := by
    unfold IRec.wins
    change (((P.recd.base.rows.set k (toggle q.1)).map _).foldr _ _) = _
    rw [set_eq_modify, map_modify_of _ _ _ _ fun hk => by
      rw [(List.getElem_of_getElem? (getElem?_zip_some hq).1).choose_spec]; exact (toggle_shape _).2.1]
  have hs : J.base.supp L.block.toV1 = P.recd.base.supp L.block.toV1 := by
    unfold IRec.supp
    rw [hw,tgt_toggle hq]
    rfl
  unfold Fibre.sites
  have he : (swapPart L x P k (toggle q.1)).recd.base.supp L.block.toV1 =
      P.recd.base.supp L.block.toV1 := hs
  rw [he]
  rfl

theorem grade_toggle (L : Plan d) (hP : c[a]? = some P) (_hq : (D4.rows P.recd)[k]? = some q)
    (he : swap L x c a k q.1 = c) :
    D8.uGrade (swap L x c a k (toggle q.1)) = D8.uGrade c ∧
      D8.zGrade (swap L x c a k (toggle q.1)) = D8.zGrade c := by
  constructor
  · unfold D8.uGrade
    exact congrArg List.sum (map_swap_of L x _ _ _ _ _ (fun _ => rfl))
  have hcost : (swapPart L x P k (toggle q.1)).cost = (swapPart L x P k q.1).cost := by
    unfold swapPart swapRec IRec.cost
    simp only [List.map_set, List.length_set, (toggle_shape q.1).2.2]
    rfl
  have he' : swapPart L x P k q.1 = P := by
    have hv := congrArg (fun l => l[a]?) he
    simp [getElem?_swap,hP] at hv
    exact hv
  unfold D8.zGrade
  exact congrArg List.sum (map_swap_of L x _ _ _ _ _ fun ha => by
    rw [(List.getElem_of_getElem? hP).choose_spec,hcost,he'])

def tagsList (P : Part d x.t) :=
  (D4.rows P.recd).map fun e => (D4.short e.1,e.1.term)

theorem tag_toggle (L : Plan d) (hq : (D4.rows P.recd)[k]? = some q) :
    tagsList (x := x) (swapPart L x P k (toggle q.1)) = tagsList (x := x) P := by
  unfold tagsList
  change (D4.rows (swapRec P.recd k (toggle q.1))).map _ = _
  rw [rows_swapRec]
  apply map_modify_of
  intro hk
  rw [(List.getElem_of_getElem? hq).choose_spec]
  rfl

theorem map_tags_toggle (L : Plan d) (hP : c[a]? = some P) (hq : (D4.rows P.recd)[k]? = some q) :
    (swap L x c a k (toggle q.1)).map (tagsList (x := x)) = c.map (tagsList (x := x)) := by
  apply map_swap_of
  intro ha
  rw [(List.getElem_of_getElem? hP).choose_spec]
  exact tag_toggle L hq

theorem opt_toggle (hopt : isOpt L p x c)
    (hP : c[a]? = some P) (hq : (D4.rows P.recd)[k]? = some q) :
    isOpt L p x (swap L x c a k (toggle q.1)) := by
  intro I hI
  obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp hI
  rw [getElem?_swap] at hj
  split at hj
  · rename_i h
    subst j
    rw [hP,Option.map_some,Option.some.injEq] at hj
    subst I
    obtain ⟨ht,hem,hk,hz⟩ := hopt _ (List.mem_of_getElem? hP)
    refine ⟨ht,?_,hk,?_⟩
    · rw [emissions_swapPart L x P k (toggle q.1) (by
        intro ht'; rw [(List.getElem_of_getElem? hq).choose_spec]; rfl)]
      exact hem
    · intro e he
      have hh : (D4.short e.1,e.1.term) ∈ tagsList (x := x) P := by
        rw [← tag_toggle L hq]; exact List.mem_map_of_mem he
      obtain ⟨f,hf,heq⟩ := List.mem_map.mp hh
      rw [← (Prod.mk.inj heq).2]; exact hz f hf
  · exact hopt I (List.mem_of_getElem? hj)

theorem outer_toggle (L : Plan d) (p : Par) (w : Word d x.t)
    (η : D6.Sample L p x) (A : D7.Cover L p x)
    (hP : c[a]? = some P) (hq : (D4.rows P.recd)[k]? = some q) :
    Readers.outer L p x w (swap L x c a k (toggle q.1)) η A = Readers.outer L p x w c η A := by
  have hr := resolved_swapPart L x P k (toggle q.1) (by intro hk; rw [(List.getElem_of_getElem? hq).choose_spec]; rfl)
  have ht := tags_swapPart L x w P k (toggle q.1) (by
    intro hk; rw [(List.getElem_of_getElem? (getElem?_zip_some hq).1).choose_spec]; rfl)
  unfold Readers.outer
  apply congrArg List.prod
  apply map_swap_of
  intro ha
  rw [(List.getElem_of_getElem? hP).choose_spec]
  unfold D9.replay D8.coverFactor
  rw [hr,ht]
  rfl

theorem darts_toggle (L : Plan d) (hP : c[a]? = some P) (hq : (D4.rows P.recd)[k]? = some q) :
    P7.Matrix.darts x (P7.matrixRows x (swap L x c a k (toggle q.1))) =
      P7.Matrix.darts x (P7.matrixRows x c) := by
  unfold P7.Matrix.darts P7.matrixRows P7.ordered
  simp only [List.map_flatMap,List.filterMap_flatMap,List.filterMap_map,
    List.map_map,Function.comp_def]
  apply flatMap_swap_of
  intro ha
  rw [(List.getElem_of_getElem? hP).choose_spec]
  change (D4.rows (swapRec P.recd k (toggle q.1))).filterMap _ = _
  rw [rows_swapRec]
  apply filterMap_modify_of
  intro hk
  rw [(List.getElem_of_getElem? hq).choose_spec]
  rfl

theorem scalar_toggle (Q : Quadrature d m) (L : Plan d) (p : Par) (w : Word d x.t)
    (θ : Fin x.t → Fin m) (c : List (Part d x.t)) (a k : ℕ) (r : RowD) :
    Copies.scalar Q L p x.P w θ (swap L x c a k r) = Copies.scalar Q L p x.P w θ c := by
  have he (i : Fin x.t) :
      ReplayScale.owners L p (swap L x c a k r) i = ReplayScale.owners L p c i :=
    flatMap_swap_of L x c a k r _ (fun _ => rfl)
  unfold Copies.scalar
  simp only [he]

end Invariance

theorem raw_neg (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
    (p : Par) (x : Instc d) (w : Word d x.t)
    (η : D6.Sample (plan hd Q ε h) p x) (A : D7.Cover (plan hd Q ε h) p x)
    (u : U3) (z v : ℂ) (θ : Fin x.t → Fin m)
    {c : List (Part d x.t)} {P : Part d x.t} {a k g : ℕ} {q : D4.Inc d} {b : Bool}
    (hc : c ∈ D4.decorate (plan hd Q ε h) p x w (c.map Part.hist))
    (ho : isOpt (plan hd Q ε h) p x c)
    (hP : c[a]? = some P) (hq : (D4.rows P.recd)[k]? = some q)
    (halt : q.1.alt = some (g,b)) :
    rawExact hd Q ε h p x w η A u z v θ (swap (plan hd Q ε h) x c a k (toggle q.1)) =
      -rawExact hd Q ε h p x w η A u z v θ c := by
  let L := plan hd Q ε h
  have hs := alt_short hc (List.mem_of_getElem? hP) (List.mem_of_getElem? hq) halt
  obtain ⟨_,_,he⟩ := row_self hc hP hq hs
  obtain ⟨hu,hz⟩ := grade_toggle L hP hq he
  have hop := opt_toggle ho hP hq
  have hb := block_neg L p x w hd η hq hs halt (ho P (List.mem_of_getElem? hP)).2.2.2
  unfold rawExact
  rw [hu,hz,outer_toggle L p w η A hP hq,darts_toggle L hP hq,scalar_toggle,
    stopped_blocks _ _ _ _ _ _ _ _ hop,stopped_blocks _ _ _ _ _ _ _ _ ho,swap,
    prod_modify _ _ _ _ hP hb,mul_neg,mul_neg,mul_neg,neg_mul]

/-! The first missing endpoint is canonical in the original row order.
Both members of its pair select the same endpoint. -/
section Misses
variable {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t}
variable {c : List (Part d x.t)} {a k : ℕ} {P : Part d x.t} {q : D4.Inc d} {g : ℕ} {b : Bool}

theorem connected_of_sites {rs rs' : List (Part d t)}
    (he : rs'.map (Fibre.sites L) = rs.map (Fibre.sites L)) (hc : CutConnected L rs) :
    CutConnected L rs' := by
  classical
  refine ⟨fun hx => hc.1 (by simpa [hx] using he.symm), fun Q hdj => ?_⟩
  let S := Fibre.footprint L (rs'.filter Q)
  let keep : Finset (Fin (t+1)) → Bool := fun T => decide (T ⊆ S)
  let J := keep ∘ Fibre.sites L
  have hJ : ∀ I ∈ rs', J I = Q I := by
    intro I hI
    cases hq : Q I with
    | true =>
      exact decide_eq_true (show Fibre.sites L I ⊆ S from fun s hs =>
        (mem_footprint_iff L _ s).mpr ⟨I,List.mem_filter.mpr ⟨hI,hq⟩,hs⟩)
    | false =>
      refine decide_eq_false fun hsub => ?_
      obtain ⟨s,hs⟩ := sites_nonempty L I
      exact disjoint_left.mp hdj (hsub hs)
        ((mem_footprint_iff L _ s).mpr ⟨I,List.mem_filter.mpr ⟨hI,by simp [hq]⟩,hs⟩)
  have h1 : (rs'.filter Q).map (Fibre.sites L) = (rs.filter J).map (Fibre.sites L) := by
    rw [List.filter_congr (fun I hI => (hJ I hI).symm)]
    simpa only [List.filter_map,J] using congrArg (List.filter keep) he
  have h2 : (rs'.filter fun I => !Q I).map (Fibre.sites L) =
      (rs.filter fun I => !J I).map (Fibre.sites L) := by
    rw [List.filter_congr (fun I hI => congrArg (!·) (hJ I hI).symm)]
    simpa only [List.filter_map,Function.comp_def,J] using
      congrArg (List.filter fun T => !keep T) he
  unfold Fibre.footprint at hdj
  rw [h1,h2] at hdj
  rcases hc.2 J hdj with hl | hr
  · left; simpa [hl] using h1
  · right; simpa [hr] using h2

def Miss (x : Instc d) (w : Word d x.t) (c : List (Part d x.t)) (n : ℕ) : Prop :=
  ∃ q, rowAt (x := x) c n.unpair.1 n.unpair.2 = some q ∧
    ∃ g b, q.1.alt = some (g,b) ∧ q.1.pos + g ∉ P7.Stretch.allMarks (permanents x.P w) c

theorem not_hits (hmis : ∃ n, Miss x w c n) : ¬ Hits (permanents x.P w) c := by
  rintro H
  obtain ⟨n,q,hq,g,b,halt,hm⟩ := hmis
  obtain ⟨I,hI,hr⟩ := Option.bind_eq_some_iff.mp hq
  exact hm (H I (List.mem_of_getElem? hI) q (List.mem_of_getElem? hr) _ _ halt).2

theorem miss_of_not_hits (hc : c ∈ D4.decorate L p x w (c.map Part.hist))
    (hv : validNF L x w c) (hh : ¬ Hits (permanents x.P w) c) : ∃ n, Miss x w c n := by
  by_contra hn
  apply hh
  intro I hI e he g' b' halt
  obtain ⟨a',ha⟩ := List.mem_iff_getElem?.mp hI
  obtain ⟨k',hk⟩ := List.mem_iff_getElem?.mp he
  have hm : e.1.pos + g' ∈ P7.Stretch.allMarks (permanents x.P w) c := by
    by_contra hnot
    apply hn
    exact ⟨Nat.pair a' k',e,by simp [rowAt,Nat.unpair_pair,ha,hk],g',b',halt,hnot⟩
  refine ⟨?_,hm⟩
  cases b' with
  | true => rfl
  | false =>
    have hg := (alt_range hc ha hk halt).1
    have hw := winOK_self hv ha hk
    rw [win_iff,disjoint_left] at hw
    exact False.elim (hw hm (by simp only [RowD.forbWin,halt,mem_Icc]; omega))

/-- A last issuer cannot have a finite endpoint in a surviving placement. -/
theorem final_none (hc : c ∈ D4.decorate L p x w (c.map Part.hist))
    {M : Finset ℕ} (hh : Hits M c) (hP : P ∈ c) (hq : q ∈ D4.rows P.recd)
    (hlast : ∀ i ∈ P7.Stretch.allMarks M c, i ≤ q.1.pos) :
    q.1.alt = none := by
  cases halt : q.1.alt with
  | none => rfl
  | some u =>
    obtain ⟨g',b'⟩ := u
    obtain ⟨a',ha⟩ := List.mem_iff_getElem?.mp hP
    obtain ⟨k',hk⟩ := List.mem_iff_getElem?.mp hq
    have hg := (alt_range hc ha hk halt).1
    have hle := hlast _ (hh P hP q hq g' b' halt).2
    omega

theorem rowAt_other (L : Plan d) (hP : c[a]? = some P)
    {a' k' : ℕ} (hne : a ≠ a' ∨ k ≠ k') (r : RowD) :
    rowAt (x := x) (swap L x c a k r) a' k' = rowAt (x := x) c a' k' := by
  unfold rowAt
  rw [getElem?_swap]
  split
  · rename_i he
    subst a'
    have hn := hne.resolve_left (not_not.mpr rfl)
    simp only [hP,Option.map_some,Option.bind_some]
    change (D4.rows (swapRec P.recd k r))[k']? = _
    rw [rows_swapRec,List.getElem?_modify]
    cases (D4.rows P.recd)[k']? <;> simp [hn]
  · rfl

theorem miss_eq (L : Plan d) (w : Word d x.t)
    (hP : c[a]? = some P) (hq : (D4.rows P.recd)[k]? = some q)
    (halt : q.1.alt = some (g,b)) :
    Miss x w (swap L x c a k (toggle q.1)) = Miss x w c := by
  have hm : P7.Stretch.allMarks (permanents x.P w) (swap L x c a k (toggle q.1)) =
      P7.Stretch.allMarks (permanents x.P w) c := by rw [P7.Stretch.allMarks,marks_swap]; rfl
  funext n
  unfold Miss
  simp only [hm]
  by_cases he : a ≠ n.unpair.1 ∨ k ≠ n.unpair.2
  · rw [rowAt_other L hP he]
  push Not at he
  rw [← he.1,← he.2,rowAt_swap]
  have hr : rowAt (x := x) c a k = some q := by simp [rowAt,hP,hq]
  cases b <;> simp [hr,swapInc,toggle,halt]

def partner (L : Plan d) (x : Instc d) (w : Word d x.t) (c : List (Part d x.t)) :=
  let n := least (Miss x w c)
  match rowAt (x := x) c n.unpair.1 n.unpair.2 with
  | none => c
  | some q => swap L x c n.unpair.1 n.unpair.2 (toggle q.1)

theorem partner_spec (hc : c ∈ D4.decorate L p x w (c.map Part.hist))
    (hmis : ∃ n, Miss x w c n) :
    ∃ (a k : ℕ) (P : Part d x.t) (q : D4.Inc d) (g : ℕ) (b : Bool),
      c[a]? = some P ∧ (D4.rows P.recd)[k]? = some q ∧
      q.1.alt = some (g,b) ∧ q.1.pos + g ∉ P7.Stretch.allMarks (permanents x.P w) c ∧
      partner L x w c = swap L x c a k (toggle q.1) ∧
      partner L x w (partner L x w c) = c ∧ ¬ Hits (permanents x.P w) (partner L x w c) := by
  obtain ⟨q',hr,g',b',halt,hm⟩ := least_spec hmis
  obtain ⟨P',hP,hq⟩ := Option.bind_eq_some_iff.mp hr
  have hs := alt_short hc (List.mem_of_getElem? hP) (List.mem_of_getElem? hq) halt
  have hself := (row_self hc hP hq hs).2.2
  refine ⟨_,_,_,_,_,_,hP,hq,halt,hm,?_,?_,?_⟩
  · simp only [partner,hr]
  · simp only [partner,hr,miss_eq L w hP hq halt,rowAt_swap,Option.map_some]
    change swap L x _ _ _ (toggle (toggle q'.1)) = c
    rw [(toggle_shape _).1,swap_swap,hself]
  · apply not_hits
    simp only [partner,hr,miss_eq L w hP hq halt]
    exact hmis

end Misses

theorem paired_zero {α β : Type} (u : Finset α) (f : α → ℂ) (record : α → β)
    (hr : Function.Injective record) (σ : β → β)
    (h : ∀ x ∈ u, ∃ y ∈ u, record y = σ (record x) ∧ σ (record y) = record x ∧ f y = -f x) :
    (∑ x ∈ u, f x) = 0 := by
  classical
  choose g hg h1 h2 hs using h
  have he : (∑ x ∈ u, -f x) = (∑ x ∈ u, f x) := by
    refine sum_bij g hg ?_ ?_ (fun x hx => (hs x hx).symm)
    · intro x hx y hy he
      apply hr
      rw [← h2 x hx,he,h2 y hy]
    · intro y hy
      exact ⟨g y hy,hg y hy,hr ((h1 _ _).trans (h2 y hy))⟩
  rw [sum_neg_distrib] at he
  exact CharZero.neg_eq_self_iff.mp he

section Clean
open Classical P16K P16K.V2CX P16K.P3acx

variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d) (w : Word d x.t)
local notation "L₀" => (plan hd Q ε h)
local notation "Γ" => (CutOptComp hd Q ε h p x w)

theorem tag_of_tags {r s : List (Part d x.t)}
    (he : s.map (tagsList (x := x)) = r.map (tagsList (x := x)))
    {P : Part d x.t} (hP : P ∈ s) {q : D4.Inc d} (hq : q ∈ D4.rows P.recd) :
    ∃ I ∈ r, ∃ e ∈ D4.rows I.recd, D4.short q.1 = D4.short e.1 ∧ q.1.term = e.1.term := by
  have hh : tagsList (x := x) P ∈ r.map (tagsList (x := x)) := by
    rw [← he]; exact List.mem_map_of_mem hP
  obtain ⟨I,hI,hI'⟩ := List.mem_map.mp hh
  have hh' : (D4.short q.1,q.1.term) ∈ tagsList (x := x) I := by
    rw [hI']; exact List.mem_map_of_mem hq
  obtain ⟨e,he,he'⟩ := List.mem_map.mp hh'
  exact ⟨I,hI,e,he,Prod.mk.inj he'.symm⟩

theorem clean_of_tags {γ γ' : Γ} (hg : γ ∈ cleanSet hd Q ε h p x w)
    (hl : γ'.1.1.2.length = γ.1.1.2.length)
    (he : γ'.1.1.2.map (tagsList (x := x)) = γ.1.1.2.map (tagsList (x := x))) :
    γ' ∈ cleanSet hd Q ε h p x w := by
  obtain ⟨hm,hn⟩ := mem_filter.mp hg
  have hm' : γ' ∈ multiOptComps hd Q ε h p x w :=
    mem_filter.mpr ⟨mem_univ _,hl.symm ▸ (mem_filter.mp hm).2⟩
  rw [correction_iff hd Q ε h p x w γ hm] at hn
  refine mem_filter.mpr ⟨hm',fun hh => hn ?_⟩
  rcases (correction_iff hd Q ε h p x w γ' hm').mp hh with
      ⟨P,hP,q,hq,ht⟩ | ⟨P,hP,q,hq,ht⟩
  · obtain ⟨I,hI,e,he,hs,ht'⟩ := tag_of_tags x he hP hq
    rw [hs,ht'] at ht
    exact .inl ⟨I,hI,e,he,ht⟩
  · obtain ⟨I,hI,e,he,_,ht'⟩ := tag_of_tags x he hP hq
    rw [ht'] at ht
    exact .inr ⟨I,hI,e,he,ht⟩

/-- Pair opposite signs at the first endpoint which misses all marks.
Membership in an arrow-defined family is invariant. -/
theorem clean_sum
    (η : D6.Sample L₀ p x) (A : D7.Cover L₀ p x)
    (F : List (Part d x.t) → Prop)
    (hF : ∀ r s : List (Part d x.t), r.map (fun I => (I.recd.base.tmark,I.recd.base.tgts)) =
      s.map (fun I => (I.recd.base.tmark,I.recd.base.tgts)) → (F r ↔ F s))
    (j : A3 × ℕ) :
    let S := ((cleanSet hd Q ε h p x w).filter (fun c => F c.1.1.2)).filter
      (fun c => Issue.grades hd Q ε h p x w c = j)
    (∑ c ∈ S, cutOptW hd Q ε h p x w η A 1 1 0 (firstOrder Q x.t) c) =
      ∑ c ∈ S.filter (fun c => Hits (permanents x.P w) c.1.1.2),
        cutOptW hd Q ε h p x w η A 1 1 0 (firstOrder Q x.t) c := by
  intro S
  let W := cutOptW hd Q ε h p x w η A 1 1 0 (firstOrder Q x.t)
  let H : Γ → Prop := fun c => Hits (permanents x.P w) c.1.1.2
  have hz : (∑ c ∈ S.filter (fun c => ¬ H c), W c) = 0 := by
    refine paired_zero _ _ (fun c : Γ => c.1.1)
      (fun _ _ he => Subtype.ext (Subtype.ext he))
      (fun r => (r.1,partner L₀ x w r.2)) ?_
    intro γ hg
    obtain ⟨hg,hh⟩ := mem_filter.mp hg
    obtain ⟨hg,hgrade⟩ := mem_filter.mp hg
    obtain ⟨hg,hfamily⟩ := mem_filter.mp hg
    obtain ⟨hdc,hv⟩ := ((P21.Occurrence.placed_mem L₀ p x w).mp γ.1.2).2.resolve_left γ.2.2.1
    obtain ⟨a',k',P',q',g',b',hP,hq,halt,hm,hpar,hinv,hnot⟩ :=
      partner_spec hdc (miss_of_not_hits hdc ((S1.valid_iff _).mp hv).1 hh)
    have hC := P7.altAgy.plan_Caux_ge1 hd Q ε h
    let γ' : Γ := ⟨⟨(γ.1.1.1,swap L₀ x γ.1.1.2 a' k' (toggle q'.1)),
      placed_toggle hC γ.1.2 hP hq halt hm⟩,opt_toggle γ.2.1 hP hq,
      connected_of_sites (sites_toggle L₀ hP hq) γ.2.2⟩
    have hs := alt_short hdc (List.mem_of_getElem? hP) (List.mem_of_getElem? hq) halt
    have hg' := grade_toggle L₀ hP hq (row_self hdc hP hq hs).2.2
    have he : Issue.grades hd Q ε h p x w γ' = Issue.grades hd Q ε h p x w γ :=
      Prod.ext hg'.1 hg'.2
    rw [hpar] at hinv hnot
    refine ⟨γ',mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨?_,?_⟩,he.trans hgrade⟩,hnot⟩,
      Prod.ext rfl hpar.symm, Prod.ext rfl hinv,?_⟩
    · exact clean_of_tags hd Q ε h p x w hg (length_swap _ _ _ _ _ _) (map_tags_toggle L₀ hP hq)
    · exact (hF _ _ (arrows_toggle L₀ hP hq)).mpr hfamily
    · exact raw_neg hd Q ε h p x w η A 1 1 0 (firstOrder Q x.t) hdc γ.2.1 hP hq halt
  exact ((sum_filter_add_sum_filter_not S H W).symm.trans (by rw [hz,add_zero]))

theorem clean_sum_all
    (η : D6.Sample L₀ p x) (A : D7.Cover L₀ p x) (j : A3 × ℕ) :
    let S := (cleanSet hd Q ε h p x w).filter (fun c => Issue.grades hd Q ε h p x w c = j)
    (∑ c ∈ S, cutOptW hd Q ε h p x w η A 1 1 0 (firstOrder Q x.t) c) =
      ∑ c ∈ S.filter (fun c => Hits (permanents x.P w) c.1.1.2),
        cutOptW hd Q ε h p x w η A 1 1 0 (firstOrder Q x.t) c := by
  have he := clean_sum hd Q ε h p x w η A (fun _ => True) (fun _ _ _ => Iff.rfl) j
  have hh (D : DecidablePred (fun _ : Γ => True)) :
      @Finset.filter Γ (fun _ => True) D (cleanSet hd Q ε h p x w) = cleanSet hd Q ε h p x w := by
    exact @Finset.filter_true_of_mem Γ (fun _ => True) D (cleanSet hd Q ε h p x w)
      (fun _ _ => trivial)
  dsimp only at he
  rw [hh] at he
  exact he

end Clean

end CritFPTAS.CA1V2J.P16.P16K3.Multi.B22
end
