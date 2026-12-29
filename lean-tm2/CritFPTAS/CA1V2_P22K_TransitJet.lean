import CritFPTAS.CA1V2_P22K_TransitClock
import CritFPTAS.CA1V2_P7_Slots
import CritFPTAS.CA1V2_P22K_TransitSuccess

/-! # P22K. Recovering both orientations of jet twins from genuine placements

The time permutation can move different parts in different directions. Each
part's work list supplies the correct shift for the stretch and the terminal,
including all working intervals. Only the local row positions need a clock
comparison. The row's word and its tie name refer back to the local marks.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P22.K.A1.P2.Transit
open Finset AH AH.N ReadoutAsm CA2 SC.Phi P21 SC.Phi.N.lemmaB_inj_aux
open private P16.altAgy.W2.block_bounds_of_group from CritFPTAS.CA1V2_P16_alt_agy_W2Decor
open private P7.row_project from CritFPTAS.CA1V2_P7_Address
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
variable {d m t k : ℕ} {L : Plan d} {p : Par} {x : Instc d}
  {v w : Word d x.t} {q : D11.Record L p x} {σ : Equiv.Perm ℕ}

namespace Jet

private def Named (u : RowX d) : Prop := ∀ n, u.nm = some n → n.tr = u.wd

private theorem named_side {a : CA2.Replay d x.t} {u : WWord d} {r : Role}
    {b : Side d} {z : D4.Inc d} (hz : z ∈ D4.sideMenu L x v a u r b) : Named z.2 := by
  unfold D4.sideMenu at hz
  split at hz
  · obtain ⟨_,_,h⟩ := List.mem_flatMap.mp hz
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp h
    intro n hn
    cases hn
    rfl
  · contradiction

private theorem named_back {a : CA2.Replay d x.t} {s : Fin d} {l : List (D4.Inc d)}
    (hl : l ∈ D4.terminalRows L x v a s) {z : D4.Inc d} (hz : z ∈ l) : Named z.2 := by
  unfold D4.terminalRows at hl
  split at hl
  · simp at hl
    simp [hl] at hz
  · split at hl
    · obtain ⟨_,h,rfl⟩ := List.mem_map.mp hl
      cases List.mem_singleton.mp hz
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp h
      intro n hn
      cases hn
    · obtain ⟨_,h,rfl⟩ := List.mem_map.mp hl
      cases List.mem_singleton.mp hz
      exact named_side h
    · obtain ⟨a,ha,hm⟩ := List.mem_flatMap.mp hl
      obtain ⟨b,hb,h⟩ := List.mem_filterMap.mp hm
      split at h
      · cases h
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
        rcases hz with rfl | rfl
        · exact named_side ha
        · exact named_side hb
      · contradiction
    · contradiction

private theorem named_arrows {ds : List (D4.Declaration x.V)} {rs : List (D4.Inc d)}
    {z z' : D4.Inc d} (hz : z' ∈ D4.arrows x v ds rs z) (h : Named z.2) : Named z'.2 := by
  unfold D4.arrows at hz
  split at hz
  · obtain ⟨a,_,ha⟩ := List.mem_filterMap.mp hz
    unfold D4.matchInput at ha
    obtain ⟨⟨_,_⟩,_,ha⟩ := Option.bind_eq_some_iff.mp ha
    obtain ⟨⟨_,_⟩,_,ha⟩ := Option.bind_eq_some_iff.mp ha
    obtain ⟨_,_,ha⟩ := Option.bind_eq_some_iff.mp ha
    cases ha
    exact h
  split at hz
  · split at hz
    · obtain ⟨a,_,ha⟩ := List.mem_filterMap.mp hz
      unfold D4.land at ha
      obtain ⟨_,_,ha⟩ := Option.bind_eq_some_iff.mp ha
      obtain ⟨⟨_,_⟩,_,ha⟩ := Option.bind_eq_some_iff.mp ha
      cases ha
      exact h
    · contradiction
  rw [List.mem_singleton.mp hz]
  exact h

private structure Shape (L : Plan d) (p : Par) (I : Part d t) : Prop where
  wf : WF4 L.block t I.recd
  pad : P16.altAgy.W2.InPad L I
  nonempty : I.hist.work ≠ []
  cd : ∀ u ∈ D4.stretch I.hist, u.st.cdPiv.isSome = true
  str : I.recd.base.str = (D4.stretch I.hist).map WWord.toRec
  piv : I.recd.base.strPiv = (D4.stretch I.hist).map fun u => u.st.cdPiv.getD 0
  term : I.recd.base.term = D4.termRec p.R I.hist.src (D4.terminal I.hist)
  mark : I.recd.base.tmark = D4.mark (D4.terminal I.hist)
  named : ∀ z ∈ D4.rows I.recd, Named z.2
  intrinsic : I.intrinsic = I.recd.base.udeg
  cost : I.cost = I.recd.base.cost L.block.toV1
  aux : I.aux = I.recd.base.aux

private theorem of_placement (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    {c : D11.Parts x} (hc : c ∈ D8.placements L p x v)
    {I : Part d x.t} (hi : I ∈ c) : Shape L p I := by
  have hwf := ((P7.valid_of_placement L p x v hc (List.ne_nil_of_mem hi)).1 I hi).1
  rw [← Occurrence.placed_map] at hc
  obtain ⟨⟨i,u⟩,hz,rfl⟩ := List.mem_map.mp hc
  have hpad := P16.altAgy.W2.inPad_of_placed hr hg hz hi
  obtain ⟨⟨hj,hs⟩,ha⟩ := (Occurrence.placed_mem L p x v).mp hz
  obtain ⟨bs,hbs,hL⟩ := Occurrence.layout_of_split (P3.perm_bound x v) hj hs
  have hm : I.hist ∈ u.map Part.hist := List.mem_map_of_mem hi
  rw [show u.map Part.hist = _ from hL] at hm
  obtain ⟨B,hB,he⟩ := List.mem_map.mp hm
  have hf := Slice.final_mem hj
  have hinv := (P3.layer_valid p x L v (n := rounds L p x (permanents x.P v)) hr hg hf).1
  have hcd := (P16.altAgy.W2.block_bounds_of_group _ _ []
    (P3.separated hinv.gap hinv.lohi) hinv.lohi (fun u hu => (hinv.pos u hu).2)
    (by simp) (by simp) (by simp) hbs B hB).1
  have hst : D4.stretch I.hist = B.stretch := by
    rw [← he]
    change SC.Phi.words (B.stretch.map Item.wd ++ [B.terminal]).dropLast = _
    rw [List.dropLast_concat]
    simp [SC.Phi.words,List.filterMap_map]
  have hne : I.hist.work ≠ [] := by
    rw [← he]
    simp [D4.restrictTo,D4.Block.work]
  have hd := (ha.resolve_left (List.ne_nil_of_mem hi)).1
  obtain ⟨fs,hfs,h⟩ := List.mem_flatMap.mp hd
  obtain ⟨wired,hw,he'⟩ := List.mem_filterMap.mp h
  dsimp only at he'
  split at he'
  · rw [← Option.some.inj he'] at hi
    obtain ⟨G,hG,rfl⟩ := List.mem_map.mp hi
    obtain ⟨F,hF,hG⟩ := P7.component_mem hw hG
    obtain ⟨qs,hqs,rfl⟩ := List.mem_map.mp hG
    obtain ⟨a,_,hF⟩ := P7.component_mem hfs hF
    obtain ⟨s,_,hs⟩ := List.mem_flatMap.mp hF
    obtain ⟨front,hfront,hf⟩ := List.mem_flatMap.mp hs
    obtain ⟨back,hback,rfl⟩ := List.mem_map.mp hf
    refine ⟨hwf,hpad,hne,by rw [hst]; exact hcd,rfl,rfl,rfl,rfl,?_,rfl,rfl,rfl⟩
    intro z hz
    change z ∈ D4.rows (D4.project (D4.skeleton p.R a s) qs) at hz
    rw [P7.row_project] at hz
    obtain ⟨r,hr,har⟩ := P7.component_mem hqs hz
    apply named_arrows har
    change r ∈ D4.rows (D4.project (D4.skeleton p.R a s) (front ++ back)) at hr
    rw [P7.row_project] at hr
    rcases List.mem_append.mp hr with hr | hr
    · unfold D4.stopMenus at hfront
      obtain ⟨_,_,h⟩ := P7.component_mem hfront hr
      unfold D4.stopped at h
      dsimp only at h
      split at h
      · obtain ⟨_,_,rfl⟩ := List.mem_map.mp h
        intro n hn
        cases hn
      · contradiction
    · exact named_back hback hr
  · contradiction

private theorem rid_inv (d : ℕ) (σ : Equiv.Perm ℕ) (n : ℕ) : rid d σ.symm (rid d σ n) = n := by
  have hd : 0 < d + 5 := by omega
  have hn := Nat.mod_lt n hd
  unfold rid
  rw [Nat.mul_add_mod_of_lt hn, Nat.mul_comm (σ (n / (d+5))) (d + 5), Nat.mul_add_div hd,
    Nat.div_eq_of_lt hn, Nat.add_zero, Equiv.symm_apply_apply, Nat.mul_comm, Nat.div_add_mod]

private theorem undo (σ : Equiv.Perm ℕ) (I : IRec2 d) : recd σ.symm (recd σ I) = I := by
  have sp : span σ.symm ∘ span σ = id := by funext z; simp [span]
  have rt : recTime σ.symm ∘ (recTime (d := d) σ) = id := by
    funext r
    simp [recTime,List.map_map,sp]
  have pc : paired σ.symm ∘ paired σ = id := by funext i; simp [paired]
  have rd : row σ.symm ∘ row σ = id := by
    funext r
    simp [row,Option.map_map,pc,Function.comp_def]
  have ot (o : OutK) : outTime σ.symm (outTime σ o) = o := by cases o <;> simp [outTime]
  have rr : rx σ.symm ∘ (rx (d := d) σ) = id := by
    funext r
    simp [rx,Option.map_map,Function.comp_def,ot,rid_inv]
  have ss : σ.symm ∘ σ = id := by funext n; simp
  simp only [recd,base,List.map_map,ss,Equiv.symm_apply_apply,rt,rd,rr,List.map_id,
    show recTime σ.symm (recTime σ I.base.term) = I.base.term from congrFun rt _]

private theorem first (σ : Equiv.Perm ℕ) (I : IRec d) : (base σ I).first = σ I.first := by
  simp only [IRec.first,base]
  cases I.str <;> rfl

private theorem stretch_shift {a b : CA2.Replay d t}
    (h : b.work = a.work.map (shI k)) : D4.stretch b = (D4.stretch a).map (shW k) := by
  unfold D4.stretch
  rw [h, ← List.map_dropLast]
  generalize a.work.dropLast = l
  induction l with
  | nil => rfl
  | cons z l ih => cases z <;> simp [SC.Phi.words,shI] at * <;> exact ih

private theorem terminal_shift {a b : CA2.Replay d t}
    (hne : a.work ≠ []) (h : b.work = a.work.map (shI k)) :
    D4.terminal b = shI k (D4.terminal a) := by
  unfold D4.terminal
  rw [h,List.getLast?_map]
  cases he : a.work.getLast? with
  | none => exact (hne (List.getLast?_eq_none_iff.mp he)).elim
  | some z => rfl

private theorem mark_shift (k : ℕ) (z : Item d) : D4.mark (shI k z) = D4.mark z + k := by
  cases z with
  | ob => rfl
  | wd u =>
    simp only [shI,D4.mark,shW_st,shSt_cdPiv,shW_s]
    cases u.st.cdPiv <;> rfl

private theorem term_shift (R : ℕ) (s s' : CA2.Source d t) (z : Item d)
    (hd : (D4.termRec R s' (shI k z)).deg = (D4.termRec R s z).deg) :
    D4.termRec R s' (shI k z) = shR k (D4.termRec R s z) := by
  cases z with
  | wd => rfl
  | ob lo hi att =>
    simp only [D4.termRec,shI,D4.wallRec] at hd
    simp only [D4.termRec,shI,D4.wallRec,shR,List.map_map,List.flatMap_map,hd]
    rfl

private theorem ridge (n : ℕ) (h : σ (n / (d+5)) = n / (d+5) + k) :
    rid d σ n = n + k * (d+5) := by
  unfold rid
  rw [h,Nat.add_mul,Nat.add_right_comm,Nat.mul_comm _ (d+5),Nat.div_add_mod]

private theorem word_mark {I : IRec2 d} {K : PhiConst2} {z : D4.Inc d}
    (hw : WF4 K t I) (hz : z ∈ D4.rows I) : z.2.wd ∈ I.base.marks := by
  have hc := hw.2.2.2.2.2.2.2.2.1 z hz
  rw [hc.2.2.2.2.2.2,IRec.rowWord]
  split
  · rename_i q hq
    exact mem_insert_of_mem (List.mem_toFinset.mpr
      (List.of_mem_zip (List.mem_of_find?_eq_some hq)).2)
  · exact mem_insert_self _ _

private theorem rx_shift {I : Part d t} (A : Shape L p I)
    (hp : ∀ r ∈ I.recd.base.rows, σ r.pos = r.pos + k)
    (hm : ∀ i ∈ I.recd.base.marks, σ i = i + k) :
    (I.recd.rx.map (rx σ)).map rxCore = (I.recd.rx.map (rxShift k)).map rxCore := by
  rw [List.map_map,List.map_map]
  apply List.map_congr_left
  intro u hu
  have hs : (D4.rows I.recd).map Prod.snd = I.recd.rx := List.map_snd_zip A.wf.1.le
  rw [← hs] at hu
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hu
  have hw := hm _ (word_mark A.wf hz)
  have hr : rid d σ z.2.rid = z.2.rid + k * (d+5) := by
    apply ridge
    rw [A.pad.rid_div z hz]
    exact hp _ (List.of_mem_zip hz).1
  have hn : z.2.nm.map (fun n => {n with tr := σ n.tr}) = z.2.nm.map (nameShift k) := by
    cases he : z.2.nm with
    | none => rfl
    | some n =>
      have ht := A.named z hz n he
      simp only [Option.map_some,nameShift,ht,hw]
  have ho : outCore (outTime σ z.2.out) = outCore (outShift k z.2.out) := by
    cases z.2.out <;> rfl
  simp only [Function.comp_apply,rx,rxShift,rxCore,hr,hw,hn,ho]

private theorem cost {I : IRec d} {K : PhiConst}
    (hg : 1 ≤ K.g) (hf : ell0 ≤ I.first ∨ I.tkind = .wall)
    (he : σ I.first = I.first + k) (ht : σ I.tmark = I.tmark + k)
    (hl : σ I.last = I.last + k) :
    (base σ I).cost K = I.cost K := by
  have h1 : (base σ I).lCont = I.lCont := by
    simp only [IRec.lCont,base,List.map_map]
    rfl
  have h2 : ((base σ I).rows.map RowD.kappa).sum = (I.rows.map RowD.kappa).sum := by
    simp only [base,List.map_map]
    rfl
  have h3 : (base σ I).rows.length = I.rows.length := List.length_map _
  have h4 : (base σ I).last = I.last + k := hl
  have h5 : (base σ I).udeg = I.udeg := rfl
  have h6 : (base σ I).dec = I.dec := rfl
  have h7 : (base σ I).tkind = I.tkind := rfl
  have h8 : (base σ I).tmark = σ I.tmark := rfl
  rw [IRec.cost,IRec.cost,h1,h2,h3,h5,h6,h7,h8,first,he,ht]
  split_ifs with h
  · rw [Nat.add_right_comm I.tmark,Nat.add_sub_add_right]
  · have hF := hf.resolve_right h
    simp only [IRec.pad,padIv,Nat.card_Icc,first,he,h4,ell0] at hF ⊢
    omega

private theorem oriented {I J : Part d t} (hg : 1 ≤ L.block.g)
    (A : Shape L p I) (B : Shape L p J) (hs : HistShift k I.hist J.hist)
    (he : J.recd = recd σ I.recd)
    (hf : σ I.recd.base.first = I.recd.base.first + k)
    (hp : ∀ r ∈ I.recd.base.rows, σ r.pos = r.pos + k) : JetTwin k I J := by
  have hw := stretch_shift hs.work
  have hz := terminal_shift A.nonempty hs.work
  have hstr : I.recd.base.str.map (recTime σ) = I.recd.base.str.map (shR k) := by
    change (recd σ I.recd).base.str = _
    rw [← he,B.str,A.str,hw,List.map_map,List.map_map]
    rfl
  have hpiv : I.recd.base.strPiv.map σ = I.recd.base.strPiv.map (· + k) := by
    change (recd σ I.recd).base.strPiv = _
    rw [← he,B.piv,A.piv,hw,List.map_map,List.map_map]
    refine List.map_congr_left fun u hu => ?_
    obtain ⟨i,hi⟩ := Option.isSome_iff_exists.mp (A.cd u hu)
    simp only [Function.comp_apply,shW_st,shSt_cdPiv,hi,Option.map_some,Option.getD_some]
  have ht : σ I.recd.base.tmark = I.recd.base.tmark + k := by
    change (recd σ I.recd).base.tmark = _
    rw [← he,B.mark,A.mark,hz,mark_shift]
  have hm : ∀ i ∈ I.recd.base.marks, σ i = i + k := by
    intro i hi
    rcases mem_insert.mp hi with rfl | hi
    · exact ht
    · exact List.map_inj_left.mp hpiv _ (List.mem_toFinset.mp hi)
  have hterm : recTime σ I.recd.base.term = shR k I.recd.base.term := by
    have hd : J.recd.base.term.deg = I.recd.base.term.deg := by rw [he]; rfl
    change (recd σ I.recd).base.term = _
    rw [← he,B.term,A.term,hz]
    apply term_shift
    rwa [B.term,A.term,hz] at hd
  have hl : σ I.recd.base.last = I.recd.base.last + k := congrArg SC.Phi.Rec.e hterm
  have hrows : (I.recd.base.rows.map (row σ)).map rowCore =
      (I.recd.base.rows.map (rowShift k)).map rowCore := by
    rw [List.map_map,List.map_map]
    refine List.map_congr_left fun r hr => ?_
    simp only [Function.comp_apply,row,rowShift,rowCore,hp _ hr]
  refine ⟨hs.src,hs.work,hs.fixed,hs.blockers,hs.steps,?_,?_,?_,?_⟩
  · simp only [he,recdCore,recdShift,irecShift,recd,base,hstr,hpiv,hterm,ht,hrows,
      rx_shift A hp hm]
  · rw [B.intrinsic,A.intrinsic,he]; rfl
  · rw [B.cost,A.cost,he]
    exact cost (K := L.block.toV1) hg A.wf.2.1 hf ht hl
  · rw [B.aux,A.aux,he]; rfl

end Jet

/-- The local report and the genuine replay supply both orientations of the twin pair. -/
theorem jet_proof {d m : ℕ} {hd : 2 ≤ d} {Q : Quadrature d m} {ε : ℝ} {h : 0 < ε}
    {p : Par} {x : Instc d} {v w : Word d x.t}
    {q : D11.Record (plan hd Q ε h) p x} {σ : Equiv.Perm ℕ} {c : D11.Parts x}
    (hok : OK (plan hd Q ε h).K ε p x) (P : Pass (plan hd Q ε h) p x v w q σ)
    (hc : c ∈ D8.placements (plan hd Q ε h) p x w)
    ⦃I⦄ (hI : I ∈ q.parts) ⦃J⦄ (hJ : J ∈ c) (R : Rel σ I J) :
    TwinPair Q (plan hd Q ε h) p x v w I J ∧ I.cost = J.cost ∧ I.aux = J.aux := by
  let L := plan hd Q ε h
  have hr : 1 ≤ p.R := hok.1
  have hg : 2 ≤ L.block.g := le_trans (by decide : 2 ≤ 6) (le_max_left _ _)
  have hg' : 1 ≤ L.block.g := by omega
  have hv := placement_of_records L p x P.record
  have A := Jet.of_placement hr hg hv hI
  have B := Jet.of_placement hr hg hc hJ
  have hf : I.recd.base.first ≤ I.recd.base.last := A.wf.2.2.1
  have hl := A.wf.last_le hg'
  have he : J.recd.base.first = σ I.recd.base.first := by
    rw [R.recEq]
    exact Jet.first σ I.recd.base
  obtain ⟨hσ,heq,_⟩ := P.window (i := I.recd.base.first) hg' hI (by omega) (by omega)
  have hvtx : D6.vertex x v I.recd.base.first = D6.vertex x w (σ I.recd.base.first) :=
    congrArg Prod.fst heq
  have hp : ∀ r ∈ I.recd.base.rows,
      σ r.pos + I.recd.base.first = σ I.recd.base.first + r.pos := by
    intro r hr'
    have hm : (D4.rows I.recd).map Prod.fst = I.recd.base.rows :=
      List.map_fst_zip A.wf.1.symm.le
    rw [← hm] at hr'
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hr'
    have ht := (P7.placement_info L p x v hr hg hv hI hz).2.1
    obtain ⟨h₁,h₂⟩ := (coverLocal_of_placement L p x v hr hg hv hI).rows _ hz
    have h₂' : z.1.pos ≤ I.recd.base.last + 2 * L.block.g + 1 :=
      (h₂.trans (Nat.sub_le _ _)).trans (by omega)
    exact (P.window (i := z.1.pos) hg' hI (by omega) (le_min ht h₂')).2.2.1
  have hs : SucceedTogether Q L p x v w I J := fun f =>
    iff_of_true (success_proof hd Q ε h p x hok v q.parts hv I hI (prio x v f))
      (success_proof hd Q ε h p x hok w c hc J hJ (prio x w f))
  rcases R.hist with ⟨k,hk,hist⟩ | ⟨k,hk,hist⟩
  · have ht := Jet.oriented hg' A B hist R.recEq hk (fun r hr => by have := hp r hr; omega)
    exact ⟨⟨Or.inl ⟨k,⟨_,hσ,by omega,hvtx.symm⟩,ht⟩,hs⟩,ht.cost.symm,ht.aux.symm⟩
  · have hr' : I.recd = recd σ.symm J.recd := by rw [R.recEq,Jet.undo]
    have hf' : σ.symm J.recd.base.first = J.recd.base.first + k := by
      rw [he,Equiv.symm_apply_apply]
      exact hk
    have ht := Jet.oriented hg' B A hist hr' hf' (by
      intro r hr
      rw [R.recEq] at hr
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hr
      change σ.symm (σ u.pos) = σ u.pos + k
      rw [Equiv.symm_apply_apply]
      have := hp u hu
      omega)
    have ha : Anchored x w v J k := ⟨I.recd.base.first,hf.trans hl,by omega,by rw [he,hvtx]⟩
    exact ⟨⟨Or.inr ⟨k,ha,ht⟩,hs⟩,ht.cost,ht.aux⟩

#print axioms jet_proof

end CritFPTAS.CA1V2J.P22.K.A1.P2.Transit
end
