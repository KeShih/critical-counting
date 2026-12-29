import CritFPTAS.CA1V2_P16_alt_agy_W2_Cut
import CritFPTAS.CA1V2_P7K_S1_1d_Geo
import CritFPTAS.CA1V2_P7K_S6_b_Frame
import CritFPTAS.CA1V2_P16K3_ArrowContext

/-! The outgoing arrow of an actual optional record.  The unique non-stop
row is at the terminal mark.  Its receiver is identified by the terminal
mark of a record, even when the contact is on that record's stretch. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.Arrow
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words P7K P16 altAgy
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
variable {d t : ℕ}

def Terminal (I : IRec2 d) (q : D4.Inc d) : Prop :=
  q ∈ D4.rows I ∧ q.1.ch ≠ .stop

section Frame
variable {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t}
  {c : List (Part d x.t)} {I J : Part d x.t} {q : D4.Inc d}

theorem keep_front {ds : List (D4.Declaration x.V)} {rs : List (D4.Inc d)}
    {front ys : List (D4.Inc d)}
    (hy : List.Forall₂ (fun b a => a ∈ D4.arrows x w ds rs b) front ys)
    (hs : ∀ q ∈ front, q.1.ch = .stop) : ys = front := by
  induction hy with
  | nil => rfl
  | cons hu _ ih =>
    have hc := hs _ List.mem_cons_self
    simp [D4.arrows,D4.demand,hc] at hu
    exact congrArg₂ List.cons hu (ih fun a ha => hs a (List.mem_cons_of_mem _ ha))

theorem split_rows (hd : c ∈ D4.decorate L p x w (c.map Part.hist))
    (hI : I ∈ c) (hk : I.recd.base.tkind = .D) :
    ∃ front ∈ D4.product (D4.stopMenus L x w I.recd.base), ∃ q,
      D4.rows I.recd = front ++ [q] ∧
      ∃ q₀ ∈ D4.atSlot L x w I.recd.base.tmark I.recd.base.tmark none I.recd.base.tslot,
        S3w.Same q₀ q := by
  obtain ⟨fs, wired, hf, hw, -, he⟩ := S1.mem_decorate.mp hd
  rw [he] at hI
  obtain ⟨G,hG,rfl⟩ := List.mem_map.mp hI
  obtain ⟨F,hF,hwF⟩ := S3w.forall₂_mem hw hG
  obtain ⟨H,_,hfH⟩ := S3w.forall₂_mem hf hF
  obtain ⟨qs,hqs,rfl⟩ := S1.mem_wire.mp hwF
  obtain ⟨s,-,front,hfront,back,hback,rfl⟩ := S1.mem_frames.mp hfH
  change D4.kind (D4.terminal H) = .D at hk
  obtain ⟨v,htv⟩ : ∃ v, D4.terminal H = .wd v := by
    cases ht : D4.terminal H with
    | wd v => exact ⟨v,rfl⟩
    | ob => rw [ht] at hk; contradiction
  rw [htv] at hk
  obtain ⟨i,hi⟩ : ∃ i, v.st = .CD i := by
    cases ht : v.st <;> simp [D4.kind,kindOf,ht] at hk ⊢
  have hm : D4.mark (D4.terminal H) = i := by simp [htv,D4.mark,hi,WSt.cdPiv]
  simp only [D4.terminalRows,htv,hi] at hback
  obtain ⟨q₀,hq₀,rfl⟩ := List.mem_map.mp hback
  dsimp only at hqs
  rw [S1.rows_project] at hqs
  obtain ⟨ys,zs,hq,hy,hz⟩ := S6.MP.forall₂_append_split (S3w.product_map_iff.mp hqs)
  obtain ⟨q,hz,ha⟩ : ∃ q, zs = [q] ∧ S3w.Same q₀ q := by
    cases hz with
    | cons ha hz => cases hz; exact ⟨_,rfl,S3w.arrows_same ha⟩
  have hy' := keep_front hy (S1.stop_of_front hfront)
  refine ⟨front,hfront,q,?_,q₀,?_,ha⟩
  · exact (S1.rows_project (D4.project (D4.skeleton p.R H s) (front ++ [q₀])).base qs).trans (by rw [hq,hy',hz])
  · change q₀ ∈ D4.atSlot L x w (D4.mark (D4.terminal H)) (D4.mark (D4.terminal H)) none s
    rwa [hm]

theorem Context.unique_terminal (hc : Context L p x w c) (ho : isOpt L p x c) (hI : I ∈ c) :
    ∃! q, Terminal I.recd q := by
  have hd := hc.decorate (List.ne_nil_of_mem hI)
  obtain ⟨front,hf,q,hr,q₀,hq₀,hq⟩ := split_rows hd hI (ho _ hI).1
  have hn : q.1.ch ≠ .stop := by
    rw [hq.ch]
    rcases (S1.D1.atSlot_legs hq₀).2.2.2 with ⟨h,_⟩|⟨_,_,⟨h|h,_⟩|⟨h,_⟩⟩ <;> rw [h] <;> decide
  refine ⟨q,⟨by rw [hr]; exact List.mem_append_right _ List.mem_cons_self,hn⟩,?_⟩
  rintro y ⟨hy,hny⟩
  rw [hr] at hy
  rcases List.mem_append.mp hy with h | h
  · exact (hny (S1.stop_of_front hf y h)).elim
  exact List.mem_singleton.mp h

theorem Context.terminal_shape (hc : Context L p x w c) (ho : isOpt L p x c) (hI : I ∈ c)
    (hq : Terminal I.recd q) :
    q.1.pos = I.recd.base.tmark ∧ q.1.slot = some I.recd.base.tslot.val ∧ q.2.nm = none ∧
      (q.1.ch = .fore ∧ q.1.legs = [] ∨
       ∃ path ∈ D4.arms x w I.recd.base.tmark I.recd.base.tslot false,
        ((q.1.ch = .phys ∨ q.1.ch = .aux) ∧ q.1.legs = [path.map ConcreteC.vEnc] ∨
         q.1.ch = .mat ∧ (q.1.legs = [path.map ConcreteC.vEnc] ∨
           ∃ path' ∈ D4.arms x w I.recd.base.tmark I.recd.base.tslot true,
             q.1.legs = [path.map ConcreteC.vEnc,path'.map ConcreteC.vEnc] ∧
             D4.undart x (q.1.matIO.getD (0,0)).2 ∉
               SC.Cover.incTags x.P.GS (path.getLast?.getD x.P.root)))) := by
  have hd := hc.decorate (List.ne_nil_of_mem hI)
  obtain ⟨front,hf,y,hr,q₀,hq₀,hy⟩ := split_rows hd hI (ho _ hI).1
  have hm := hq.1
  rw [hr] at hm
  rcases List.mem_append.mp hm with h | h
  · exact (hq.2 (S1.stop_of_front hf q h)).elim
  have hqy := List.mem_singleton.mp h
  subst y
  rw [hy.pos,hy.slot,hy.nm,hy.ch,hy.legs,hy.matIO]
  obtain ⟨hs,hp,hn,h⟩ := S1.D1.atSlot_legs hq₀
  exact ⟨hp,hs,hn,h⟩

theorem no_tgt {K : PhiConst2} {I : IRec2 d} (hf : WF4 K t I)
    (hq : q ∈ D4.rows I) (hn : q.1.ch = .fore ∨ q.1.ch = .stop) : q.1.tgt = none := by
  obtain ⟨hout,hmat,hsc,_⟩ := hf.2.2.2.2.2.2.2.2.1 q hq
  apply hout.mp
  cases he : q.2.out with
  | none => rfl
  | mat =>
    have h := hmat.mp he
    rcases hn with h'|h' <;> rw [h] at h' <;> contradiction
  | _ =>
    have h := hsc.mp (by simp [he])
    rcases hn with h'|h' <;> simp [h'] at h

theorem Context.target_iff (hc : Context L p x w c) (ho : isOpt L p x c)
    (hI : I ∈ c) (hq : Terminal I.recd q) (j : ℕ) :
    j ∈ I.recd.base.tgts ↔ q.1.tgt = some j := by
  have hf := hc.wf _ hI
  constructor
  · intro hj
    obtain ⟨r,hr,he⟩ := List.mem_filterMap.mp (List.mem_toFinset.mp hj)
    rw [← S3w.rows_fst hf.1] at hr
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hr
    have hn : y.1.ch ≠ .stop := fun hs => by rw [no_tgt hf hy (.inr hs)] at he; contradiction
    have hye : y = q := (hc.unique_terminal ho hI).unique ⟨hy,hn⟩ hq
    rwa [← hye]
  · intro he
    exact List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨_,(List.of_mem_zip hq.1).1,he⟩)

theorem Context.card_tgts (hc : Context L p x w c) (ho : isOpt L p x c)
    (hI : I ∈ c) : I.recd.base.tgts.card ≤ 1 := by
  obtain ⟨q,hq,_⟩ := hc.unique_terminal ho hI
  exact card_le_one.mpr fun a ha b hb => Option.some.inj
    (((hc.target_iff ho hI hq a).mp ha).symm.trans ((hc.target_iff ho hI hq b).mp hb))

theorem Context.mark_inj (hc : Context L p x w c) (hI : I ∈ c) (hJ : J ∈ c)
    (he : I.recd.base.tmark = J.recd.base.tmark) : I = J := by
  have hv := hc.valid (List.ne_nil_of_mem hI)
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hI
  obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hJ
  exact congrArg c.get (hv.2.2.2.2.2.2.2.2.1 i (mem_univ _) j (mem_univ _) he)

theorem Context.classify (hc : Context L p x w c) (ho : isOpt L p x c) (hI : I ∈ c)
    (hq : Terminal I.recd q) :
    (q.1.ch = .fore ∧ q.1.legs = [] ∧ q.1.tgt = none ∧ I.recd.base.tgts = ∅) ∨
    ∃! J, J ∈ c ∧ q.1.tgt = some J.recd.base.tmark ∧ I.recd.base.tgts = {J.recd.base.tmark} ∧
      ((q.1.ch = .mat ∧ I ≠ J ∧
        ∃ y, Terminal J.recd y ∧ y.1.ch = .mat ∧ q.2.rcv = some y.2.rid ∧
          D4.unshifted L.block x w q.1.pos y.1.pos (D4.testLeg q.1) (D4.mainLeg y.1) ∧
          ∃ a b e, q.1.matIO = some (a,e) ∧ y.1.matIO = some (e,b)) ∨
       ((q.1.ch = .phys ∨ q.1.ch = .aux) ∧
          (∃ path ∈ D4.arms x w I.recd.base.tmark I.recd.base.tslot false,
            q.1.legs = [path.map ConcreteC.vEnc]) ∧ D4.scalarTest L x w I.recd J.recd q ∧
          (I = J → q.2.out = .dstr I.recd.base.tmark ∧ I.recd.base.str ≠ []))) := by
  have hv := hc.narrow (List.ne_nil_of_mem hI)
  have hf := hc.wf _ hI
  rcases (hc.terminal_shape ho hI hq).2.2.2 with ⟨h,h'⟩ | ⟨path,hp,hs⟩
  · have hn := no_tgt hf hq.1 (.inl h)
    exact .inl ⟨h,h',hn,eq_empty_iff_forall_notMem.mpr (fun j hj => by
      have := (hc.target_iff ho hI hq j).mp hj
      rw [hn] at this; contradiction)⟩
  have hshort : D4.short q.1 = true := by
    rcases hs with ⟨h|h,_⟩ | ⟨h,_⟩ <;> simp [D4.short,h]
  obtain ⟨J,hJ,ht,-,hfilt⟩ := hc.target hI hq.1 hshort
  have heq : I.recd.base.tgts = {J.recd.base.tmark} := by
    ext j
    rw [hc.target_iff ho hI hq,ht,Option.some.injEq,mem_singleton,eq_comm]
  have hself (e : I = J) : q.2.out = .dstr I.recd.base.tmark ∧ I.recd.base.str ≠ [] := by
    rw [← e] at ht
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hI
    exact hv i (mem_univ _) q hq.1 ht
  refine .inr ⟨J,⟨hJ,ht,heq,?_⟩,fun K hK => hc.mark_inj hK.1 hJ
    (Option.some.inj (hK.2.1.symm.trans ht))⟩
  rcases hs with ⟨hs,hl⟩ | ⟨hm,_⟩
  · have hn : q.1.ch ≠ .mat := by rcases hs with h|h <;> rw [h] <;> decide
    rw [if_neg hn] at hfilt
    exact .inr ⟨hs,⟨path,hp,hl⟩,hfilt,hself⟩
  · rw [if_pos hm] at hfilt
    obtain ⟨y,hy,hr,hu⟩ := hfilt
    obtain ⟨a,b,e,ha,hb⟩ := hc.matrix_ports hI hq.1 hm hJ hy hr
    have hm' := (hc.row_ports hJ hy e b hb).1
    have ho' := (hf.2.2.2.2.2.2.2.2.1 _ hq.1).2.1.mpr hm
    exact .inl ⟨hm,fun hij => by have := (hself hij).1; rw [ho'] at this; contradiction,
      y,⟨hy,by rw [hm']; decide⟩,hm',hr,hu,a,b,e,ha,hb⟩

theorem unique_terminal (hc : c ∈ D8.placements L p x w) (ho : isOpt L p x c) (hI : I ∈ c) :
    ∃! q, Terminal I.recd q :=
  (Context.of_placement hc).unique_terminal ho hI

theorem terminal_shape (hc : c ∈ D8.placements L p x w) (ho : isOpt L p x c) (hI : I ∈ c)
    (hq : Terminal I.recd q) :
    q.1.pos = I.recd.base.tmark ∧ q.1.slot = some I.recd.base.tslot.val ∧ q.2.nm = none ∧
      (q.1.ch = .fore ∧ q.1.legs = [] ∨
       ∃ path ∈ D4.arms x w I.recd.base.tmark I.recd.base.tslot false,
        ((q.1.ch = .phys ∨ q.1.ch = .aux) ∧ q.1.legs = [path.map ConcreteC.vEnc] ∨
         q.1.ch = .mat ∧ (q.1.legs = [path.map ConcreteC.vEnc] ∨
           ∃ path' ∈ D4.arms x w I.recd.base.tmark I.recd.base.tslot true,
             q.1.legs = [path.map ConcreteC.vEnc,path'.map ConcreteC.vEnc] ∧
             D4.undart x (q.1.matIO.getD (0,0)).2 ∉
               SC.Cover.incTags x.P.GS (path.getLast?.getD x.P.root)))) :=
  (Context.of_placement hc).terminal_shape ho hI hq

theorem target_iff (hc : c ∈ D8.placements L p x w) (ho : isOpt L p x c)
    (hI : I ∈ c) (hq : Terminal I.recd q) (j : ℕ) :
    j ∈ I.recd.base.tgts ↔ q.1.tgt = some j :=
  (Context.of_placement hc).target_iff ho hI hq j

theorem card_tgts (hc : c ∈ D8.placements L p x w) (ho : isOpt L p x c)
    (hI : I ∈ c) : I.recd.base.tgts.card ≤ 1 :=
  (Context.of_placement hc).card_tgts ho hI

theorem mark_inj (hc : c ∈ D8.placements L p x w) (hI : I ∈ c) (hJ : J ∈ c)
    (he : I.recd.base.tmark = J.recd.base.tmark) : I = J :=
  (Context.of_placement hc).mark_inj hI hJ he

theorem classify (hc : c ∈ D8.placements L p x w) (ho : isOpt L p x c) (hI : I ∈ c)
    (hq : Terminal I.recd q) :
    (q.1.ch = .fore ∧ q.1.legs = [] ∧ q.1.tgt = none ∧ I.recd.base.tgts = ∅) ∨
    ∃! J, J ∈ c ∧ q.1.tgt = some J.recd.base.tmark ∧ I.recd.base.tgts = {J.recd.base.tmark} ∧
      ((q.1.ch = .mat ∧ I ≠ J ∧
        ∃ y, Terminal J.recd y ∧ y.1.ch = .mat ∧ q.2.rcv = some y.2.rid ∧
          D4.unshifted L.block x w q.1.pos y.1.pos (D4.testLeg q.1) (D4.mainLeg y.1) ∧
          ∃ a b e, q.1.matIO = some (a,e) ∧ y.1.matIO = some (e,b)) ∨
       ((q.1.ch = .phys ∨ q.1.ch = .aux) ∧
          (∃ path ∈ D4.arms x w I.recd.base.tmark I.recd.base.tslot false,
            q.1.legs = [path.map ConcreteC.vEnc]) ∧ D4.scalarTest L x w I.recd J.recd q ∧
          (I = J → q.2.out = .dstr I.recd.base.tmark ∧ I.recd.base.str ≠ []))) :=
  (Context.of_placement hc).classify ho hI hq

end Frame
end CritFPTAS.CA1V2J.P16.P16K3.Arrow
