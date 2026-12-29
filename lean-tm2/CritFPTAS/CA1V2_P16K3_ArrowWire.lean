import CritFPTAS.CA1V2_P16K3_ArrowReceiver
import CritFPTAS.CA1V2_P16K3_ReqScalar

/-!
# Reconstructing the terminal arrow with at most two choices

Fix the next pivot, its initial stretch pivot (if present) and its
unwired terminal row. These determine the destination declarations
up to fields that landing does not inspect. The only scalar choice is
between the stretch and the terminal declaration. In particular there
is no separate sum over the first-hit witness.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.Arrow
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words P16 altAgy altAgy.W2 P7K P7K.S2w
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

variable {d : ℕ}
section Menu
variable (L : Plan d) (x : Instc d) (w : Word d x.t)
  (j : ℕ) (start : Option ℕ) (y a : D4.Inc d)

def wireDecls : List (D4.Declaration x.V) :=
  let last : D4.Declaration x.V :=
    ⟨j, Nat.pair j 1, false, false, [], D4.rowFaces L x w y, ∅⟩
  match start with
  | none => [last]
  | some i => [⟨j, Nat.pair j 0, false, true, [],
      D4.stretchFaces L x w (some (j * (d+5))) i j, ∅⟩,last]

def wireMenu : Finset (D4.Inc d) :=
  if a.1.ch = .mat then
    {({a.1 with tgt := some j},{a.2 with out := .mat, rcv := some (j * (d+5))})}
  else (D4.arrows x w (wireDecls L x w j start y) [] a).toFinset

theorem wireMenu_card : (wireMenu L x w j start y a).card ≤ 2 := by
  unfold wireMenu
  split
  · rw [card_singleton]
    decide
  · rename_i hm
    refine (List.toFinset_card_le _).trans ?_
    rw [D4.arrows,if_neg hm]
    split
    · split
      · refine (List.length_filterMap_le ..).trans ?_
        cases start <;> simp [wireDecls]
      · simp
    · simp

def landingData {V : Type} (D : D4.Declaration V) : D4.Declaration V :=
  {D with spec := [], demands := ∅}
end Menu

variable {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t}
  {c : List (Part d x.t)} {I : Part d x.t} {q y : D4.Inc d}

theorem Context.opt_faces (hc : Context L p x w c) (ho : isOpt L p x c)
    (hI : I ∈ c) (hq : Terminal I.recd q) :
    D4.terminalFaces L x w I.recd = D4.rowFaces L x w (unw q) := by
  obtain ⟨front,hfront,z,hr,-⟩ :=
    split_rows (hc.decorate (List.ne_nil_of_mem hI)) hI (ho _ hI).1
  have hs := S1.stop_of_front hfront
  have hz : q = z := by
    have hm := hq.1
    rw [hr] at hm
    rcases List.mem_append.mp hm with hm|hm
    · exact (hq.2 (hs _ hm)).elim
    · exact List.mem_singleton.mp hm
  have hf : front.flatMap (D4.rowFaces L x w) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro f h
    obtain ⟨a,ha,hfa⟩ := List.mem_flatMap.mp h
    simp [D4.rowFaces,hs a ha] at hfa
  simp [D4.terminalFaces,(ho _ hI).1,hr,List.flatMap_append,hf,hz,rowFaces_unw]

theorem Context.opt_declarations (hc : Context L p x w c) (ho : isOpt L p x c)
    (hI : I ∈ c) (hq : Terminal I.recd q) :
    (D4.declarations L x w I.hist I.recd).map landingData =
      wireDecls L x w I.recd.base.tmark I.recd.base.strPiv.head? (unw q) := by
  have hdec := hc.decorate (List.ne_nil_of_mem hI)
  obtain ⟨hlen,hkind,-⟩ := ReqScalar.row_parts hdec hI
  have hk := (ho _ hI).1
  obtain ⟨v,ht⟩ : ∃ v, D4.terminal I.hist = .wd v := by
    cases h : D4.terminal I.hist with
    | wd v => exact ⟨v,rfl⟩
    | ob => rw [hkind,h] at hk; contradiction
  have hw := (ReqScalar.resolved_rows hdec I hI q hq.1).2 hq.2
  have hy : ∃ a ∈ I.recd.rx, a.wd = I.recd.base.tmark :=
    ⟨q.2,(List.of_mem_zip hq.1).2,hw⟩
  obtain ⟨r,hcarr⟩ := Option.isSome_iff_exists.mp (S3w.first_isSome hy)
  obtain ⟨u,hu,hrid,hwd⟩ := S3w.first_mem_word hcarr
  rw [← S3w.rows_snd hlen] at hu
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hu
  rw [← hrid,hc.opt_rid ho hI ha,hwd] at hcarr
  unfold D4.declarations
  dsimp only
  rw [hk,ht,hcarr,hc.opt_faces ho hI hq]
  cases I.recd.base.strPiv <;> rfl

theorem Context.wire_menu (hc : Context L p x w c) (ho : isOpt L p x c)
    {u v : CanonPart d x.t} (hu : u ∈ records L p c) (hv : v ∈ records L p c)
    (hp : Parent u v) (hq : Terminal u.core.recd q) (hy : Terminal v.core.recd y) :
    q ∈ wireMenu L x w (node v).1 v.core.recd.base.strPiv.head? (unw y) (unw q) := by
  obtain ⟨htgt,hrecv⟩ := hc.address ho hu hp hq
  obtain ⟨I,hI,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hu)
  obtain ⟨J,hJ,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
  change Terminal I.recd q at hq
  change Terminal J.recd y at hy
  change q ∈ wireMenu L x w J.recd.base.tmark J.recd.base.strPiv.head? (unw y) (unw q)
  have hd := hc.decorate (List.ne_nil_of_mem hI)
  obtain ⟨rs,a,ha,hqa⟩ := (ReqScalar.resolved_rows hd I hI q hq.1).1
  have he := (unw_arrow hqa).trans ha
  have hch := congrArg (fun z : D4.Inc d => z.1.ch) he
  change q.1.ch = a.1.ch at hch
  rw [show (node (canonPart L p J)).1 = J.recd.base.tmark from rfl] at htgt hrecv
  rw [wireMenu,he]
  split
  · rename_i hm
    rw [D4.arrows,if_pos hm] at hqa
    obtain ⟨z,_,hz⟩ := List.mem_filterMap.mp hqa
    have ht : q.1.tgt = some J.recd.base.tmark := by
      simpa only [hch,hm,if_neg (by decide : RowCh.mat ≠ .fore)] using htgt
    have hr : q.2.rcv = some (J.recd.base.tmark * (d+5)) := by
      simpa only [hch,hm,if_neg (by decide : RowCh.mat ≠ .fore),Option.map_some] using hrecv
    rw [matchInput_some hz] at ht hr ⊢
    change some z.2.wd = some J.recd.base.tmark at ht
    change some z.2.rid = some (J.recd.base.tmark * (d+5)) at hr
    rw [mem_singleton,ht,hr]
  · rename_i hm
    rw [List.mem_toFinset]
    cases hdem : D4.demand a.1 with
    | false =>
      rw [arrows_other hm hdem] at hqa ⊢
      exact hqa
    | true =>
      rw [arrows_demand hdem] at hqa ⊢
      cases htag : D4.tagOf x a.1 with
      | none => rw [htag] at hqa; contradiction
      | some z =>
        rw [htag] at hqa
        obtain ⟨D,hD,hl⟩ := List.mem_filterMap.mp hqa
        obtain ⟨K,hK,hDK⟩ := List.mem_flatMap.mp hD
        have ht : q.1.tgt = some J.recd.base.tmark := by
          have hnf : q.1.ch ≠ .fore := by
            intro h
            simp [D4.demand,← hch,h] at hdem
          simpa only [if_neg hnf] using htgt
        obtain ⟨-,f,n,-,-,hland⟩ := land_some hl
        rw [hland] at ht
        have heq : K = J := hc.mark_inj hK hJ
          (((decls_ids L x w K.hist K.recd).1 _ hDK).1.symm.trans (Option.some.inj ht))
        subst K
        rw [← hc.opt_declarations ho hJ hy]
        exact List.mem_filterMap.mpr ⟨landingData D,List.mem_map_of_mem hDK,hl⟩

theorem Context.unw_atSlot (hc : Context L p x w c) (ho : isOpt L p x c)
    {u : CanonPart d x.t} (hu : u ∈ records L p c) (hq : Terminal u.core.recd q) :
    unw q ∈ D4.atSlot L x w (node u).1 (node u).1 none u.core.recd.base.tslot := by
  obtain ⟨I,hI,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hu)
  change Terminal I.recd q at hq
  obtain ⟨front,hfront,z,hr,q₀,hq₀,hs⟩ :=
    split_rows (hc.decorate (List.ne_nil_of_mem hI)) hI (ho _ hI).1
  have hm := hq.1
  rw [hr] at hm
  rcases List.mem_append.mp hm with h|h
  · exact (hq.2 (S1.stop_of_front hfront _ h)).elim
  have hf := (S3w.atSlot_facts hq₀).2.2.2.2
  have he : unw z = unw q₀ := Prod.ext hs.1 hs.2
  rw [List.mem_singleton.mp h,he,unw_eq_self hf.tgt hf.decl hf.wit hf.out hf.rcv]
  exact hq₀

end CritFPTAS.CA1V2J.P16.P16K3.Arrow
