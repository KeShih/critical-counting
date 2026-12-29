import CritFPTAS.CA1V2_P16K3_ArrowBlock
import CritFPTAS.CA1V2_P16K3_Inward

/-! Arrow classification for the full pre-obstacle universe. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.Inward
open Finset Function AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words P16 altAgy altAgy.W2
open P16K2Skeptic.DartCX Arrow
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 950000
variable {d : ℕ} {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t} {z : Tag d x.t}
  {I J : Part d x.t} {q : D4.Inc d} {B : Finset (CanonPart d x.t)}

theorem context (hz : z ∈ universeW L p x w) : Arrow.Context L p x w z.2 := by
  obtain ⟨_,_,_,_,_,_,_,_,_,hd,hf,hn,hv⟩ := (mem_universe L p x w z).mp hz
  exact ⟨fun _ => hd,hf,fun _ => hn,fun _ => hv⟩

theorem unique_terminal (hz : z ∈ universeW L p x w) (hI : I ∈ z.2) :
    ∃! q, Terminal I.recd q :=
  (context hz).unique_terminal ((mem_universe L p x w z).mp hz).2.2.2.2.2.2.1 hI

theorem terminal_shape (hz : z ∈ universeW L p x w) (hI : I ∈ z.2)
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
  (context hz).terminal_shape ((mem_universe L p x w z).mp hz).2.2.2.2.2.2.1 hI hq

theorem target_iff (hz : z ∈ universeW L p x w)
    (hI : I ∈ z.2) (hq : Terminal I.recd q) (j : ℕ) :
    j ∈ I.recd.base.tgts ↔ q.1.tgt = some j :=
  (context hz).target_iff ((mem_universe L p x w z).mp hz).2.2.2.2.2.2.1 hI hq j

theorem card_tgts (hz : z ∈ universeW L p x w)
    (hI : I ∈ z.2) : I.recd.base.tgts.card ≤ 1 :=
  (context hz).card_tgts ((mem_universe L p x w z).mp hz).2.2.2.2.2.2.1 hI

theorem mark_inj (hz : z ∈ universeW L p x w) (hI : I ∈ z.2) (hJ : J ∈ z.2)
    (he : I.recd.base.tmark = J.recd.base.tmark) : I = J :=
  (context hz).mark_inj hI hJ he

theorem classify (hz : z ∈ universeW L p x w) (hI : I ∈ z.2)
    (hq : Terminal I.recd q) :
    (q.1.ch = .fore ∧ q.1.legs = [] ∧ q.1.tgt = none ∧ I.recd.base.tgts = ∅) ∨
    ∃! J, J ∈ z.2 ∧ q.1.tgt = some J.recd.base.tmark ∧ I.recd.base.tgts = {J.recd.base.tmark} ∧
      ((q.1.ch = .mat ∧ I ≠ J ∧
        ∃ y, Terminal J.recd y ∧ y.1.ch = .mat ∧ q.2.rcv = some y.2.rid ∧
          D4.unshifted L.block x w q.1.pos y.1.pos (D4.testLeg q.1) (D4.mainLeg y.1) ∧
          ∃ a b e, q.1.matIO = some (a,e) ∧ y.1.matIO = some (e,b)) ∨
       ((q.1.ch = .phys ∨ q.1.ch = .aux) ∧
          (∃ path ∈ D4.arms x w I.recd.base.tmark I.recd.base.tslot false,
            q.1.legs = [path.map ConcreteC.vEnc]) ∧ D4.scalarTest L x w I.recd J.recd q ∧
          (I = J → q.2.out = .dstr I.recd.base.tmark ∧ I.recd.base.str ≠ []))) :=
  (context hz).classify ((mem_universe L p x w z).mp hz).2.2.2.2.2.2.1 hI hq

theorem component_shape (hz : z ∈ universeW L p x w)
    (hb : Cluster.Closed adj (records L p z.2) B) (hl : Cluster.Linked adj B) :
    ∃ π : B → B, (∀ u : B, Parent u.val (π u).val) ∧
      ((∃ r : B, channel r.val .fore ∧ π r = r ∧
        (∀ v : B, ∃ n, π^[n] v = r) ∧ (∀ v : B, v ∈ periodicPts π ↔ v = r) ∧
        (∀ v : B, v ≠ r → channel v.val .phys ∨ channel v.val .aux)) ∨
       ((∀ v : B, ¬ channel v.val .fore) ∧
        (∃ k, 0 < k ∧ ∃ cyc : Fin k ↪ B,
          (∀ i, π (cyc i) = cyc (finRotate k i)) ∧
          (∀ v, v ∈ periodicPts π ↔ ∃ i, cyc i = v) ∧
          (∀ v i, ∃ n, π^[n] v = cyc i)) ∧
        ((∀ v : B, channel v.val .phys ∨ channel v.val .aux) ∨
         (∀ v : B, v ∈ periodicPts π ↔ channel v.val .mat)))) :=
  (context hz).component_shape ((mem_universe L p x w z).mp hz).2.2.2.2.2.2.1 hb hl

end CritFPTAS.CA1V2J.P16.P16K3.Inward
end
