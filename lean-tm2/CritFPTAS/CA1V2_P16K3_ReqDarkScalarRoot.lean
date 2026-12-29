import CritFPTAS.CA1V2_P16K3_ReqDarkRootHome
import CritFPTAS.CA1V2_P16K3_ReqRoleRecord

/-! The scalar root is a primary role. The first coupon determines the
three grades, the length of its one arm, the width of the alternative,
and the depth of the selected correction. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.ReqDark
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words P16 altAgy altAgy.W2 ReqRole
open P16K2Skeptic.DartCX
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
variable {d m k t : ℕ}

def rootK (M : Mode) := (match M.code with | .inl b => b.1 | .inr _ => 0) + 1
def rootL (M : Mode) := match M.code with | .inl b => b.2.1 | .inr _ => 0
def rootG (M : Mode) := match M.code with | .inl b => b.2.2.1 | .inr _ => 0

theorem rootK_pos (M : Mode) : 1 ≤ rootK M := by
  refine Classical.byContradiction fun hn => hn ?_
  exact Nat.succ_pos _

structure First (M : Mode) (I : Part d t) (q : D4.Inc d) (B : ℕ) : Prop where
  nf : M.ch ≠ .fore
  nm : M.ch ≠ .mat
  degree : I.recd.base.kDeg = rootK M
  cont : I.recd.base.lCont = rootL M
  gap : I.recd.base.Gst = rootG M
  rho : q.1.rho = M.slotCode.2.2
  supp : q.1.suppWin.card = M.slotCode.2.1
  length : (D4.mainLeg q.1).length - 1 = M.m
  window : M.slotCode.2.1 ≤ B + 2 * M.slotCode.2.2
  code : M.code = ReqSeries.primary (rootK M) (rootL M) (rootG M)
    M.m M.slotCode.2.1 M.slotCode.2.2

theorem ReadyRoot.first {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t}
    {P : ReqSeries.Rates} {f : Atom d x.t → Part d x.t} {u : Fin (k+1) → Atom d x.t}
    {I : Part d x.t} {q : D4.Inc d} {B : ℕ} {C : Fin (k+1) → Mode.Coupon} {r : Fin (k+1)}
    (h : ReadyRoot L p x w P f u I q B) (hs : ReqLand.Supported x w (clip q))
    (hR : Fibre.Recorded L x w (Function.update f (u 0) I) C r u) :
    First (C 0).M I q B := by
  obtain ⟨rows,he,_⟩ := hR
  have hm := (he 0).2
  rw [Option.some.inj ((he 0).1.symm.trans h.row),Fibre.recordedMode,Function.update_self] at hm
  have hch : (C 0).M.ch = q.1.ch := congrArg Mode.ch hm.symm
  have ha : q.1.ch = .phys ∨ q.1.ch = .aux := of_decide_eq_true h.demand
  have hnf : q.1.ch ≠ .fore := by rcases ha with a|a <;> rw [a] <;> decide
  have hnm : q.1.ch ≠ .mat := by rcases ha with a|a <;> rw [a] <;> decide
  have hc := (congrArg Mode.code hm.symm).trans
    (mode_primary I.recd.base.kDeg I.recd.base.lCont I.recd.base.Gst h.header
      (q := clip q) hnf)
  have hk : I.recd.base.kDeg = rootK (C 0).M := by
    rw [rootK,hc]
    exact (Nat.sub_add_cancel h.positive).symm
  have hl : I.recd.base.lCont = rootL (C 0).M := by simp [rootL,hc,ReqSeries.primary]
  have hg : I.recd.base.Gst = rootG (C 0).M := by simp [rootG,hc,ReqSeries.primary]
  have hsupp : q.1.suppWin.card = (C 0).M.slotCode.2.1 := by
    rw [Mode.slotCode,hc]
    change q.1.suppWin.card = (q.1.alt.map Prod.fst).getD 0
    cases he' : q.1.alt <;> simp [RowD.suppWin,he',Nat.card_Icc]
  have hr : q.1.rho = (C 0).M.slotCode.2.2 := by
    rw [Mode.slotCode,hc]
    change q.1.rho = ReqRead.depth q.1
    simp [ReqRead.depth,h.change]
  have hlen := ReqLand.scalar_degree hs hnm
  rw [ReqLand.sendLen,if_neg (show (clip q).1.ch ≠ .mat from hnm)] at hlen
  refine ⟨by rw [hch]; exact hnf,by rw [hch]; exact hnm,hk,hl,hg,hr,hsupp,?_,?_,?_⟩
  · rw [Mode.m,hc]
    exact hlen
  · rw [← hsupp,← hr]
    exact h.window
  · rw [← hk,← hl,← hg,Mode.m,Mode.slotCode,hc]
    rfl

theorem record_root (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
    (p : Par) (x : Instc d) (w : Word d x.t) (η : D6.Sample (plan hd Q ε h) p x)
    (hx : OK (plan hd Q ε h).K ε p x) (hw : x.P.live w)
    (S : Finset (CanonComp d x.t))
    (hS : ∀ γ ∈ S, ReqSelf.goodSelf hd Q ε h p x w η γ ∧
      ∃ (a : D7.Cover (plan hd Q ε h) p x) (v : ℂ) (H : Fin (x.t+1) → ℝ)
        (E : P7.Entry d → CanonPart d x.t → ℝ),
        compWeight (ReqRead.partW hd Q ε h p x w η a v H) E γ ≠ 0)
    {r : Fin (k+1)} {u : Fin (k+1) → Atom d x.t}
    {P : ReqSeries.Rates} {f : Atom d x.t → Part d x.t}
    {I : Part d x.t} {q : D4.Inc d} {B : ℕ}
    (hsp : spine ((Cluster.blocks adj (S.image encode)).filter fun A => ¬ wall A) False k r u)
    (hh : ReadyRoot (plan hd Q ε h) p x w P f u I q B) :
    ∃ C : Fin (k+1) → Mode.Coupon, (∀ i, (C i).Valid P) ∧
      Fibre.Recorded (plan hd Q ε h) x w (Function.update f (u 0) I) C r u ∧
      First (C 0).M I q B := by
  obtain ⟨C,hC,hR⟩ := Fibre.record_plain hd Q ε h p x w η hx hw S hS P
    (Function.update f (u 0) I) hsp hh.actual hh.sizes
  obtain ⟨γ,hγ,y,hy,_⟩ := spine_shape hd Q ε h p x w η hx hw S
    (fun z hz => (hS z hz).1) hsp
  obtain ⟨hg,a,v,H,E,hp⟩ := hS γ hγ
  have hs := ReqLand.encoded_supported hd Q ε h p x w η hx hw hg hp (hy 0).1 hh.row
  exact ⟨C,hC,hR,hh.first hs hR⟩

end CritFPTAS.CA1V2J.P16.P16K3.ReqDark
end
