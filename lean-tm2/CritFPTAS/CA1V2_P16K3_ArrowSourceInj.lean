import CritFPTAS.CA1V2_P16K3_ArrowSourcesSum

/-! # Reconstruction of a canonical record

For a matrix row the parity depends on the surrounding cycle.
The sign bit recovers this parity, since all front rows are stops.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.Arrow
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words P16 altAgy altAgy.W2
open P16K2Skeptic.DartCX ArrowForest P7K P21
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 4096

variable {d : ℕ} {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t}

variable {y z : Path.Index d x.t × Part d x.t} {q : D4.Inc d}

theorem Source.same_hist (hd : 2 ≤ d) (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    (hy : Source L p x w y) (hz : Source L p x w z) (hi : y.1 = z.1) :
    y.2.hist = z.2.hist := by
  obtain ⟨h1,⟨b,hb,hy⟩,c,hc,ho,hI,-⟩ := hy
  obtain ⟨h2,⟨a,ha,hz⟩,d',hd',ho',hJ,-⟩ := hz
  obtain ⟨v,ht,-⟩ := hc.profile_data ho hI
  obtain ⟨u,hu,-⟩ := hd'.profile_data ho' hJ
  rw [hy,S3w.restrict_terminal] at ht
  rw [hz,S3w.restrict_terminal] at hu
  have he := (P23.single_free hd L p x hr hg (Slice.final_mem h1) hb ht).1
  rw [hi,(P23.single_free hd L p x hr hg (Slice.final_mem h2) ha hu).1] at he
  have hab : a = b := by
    cases a; cases b
    simp only [D4.Block.mk.injEq]
    exact ⟨List.append_inj_left' he rfl,hu.trans
      ((congrArg Item.wd (List.cons.inj (List.append_inj_right' he rfl)).1).trans ht.symm)⟩
  rw [hy,hz,hi,hab]

theorem Source.last (hy : Source L p x w y) (hq : Terminal y.2.recd q) :
    D4.rows y.2.recd = (D4.rows y.2.recd).dropLast ++ [q] ∧
    (∀ r ∈ (D4.rows y.2.recd).dropLast, r.1.ch = .stop) ∧
    q.1.slot = some y.2.recd.base.tslot.val := by
  obtain ⟨_,_,c,hc,ho,hI,-⟩ := hy
  obtain ⟨front,hf,b,hr,-⟩ :=
    split_rows (hc.decorate (List.ne_nil_of_mem hI)) hI (ho _ hI).1
  have hm := hq.1
  rw [hr] at hm
  rcases List.mem_append.mp hm with h|h
  · exact (hq.2 (S1.stop_of_front hf q h)).elim
  rw [hr,List.dropLast_concat]
  exact ⟨by rw [List.mem_singleton.mp h],S1.stop_of_front hf,
    (hc.terminal_shape ho hI hq).2.1⟩

def frameAt (p : Par) (I : Part d x.t) : D4.Frame d x.t :=
  ⟨I.hist,D4.project (D4.skeleton p.R I.hist I.recd.base.tslot) (D4.rows I.recd)⟩

theorem Source.emit (hy : Source L p x w y) :
    ∃ rs, y.2 = D4.emit L x w rs (frameAt p y.2) := by
  obtain ⟨_,_,c,hc,_,hI,-⟩ := hy
  obtain ⟨fs,ws,hf,hw,_,he⟩ := S1.mem_decorate.mp (hc.decorate (List.ne_nil_of_mem hI))
  rw [he] at hI
  obtain ⟨G,hG,h⟩ := List.mem_map.mp hI
  obtain ⟨F,hF,hwF⟩ := S3w.forall₂_mem hw hG
  obtain ⟨H,_,hfH⟩ := S3w.forall₂_mem hf hF
  obtain ⟨qs,_,rfl⟩ := S1.mem_wire.mp hwF
  obtain ⟨s,-,front,-,back,-,rfl⟩ := S1.mem_frames.mp hfH
  refine ⟨D4.matrix ws,?_⟩
  rw [← h]
  change D4.emit L x w _ ⟨H, D4.project (D4.skeleton p.R H s) qs⟩ =
    D4.emit L x w _ ⟨H, D4.project (D4.skeleton p.R H s)
      (D4.rows (D4.project (D4.skeleton p.R H s) qs))⟩
  rw [S1.rows_project]

theorem same_emit (L : Plan d) (x : Instc d) (w : Word d x.t) (F : D4.Frame d x.t)
    (rs ts front : List (D4.Inc d)) (hq : D4.rows F.recd = front ++ [q])
    (hf : ∀ r ∈ front, r.1.ch = .stop)
    (hs : (D4.emit L x w rs F).recd.base.sgn = (D4.emit L x w ts F).recd.base.sgn) :
    D4.emit L x w rs F = D4.emit L x w ts F := by
  have front_parities (rs : List (D4.Inc d)) (a : Bool) (front : List (D4.Inc d))
      (hf : ∀ r ∈ front, r.1.ch = .stop) :
      front.foldl (fun b q => b ^^ D4.parity rs q) a = a := by
    induction front with
    | nil => rfl
    | cons r front ih =>
      rw [List.foldl_cons,show D4.parity rs r = false by simp [D4.parity,hf _ List.mem_cons_self]]
      simpa using ih (fun u hu => hf u (List.mem_cons_of_mem _ hu))

  change (D4.rows F.recd).foldl (fun b r => b ^^ D4.parity rs r) F.recd.base.sgn =
    (D4.rows F.recd).foldl (fun b r => b ^^ D4.parity ts r) F.recd.base.sgn at hs
  rw [hq,List.foldl_append,List.foldl_append,front_parities _ _ _ hf,
    front_parities _ _ _ hf,List.foldl_cons,List.foldl_cons,List.foldl_nil,List.foldl_nil] at hs
  have hp : D4.parity rs q = D4.parity ts q := by
    cases he : F.recd.base.sgn <;> simpa [he] using hs
  have ha : ∀ r ∈ D4.rows F.recd, D4.parity rs r = D4.parity ts r := by
    rw [hq]
    intro r hr
    rcases List.mem_append.mp hr with h|h
    · simp [D4.parity,hf r h]
    exact List.mem_singleton.mp h ▸ hp
  have he : D4.signed rs F.recd = D4.signed ts F.recd := by
    unfold D4.signed
    simp only [hq,List.foldl_append,front_parities _ _ _ hf,List.foldl_cons,List.foldl_nil,hp]
  have hb : D4.roles F.hist (D4.signed ts F.recd) rs =
      D4.roles F.hist (D4.signed ts F.recd) ts := by
    unfold D4.roles
    dsimp only
    apply congrArg
    exact List.map_congr_left fun r hr => congrArg Bool.toNat (ha _ hr)
  simp only [D4.emit,he,hb]

theorem Source.unique (hd : 2 ≤ d) (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    (hy : Source L p x w y) (hz : Source L p x w z) (hi : y.1 = z.1)
    (hq : Terminal y.2.recd q) (hq' : Terminal z.2.recd q)
    (hf : (D4.rows y.2.recd).dropLast = (D4.rows z.2.recd).dropLast)
    (hs : y.2.recd.base.sgn = z.2.recd.base.sgn) : y = z := by
  have hh := hy.same_hist hd hr hg hz hi
  obtain ⟨ry,hfy,hsy⟩ := hy.last hq
  obtain ⟨rz,_,hsz⟩ := hz.last hq'
  have he : y.2.recd.base.tslot = z.2.recd.base.tslot :=
    Fin.ext (Option.some.inj (hsy.symm.trans hsz))
  have hrw : D4.rows y.2.recd = D4.rows z.2.recd :=
    ry.trans ((congrArg (· ++ [q]) hf).trans rz.symm)
  have hframe : frameAt p z.2 = frameAt p y.2 := by unfold frameAt; rw [hh,he,hrw]
  obtain ⟨rs,hr⟩ := hy.emit
  obtain ⟨ts,ht⟩ := hz.emit
  rw [hframe] at ht
  have hrows : D4.rows (frameAt p y.2).recd = (D4.rows y.2.recd).dropLast ++ [q] :=
    (S1.rows_project _ _).trans ry
  refine Prod.ext hi (hr.trans ((same_emit L x w _ rs ts _ hrows hfy ?_).trans ht.symm))
  rw [← hr,← ht]
  exact hs

end CritFPTAS.CA1V2J.P16.P16K3.Arrow
