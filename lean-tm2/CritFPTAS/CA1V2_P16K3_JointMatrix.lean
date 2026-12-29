import CritFPTAS.CA1V2_P22K_A2_1_cx_Frames
import CritFPTAS.CA1V2_P16K3_Norm_cx_Prices

/-! On the nonzero support of the required price, matrix targets are
determined by the input darts. Recover them from the list of terminals
alone. Scalar arrows are retained here. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.Joint
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words P16 P16K P16K2 P16K2S
open scoped Classical
open P22.K.A2.CX
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 4096

variable {d t : ℕ}

def eraseMatrix (q : D4.Inc d) : D4.Inc d :=
  if q.1.ch = .mat then ({q.1 with tgt := none}, {q.2 with rcv := none}) else q

def matrixCode (r : Part d t → List (D4.Inc d)) (I : Part d t) :=
  (I.recd.base.tmark, (r I).map eraseMatrix)

def matrixEntry (x : Instc d) (e : P7.Entry d) := D4.undart x (e.2.1.matIO.getD (0,0)).1

theorem matrix_entries (x : Instc d) (rs : List (P7.Entry d)) :
    P7.Matrix.darts x (rs.map fun e => e.2.1) =
      (rs.filter fun e => decide (e.2.1.ch = .mat)).map (matrixEntry x) := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    unfold P7.Matrix.darts at ih ⊢
    by_cases h : r.2.1.ch = .mat <;>
      simp only [List.map_cons,List.filterMap_cons,List.filter_cons,h,if_true,if_false,
        decide_true,decide_false,ih,matrixEntry]
    simp

section Recovery

variable {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t}
    {c k : List (Part d x.t)} {I J : Part d x.t} {q y : D4.Inc d}

theorem out_unique (hn : (P7.Matrix.darts x (P7.matrixRows x c)).Nodup)
    (hI : I ∈ c) (hq : q ∈ D4.rows I.recd) (hm : q.1.ch = .mat)
    (hJ : J ∈ c) (hy : y ∈ D4.rows J.recd) (hm' : y.1.ch = .mat)
    {a b b' : ℕ} (he : q.1.matIO = some (a,b)) (he' : y.1.matIO = some (a,b')) :
    I.recd = J.recd ∧ q = y := by
  rw [P7.matrixRows,matrix_entries] at hn
  have mem (A : Part d x.t) (hA : A ∈ c) (z : D4.Inc d) (hz : z ∈ D4.rows A.recd)
      (hc : z.1.ch = .mat) :
      (A.recd,z) ∈ (P7.ordered x c).filter (fun e => decide (e.2.1.ch = .mat)) :=
    List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨A,hA,List.mem_map.mpr ⟨z,hz,rfl⟩⟩,
      decide_eq_true hc⟩
  refine Prod.mk.inj (List.inj_on_of_nodup_map hn (mem I hI q hq hm) (mem J hJ y hy hm') ?_)
  simp only [matrixEntry,he,he',Option.getD_some]

def tailsOK (r : Part d x.t → List (D4.Inc d)) (c : List (Part d x.t)) : Prop :=
  ∀ I ∈ c, (∀ q ∈ r I, q.1.ch = .mat → q ∈ D4.rows I.recd) ∧
    ∀ q ∈ D4.rows I.recd, q.1.ch = .mat → q ∈ r I

theorem decode_matrix (hc : c ∈ D8.placements L p x w) (hk : k ∈ D8.placements L p x w)
    (hn : (P7.Matrix.darts x (P7.matrixRows x c)).Nodup)
    (r : Part d x.t → List (D4.Inc d)) (hr : tailsOK r c) (hr' : tailsOK r k)
    (he : c.map (matrixCode r) = k.map (matrixCode r))
    (hI : I ∈ c) (hq : q ∈ r I) (hJ : J ∈ k) (hy : y ∈ r J)
    (hyq : eraseMatrix q = eraseMatrix y) : q = y := by
  have erase_data {q y : D4.Inc d} (he : eraseMatrix q = eraseMatrix y) :
      q.1.ch = y.1.ch ∧ q.1.matIO = y.1.matIO ∧ q.2.rid = y.2.rid := by
    let f (z : D4.Inc d) := (z.1.ch,z.1.matIO,z.2.rid)
    have h (z : D4.Inc d) : f (eraseMatrix z) = f z := by unfold eraseMatrix; split <;> rfl
    have ht := congrArg f he
    rw [h,h] at ht
    exact ⟨(Prod.mk.inj ht).1, Prod.mk.inj (Prod.mk.inj ht).2⟩
  obtain ⟨hch,hio,_⟩ := erase_data hyq
  by_cases hm : q.1.ch = .mat
  · have hm' := hch.symm.trans hm
    have hq' := (hr I hI).1 _ hq hm
    have hy' := (hr' J hJ).1 _ hy hm'
    obtain ⟨A,hA,ht,_,ha⟩ := P22.K.A2.CX.target hc hI hq' (by simp [D4.short,hm])
    obtain ⟨B,hB,hu,_,hb⟩ := P22.K.A2.CX.target hk hJ hy' (by simp [D4.short,hm'])
    rw [if_pos hm] at ha
    rw [if_pos hm'] at hb
    obtain ⟨a,ha,hra,_⟩ := ha
    obtain ⟨b,hb,hrb,_⟩ := hb
    obtain ⟨i,j,e,heq,hea⟩ := matrix_ports hc hI hq' hm hA ha hra
    obtain ⟨i',j',e',hey,heb⟩ := matrix_ports hk hJ hy' hm' hB hb hrb
    have hee : e = e' := (Prod.mk.inj (Option.some.inj (heq.symm.trans (hio.trans hey)))).2
    subst e'
    have hma := (row_ports hc hA ha e j hea).1
    have hmb := (row_ports hk hB hb e j' heb).1
    have hBm := List.mem_map_of_mem (f := matrixCode r) hB
    rw [← he] at hBm
    obtain ⟨A',hA',hAB⟩ := List.mem_map.mp hBm
    obtain ⟨hmark,hrows⟩ := Prod.mk.inj hAB
    have hbm := List.mem_map_of_mem (f := eraseMatrix) ((hr' B hB).2 b hb hmb)
    rw [← hrows] at hbm
    obtain ⟨a',ha',hbe⟩ := List.mem_map.mp hbm
    obtain ⟨hc',hi',hrid⟩ := erase_data hbe
    obtain ⟨hAA,hqa⟩ := out_unique hn hA ha hma hA' ((hr A' hA').1 _ ha' (hc'.trans hmb))
      (hc'.trans hmb) hea (hi'.trans heb)
    have htgt : q.1.tgt = y.1.tgt := ht.trans
      ((congrArg some ((congrArg (fun u : IRec2 d => u.base.tmark) hAA).trans hmark)).trans hu.symm)
    have hrcv : q.2.rcv = y.2.rcv := hra.trans
      ((congrArg some ((congrArg (fun u : D4.Inc d => u.2.rid) hqa).trans hrid)).trans hrb.symm)
    let put (z : D4.Inc d) : D4.Inc d := ({z.1 with tgt := q.1.tgt},{z.2 with rcv := q.2.rcv})
    refine Eq.trans (show q = put (eraseMatrix q) by rw [eraseMatrix,if_pos hm])
      ((congrArg put hyq).trans ?_)
    unfold put
    rw [htgt,hrcv,eraseMatrix,if_pos hm']
  have hm' : y.1.ch ≠ .mat := fun h => hm (hch.trans h)
  rwa [eraseMatrix,if_neg hm,eraseMatrix,if_neg hm'] at hyq

theorem decode_tails (hc : c ∈ D8.placements L p x w) (hk : k ∈ D8.placements L p x w)
    (hn : (P7.Matrix.darts x (P7.matrixRows x c)).Nodup)
    (r : Part d x.t → List (D4.Inc d)) (hr : tailsOK r c) (hr' : tailsOK r k)
    (he : c.map (matrixCode r) = k.map (matrixCode r)) : c.map r = k.map r := by
  have decode_map {α β δ : Type} {l k : List α} {f : α → β} {g : α → δ}
      (he : l.map f = k.map f) (hi : ∀ a ∈ l, ∀ b ∈ k, f a = f b → g a = g b) :
      l.map g = k.map g := by
    induction l generalizing k with
    | nil => cases k <;> simp_all
    | cons a l ih =>
      cases k with
      | nil => simp at he
      | cons b k =>
        obtain ⟨h1,h2⟩ := List.cons.inj he
        exact congrArg₂ List.cons (hi a List.mem_cons_self b List.mem_cons_self h1)
          (ih h2 fun i hl j hk => hi i (List.mem_cons_of_mem _ hl) j (List.mem_cons_of_mem _ hk))
  refine decode_map he fun I hI J hJ hIJ => ?_
  have ht : (r I).map eraseMatrix = (r J).map eraseMatrix := (Prod.mk.inj hIJ).2
  have hu := decode_map (g := id) ht
    (fun q hq y hy => decode_matrix hc hk hn r hr hr' he hI hq hJ hy)
  simpa only [List.map_id] using hu

end Recovery

end CritFPTAS.CA1V2J.P16.P16K3.Joint
end
