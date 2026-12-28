import CritFPTAS.CA1V2_P16K3_JointMatrix
import CritFPTAS.CA1V2_P16K3_ReqLayout

/-! The fixed template supplies the owner of each terminal row. After
forgetting scalar targets, the matrix arrows remain recoverable. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.Joint
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words P16 P16K P16K2 P16K2S
open scoped Classical
open P22.K.A2.CX ReqLayout
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 4096
variable {d m t : ℕ}

def plain (q : D4.Inc d) := eraseMatrix (ReqLayout.scal q)
def scalarTail (I : Part d t) := (back I).map ReqLayout.scal
def plainTail (I : Part d t) := (back I).map plain

section Tail

variable {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t}
    {c : List (Part d x.t)} {I : Part d x.t} {q : D4.Inc d}

theorem scal_mat (hc : c ∈ D8.placements L p x w) (hI : I ∈ c)
    (hq : q ∈ D4.rows I.recd) (hm : q.1.ch = .mat) : ReqLayout.scal q = q := by
  obtain ⟨_,_,_,q₀,_,ha,_⟩ := frame_of hc hI hq
  have he := (P7K.S3w.arrows_same ha).ch.symm.trans hm
  have ho : q.2.out = .mat := by
    rcases P7K.S3w.arrows_cases ha with ⟨_,_,_,_,_,_,_,_,_,rfl⟩ | ⟨hd,_⟩ | ⟨hn,_⟩
    · rfl
    · simp [D4.demand,he] at hd
    · exact (hn he).elim
  simp [ReqLayout.scal,D4.eraseRow,D4.demand,hm,D4.eraseOut,ho]

theorem scal_tails (hc : c ∈ D8.placements L p x w) : tailsOK scalarTail c := by
  have scal_ch (q : D4.Inc d) : (ReqLayout.scal q).1.ch = q.1.ch := by
    change (D4.eraseRow q.1).ch = q.1.ch
    unfold D4.eraseRow
    split <;> rfl

  intro I hI
  constructor
  · intro q hq hm
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hq
    have hy' : y ∈ D4.rows I.recd := List.mem_of_mem_drop hy
    rw [scal_mat hc hI hy' ((scal_ch y).symm.trans hm)]
    exact hy'
  intro q hq hm
  refine List.mem_map.mpr ⟨q,?_,scal_mat hc hI hq hm⟩
  have hd := ((of_decide_eq_true (List.mem_filter.mp hc).2).resolve_left
    (List.ne_nil_of_mem hI)).1
  have hr : D4.rows I.recd = front I ++ back I := (List.take_append_drop _ _).symm
  rw [hr] at hq
  rcases List.mem_append.mp hq with hq|hq
  · obtain ⟨ij,_,hs⟩ := P7K.S3w.forall₂_mem (front_spec hd hI).1 hq
    obtain ⟨_,_,_,hstop,_⟩ := P7K.S4c.stopped_data L x w hs
    rw [hm] at hstop
    contradiction
  · exact hq

end Tail

variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par)
    (x : Instc d) (w : Word d x.t) (hx : OK (plan hd Q ε h).K ε p x)
local notation "L₀" => (plan hd Q ε h)
local notation "C₀" => (D8.placements L₀ p x w)
local notation "Ω₀" => (Comp hd Q ε h p x w)
local notation "c₀" => (fun γ : Ω₀ => List.get C₀ (Subtype.val γ))
local notation "τ₀" => (template hd Q ε h p x w hx)

theorem decode_plain {γ β : Ω₀} (ht : τ₀ γ = τ₀ β)
    (hn : (P7.Matrix.darts x (P7.matrixRows x (c₀ γ))).Nodup)
    (he : (c₀ γ).map plainTail = (c₀ β).map plainTail) :
    (c₀ γ).map (fun I => (back I).map ReqLayout.scal) =
    (c₀ β).map (fun I => (back I).map ReqLayout.scal) := by
  have hc : c₀ γ ∈ C₀ := List.get_mem _ _
  have hk : c₀ β ∈ C₀ := List.get_mem _ _
  refine decode_tails hc hk hn scalarTail (scal_tails hc) (scal_tails hk) ?_
  have hm (δ : Ω₀) : (c₀ δ).map (fun I => I.recd.base.tmark) =
      ((c₀ δ).map Part.hist).map (fun r => D4.mark (D4.terminal r)) := by
    rw [List.map_map]
    exact List.map_congr_left (fun I hI => (front_spec (decorated hd Q ε h p x w hx δ) hI).2.2.1)
  have hh : (c₀ γ).map Part.hist = (c₀ β).map Part.hist :=
    congrArg (fun z => z.1.2) ht
  have hz (l : List (Part d x.t)) : l.map (matrixCode scalarTail) =
      (l.map (fun I => I.recd.base.tmark)).zip (l.map plainTail) := by
    induction l with
    | nil => rfl
    | cons I l ih =>
      simp only [List.map_cons,ih,List.zip_cons_cons]
      simp [matrixCode,scalarTail,plainTail,plain,List.map_map,Function.comp_def]
  rw [hz,hz,hm γ,hm β,hh,he]

end CritFPTAS.CA1V2J.P16.P16K3.Joint
end
