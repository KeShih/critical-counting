import CritFPTAS.CA1V2_P22K_Rows_cx_Transfer
import CritFPTAS.CA1V2_P22K_A2_2

/-! # P22K. Chronological order of the filtered rows -/

noncomputable section
namespace CritFPTAS.CA1V2J.P22.K.B2.RowsCX
open Finset AH AH.N ReadoutAsm CA2 SC.Phi
open D11 (Write Early Cell Des Mode Probe)
open D10 (Trial Code)
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

variable {d m : ℕ} {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t}
open D11 (atSite)
variable {Q : Quadrature d m} {ρ : Fin x.t → Fin m} {u : Trace.Base L p x}
  {R : List (Run.Event L p x)}

abbrev Slot := Option (ReqKind × ℕ)

def slot (w : Word d x.t) (r : List (Run.Event L p x)) : Slot :=
  r.head?.map fun a => (trialKind a.trial,atSite x w a.site)

def quartet (n : ℕ) : List Slot :=
  [some (.f13,n),some (.o13,n),some (.r14,n),some (.rcd,n)]

theorem slot_fix {D : Finset (Des L p x)} {rs : List (List (Run.Event L p x))}
    (hs : rs ⊆ rows Q L p x w ρ u) (hR : R ∈ D4.product (rs.filter isRcd)) :
    (((fixRows isRcd rs R).map (List.filter (okEv D))).map (slot w)) = rs.map (slot w) := by
  induction rs generalizing R with
  | nil => rfl
  | cons r rs ih =>
    have hsub : rs ⊆ rows Q L p x w ρ u := fun _ he => hs (List.mem_cons_of_mem _ he)
    obtain ⟨k,b,v,G,_,rfl⟩ := mem_rows Q L p x w ρ u (hs List.mem_cons_self)
    by_cases hb : trialKind b = .rcd
    · have hr : isRcd (Run.offers Q L p x w ρ u k b v G) = true := by
        rw [isRcd_offers]; simp [hb]
      rw [List.filter_cons_of_pos hr] at hR
      obtain ⟨a,ha,hm⟩ := List.mem_flatMap.mp hR
      obtain ⟨es,hes,rfl⟩ := List.mem_map.mp hm
      obtain ⟨ht,hv⟩ := offers_trial Q L p x w ρ u k b v G a ha
      simp only [fixRows,hr,if_true,List.map_cons,ih hsub hes]
      rw [List.filter_cons_of_pos (by simp [okEv,isRcdEv,ht,hb])]
      simp [slot,Run.offers,ht,hv]
    · have hr : ¬ isRcd (Run.offers Q L p x w ρ u k b v G) = true := by
        rw [isRcd_offers]; simp [hb]
      rw [List.filter_cons_of_neg hr] at hR
      simp only [fixRows,if_neg hr,List.map_cons,ih hsub hR]
      rw [Run.offers,List.filter_cons_of_pos (by simp [okEv,Run.Event.Valid])]
      rfl

theorem slot_one (hw : x.P.live w) (Q : Quadrature d m) (ρ : Fin x.t → Fin m)
    (u : Trace.Base L p x) (k : Fin x.t) (b : Trial) :
    (Run.rows Q L p x w ρ u k b).map (slot w) =
      if b.val < 4 ∨ k.val = 0 then [some (trialKind b,D10.time k b)] else [] := by
  simp only [← A22.frame_isSome p x w hw]
  unfold Run.rows
  cases he : P22.frame p x w k b with
  | none => rfl
  | some y =>
    obtain ⟨v,G⟩ := y
    simp [Run.offers,slot,frame_time hw he]

theorem slot_depart (hw : x.P.live w) (Q : Quadrature d m) (ρ : Fin x.t → Fin m)
    (u : Trace.Base L p x) (k : Fin x.t) :
    (((List.finRange (4+4)).flatMap (Run.rows Q L p x w ρ u k)).map (slot w)) =
      quartet k.rev.val ++ if k.val = 0 then quartet x.t else [] := by
  rw [List.map_flatMap]
  simp only [slot_one hw]
  rw [show List.finRange (4+4) = [0,1,2,3,4,5,6,7] by rfl]
  by_cases h : k.val = 0 <;> simp only [List.flatMap_cons,List.flatMap_nil,h,
    or_true,or_false,if_true,if_false] <;> rfl

theorem enumerate (N : ℕ) (h : 1 ≤ N) :
    ((List.finRange N).reverse.flatMap fun k =>
        quartet k.rev.val ++ if k.val = 0 then quartet N else []) =
      (List.range' 0 (N+1)).flatMap quartet := by
  have eq (k : Fin N) : k.rev.val = 0 ↔ k.val+1 = N := by
    rw [Fin.val_rev]; omega
  have hm : (List.finRange N).map Fin.val = List.range' 0 N := by
    apply List.ext_getElem
    · simp
    · intro i h h'
      simp
  rw [List.finRange_reverse,List.flatMap_map]
  simp only [Fin.rev_rev,eq]
  rw [show (List.finRange N).flatMap (fun k =>
          quartet k.val ++ if k.val+1 = N then quartet N else []) =
      (List.range' 0 N).flatMap (fun n => quartet n ++ if n+1 = N then quartet N else []) by
        rw [← hm,List.flatMap_map]]
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
  rw [← List.range'_append_1 (m := l+1) (n := 1),List.flatMap_append,
    ← List.range'_append_1 (m := l) (n := 1),List.flatMap_append,List.flatMap_append]
  have hh : (List.range' 0 l).flatMap (fun n => quartet n ++ if n+1 = l+1 then quartet (l+1) else []) =
      (List.range' 0 l).flatMap quartet := by
    apply List.flatMap_congr
    intro i hi
    have hi' : i < l := by simpa using hi
    simp [hi'.ne]
  rw [hh]
  simp [List.append_assoc]

theorem ordered (hw : x.P.live w) (ht : 1 ≤ x.t)
    (hR : R ∈ D4.product ((rows Q L p x w ρ u).filter isRcd)) :
    (frows Q L p x w ρ u R).map (slot w) = (List.range' 0 (x.t+1)).flatMap quartet := by
  rw [frows,slot_fix (List.Subset.refl _) hR,rows,Run.table,List.map_flatMap]
  simp only [slot_depart hw]
  exact enumerate _ ht

end CritFPTAS.CA1V2J.P22.K.B2.RowsCX
end
