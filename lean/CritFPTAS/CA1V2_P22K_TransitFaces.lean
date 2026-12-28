import CritFPTAS.CA1V2_P22K_A1_2_Local
import CritFPTAS.CA1V2_P22K_A1_3t_cx
import CritFPTAS.CA1V2_P22K_A2_2b2_cx_Merge
import CritFPTAS.CA1V2_P22K_TransitClock

/-! # P22K. Retiming the faces of a declaration (cover.md:19–32) -/
noncomputable section
namespace CritFPTAS.CA1V2J.P22.K.A1.P2.Transit.Wire
open Finset AH AH.N ReadoutAsm CA2 SC.Phi P21 SC.Phi.N.lemmaB_inj_aux
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

variable {d t : ℕ} {V : Type}

theorem project_recd (σ : Equiv.Perm ℕ) (I : IRec d) (l : List (D4.Inc d)) :
    recd σ (D4.project I l) = D4.project (base σ I) (l.map (inc σ)) := by
  apply Classical.byContradiction
  intro h
  apply h
  simp only [recd, base, D4.project, List.map_map]
  rfl

theorem rows_map (σ : Equiv.Perm ℕ) (I : IRec2 d) :
    D4.rows (recd σ I) = (D4.rows I).map (inc σ) := by
  apply Classical.byContradiction
  intro h
  apply h
  simp only [D4.rows,recd,base,List.zip_map]
  rfl

def face (d : ℕ) (σ : Equiv.Perm ℕ) (f : D4.Face V) : D4.Face V :=
  {f with base := σ f.base, carrier := f.carrier.map (rid d σ)}

/-- The geometric and wiring maps never inspect the serialization of a declaration. -/
def trim (D : D4.Declaration V) : D4.Declaration V := {D with spec := []}

def decl (d : ℕ) (σ : Equiv.Perm ℕ) (D : D4.Declaration V) : D4.Declaration V :=
  {D with owner := σ D.owner, id := paired σ D.id, faces := D.faces.map (face d σ), spec := []}

theorem whole_decl [DecidableEq V] (d : ℕ) (σ : Equiv.Perm ℕ) (D : D4.Declaration V) :
    (decl d σ D).whole = D.whole := by
  refine Classical.byContradiction fun h => h ?_
  simp only [D4.Declaration.whole, decl, List.map_map]
  rfl

theorem whole_trim [DecidableEq V] (D : D4.Declaration V) :
    (trim D).whole = D.whole := Classical.byContradiction fun h => h rfl

variable {σ : Equiv.Perm ℕ} {L : Plan d} {p : Par} {x : Instc d}
  {v w : Word d x.t} {q : D11.Record L p x} {I : Part d x.t}

theorem first_map (σ : Equiv.Perm ℕ) (rs : List (RowX d)) (j : ℕ) :
    (firstOfWord (rs.map (rx σ)) (σ j)).map RowX.rid =
      ((firstOfWord rs j).map RowX.rid).map (rid d σ) := by
  simp only [firstOfWord, List.find?_map, Option.map_map, Function.comp_def, rx,
    Equiv.apply_eq_iff_eq]

theorem row_map (L : Plan d) (r : D4.Inc d)
    (hv : SCB25.bareVtx x.P v r.1.pos = SCB25.bareVtx x.P w (σ r.1.pos)) :
    D4.rowFaces L x w (inc σ r) = (D4.rowFaces L x v r).map (face d σ) := by
  unfold D4.rowFaces
  simp only [inc, row, rx, ← hv]
  cases hc : r.1.ch <;>
    simp [D4.tagOf,hc,List.map_flatMap, List.map_map, Function.comp_def, Option.toList_map, face]

/-- The code may read the empty range of a span. No order assumption on endpoints
is needed to shift the list if both endpoints move by the same amount. -/
theorem star_map {a b : ℕ} {z z' : ℕ × ℕ} (o : Option ℕ)
    (hl : z'.1 + a = z.1 + b) (hr : z'.2 + a = z.2 + b)
    (hv : ∀ k, z.1 ≤ k → k ≤ z.2 → σ k + a = k + b ∧
      SCB25.bareVtx x.P v k = SCB25.bareVtx x.P w (σ k)) :
    D4.stars x w (o.map (rid d σ)) z' = (D4.stars x v o z).map (face d σ) := by
  unfold D4.stars
  rw [show z'.2+1-z'.1 = z.2+1-z.1 by omega]
  simp only [List.range'_eq_map_range, List.map_map]
  apply List.map_congr_left
  intro n hn
  have hn' := List.mem_range.mp hn
  obtain ⟨hs,he⟩ := hv (z.1+n) (by omega) (by omega)
  dsimp only [Function.comp,face]
  rw [show z'.1+n = σ (z.1+n) by omega,he]

private theorem seg_map {i j : ℕ} (D : ℕ)
    (h0 : i = 0 ↔ j = 0)
    (hp : SCB25.bareVtx x.P v (i-1) = SCB25.bareVtx x.P w (j-1))
    (hi : SCB25.bareVtx x.P v i = SCB25.bareVtx x.P w j)
    (hn : SCB25.bareVtx x.P v (i+1) = SCB25.bareVtx x.P w (j+1)) :
    SC.Cover.strSet x.P.GS D (SCB25.bareVtx x.P w) j (j+1) =
      SC.Cover.strSet x.P.GS D (SCB25.bareVtx x.P v) i (i+1) := by
  classical
  ext y
  simp only [Finset.mem_union,Finset.mem_filter,SC.Cover.strSet, show j+1+1-j = 2 by omega, show i+1+1-i = 2 by omega,
    List.range', List.map_cons, List.map_nil, Nat.Ico_succ_singleton,
    Finset.singleton_biUnion,h0]
  rw [hi,hp,hn]

theorem stretch_map {a b i j : ℕ} (L : Plan d) (o : Option ℕ)
    (hi : σ i + a = i + b) (hj : σ j + a = j + b)
    (hv : ∀ k, i-1 ≤ k → k ≤ j → σ k + a = k + b ∧
      Reports.raw x v k = Reports.raw x w (σ k)) :
    D4.stretchFaces L x w (o.map (rid d σ)) (σ i) (σ j) =
      (D4.stretchFaces L x v o i j).map (face d σ) := by
  unfold D4.stretchFaces
  rw [show σ j+1-σ i = j+1-i by omega, show σ j-σ i = j-i by omega]
  simp only [List.range'_eq_map_range, List.map_append, List.map_map]
  congr 1
  · apply List.map_congr_left
    intro n hn
    have hn' := List.mem_range.mp hn
    obtain ⟨hs,he⟩ := hv (i+n) (by omega) (by omega)
    have hv' : SCB25.bareVtx x.P v (i+n) = SCB25.bareVtx x.P w (σ (i+n)) := congrArg Prod.fst he
    dsimp only [Function.comp,face]
    rw [show σ i+n = σ (i+n) by omega,hv']
  · apply List.map_congr_left
    intro n hn
    have hn' := List.mem_range.mp hn
    obtain ⟨hs,he⟩ := hv (i+n) (by omega) (by omega)
    obtain ⟨hsp,hep⟩ := hv (i+n-1) (by omega) (by omega)
    obtain ⟨hsn,hen⟩ := hv (i+n+1) (by omega) (by omega)
    have hz := Dictionary.left_edge x w v he
    have hp : σ (i+n-1) = σ (i+n) - 1 := by omega
    have hsn' : σ (i+n+1) = σ (i+n) + 1 := by omega
    rw [hp] at hep
    rw [hsn'] at hen
    dsimp only [Function.comp,face]
    rw [show σ i+n = σ (i+n) by omega,
      seg_map (x := x) (v := v) (w := w) _ hz (congrArg Prod.fst hep)
        (congrArg Prod.fst he) (congrArg Prod.fst hen)]

#print axioms seg_map
#print axioms rows_map
#print axioms whole_decl
#print axioms whole_trim
#print axioms project_recd
#print axioms first_map
#print axioms row_map
#print axioms star_map
#print axioms stretch_map
end CritFPTAS.CA1V2J.P22.K.A1.P2.Transit.Wire
end


/-! # P22K. The ordered declaration menus after retiming (cover.md:19–32) -/
noncomputable section
namespace CritFPTAS.CA1V2J.P22.K.A1.P2.Transit
open Finset AH AH.N ReadoutAsm CA2 SC.Phi P21 SC.Phi.N.lemmaB_inj_aux
open private A22.Back.term_span from CritFPTAS.CA1V2_P22K_A2_2b2_cx_Merge
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

variable {d t : ℕ} {L : Plan d} {p : Par} {x : Instc d}
  {v w : Word d x.t} {q : D11.Record L p x} {σ : Equiv.Perm ℕ}
  {I : Part d x.t} {b : CA2.Replay d x.t}

namespace Wire

abbrev Label := ℕ × ℕ × ℕ

def wallList (h : CA2.Replay d t) (att : List (SC.Phi.Rec d)) : List Label :=
  h.fixed.map (2, ·) ++ att.map fun r => (3, r.s, r.e)

def moved (a b : ℕ) (z z' : Label) : Prop :=
  z'.2.1 + a = z.2.1 + b ∧ z'.2.2 + a = z.2.2 + b

private theorem ends_right {a b k : ℕ} {h g : CA2.Replay d t}
    (he : b = a+k) (hs : HistShift k h g) (att : List (SC.Phi.Rec d)) :
    List.Forall₂ (moved a b) (wallList h att) (wallList g (att.map (shR k))) := by
  refine Classical.byContradiction fun hn => hn ?_
  clear hn
  have heq : wallList g (att.map (shR k)) =
      (wallList h att).map (fun z => (z.1,z.2.1+k,z.2.2+k)) := by
    simp only [wallList,hs.fixed,List.map_append,List.map_map]; rfl
  rw [heq,List.forall₂_map_right_iff]
  generalize wallList h att = l
  induction l with
  | nil => exact .nil
  | cons z l ih => exact .cons (by dsimp [moved]; omega) ih

private theorem ends_left {a b : ℕ} {l r : List Label} (h : List.Forall₂ (moved a b) l r) :
    List.Forall₂ (moved b a) r l := by
  refine Classical.byContradiction fun hn => hn ?_
  clear hn
  induction h with
  | nil => exact .nil
  | cons h _ ih => exact .cons ⟨h.1.symm,h.2.symm⟩ ih

private theorem terminal_spans (hH : Hist σ I b) :
    (∃ f e att f' e' att', D4.terminal I.hist = .ob f e att ∧ D4.terminal b = .ob f' e' att' ∧
      List.Forall₂ (moved I.recd.base.first (σ I.recd.base.first))
        (wallList I.hist att) (wallList b att')) ∨
    (∃ u u', D4.terminal I.hist = .wd u ∧ D4.terminal b = .wd u') := by
  refine Classical.byContradiction fun hn => hn ?_
  clear hn
  unfold D4.terminal
  rcases hH with ⟨k,he,hs⟩|⟨k,he,hs⟩
  · rw [hs.work,List.getLast?_map]
    cases I.hist.work.getLast? with
    | none => exact .inl ⟨_,_,[],_,_,[],rfl,rfl,ends_right he hs []⟩
    | some y =>
      cases y with
      | ob f e att => exact .inl ⟨_,_,att,_,_,_,rfl,rfl,ends_right he hs att⟩
      | wd u => exact .inr ⟨_,_,rfl,rfl⟩
  · rw [hs.work,List.getLast?_map]
    cases b.work.getLast? with
    | none => exact .inl ⟨_,_,[],_,_,[],rfl,rfl,ends_left (ends_right he hs [])⟩
    | some y =>
      cases y with
      | ob f e att => exact .inl ⟨_,_,_,_,_,att,rfl,rfl,ends_left (ends_right he hs att)⟩
      | wd u => exact .inr ⟨_,_,rfl,rfl⟩

private theorem zip_map {α β : Type} {l r : List α} {R : α → α → Prop}
    (h : List.Forall₂ R l r) (f g : α × ℕ → β)
    (he : ∀ z ∈ l, ∀ z', R z z' → ∀ n, f (z',n) = g (z,n)) (n : ℕ) :
    (r.zipIdx n).map f = (l.zipIdx n).map g := by
  refine Classical.byContradiction fun hn => hn ?_
  clear hn
  induction h generalizing n with
  | nil => rfl
  | cons hr _ ih =>
    rw [List.zipIdx_cons,List.zipIdx_cons,List.map_cons,List.map_cons,
      he _ List.mem_cons_self _ hr n,ih (fun z hz => he z (List.mem_cons_of_mem _ hz))]

private theorem paired_pair (σ : Equiv.Perm ℕ) (a b : ℕ) :
    paired σ (Nat.pair a b) = Nat.pair (σ a) b := by
  refine Classical.byContradiction fun hn => hn ?_
  clear hn
  simp [paired]

#print axioms ends_right
#print axioms ends_left
#print axioms terminal_spans
#print axioms zip_map
#print axioms paired_pair
end Wire
open Wire

variable (P : Pass L p x v w q σ)
include P

private theorem Pass.vertex_on (hg : 2 ≤ L.block.g) (hI : I ∈ q.parts)
    {k : ℕ} (hl : I.recd.base.first-1 ≤ k)
    (hu : k ≤ I.recd.base.last + L.block.g - 1) :
    SCB25.bareVtx x.P v k = SCB25.bareVtx x.P w (σ k) := by
  by_cases ht : k ≤ x.t
  · exact congrArg Prod.fst (P.window (by omega) hI (by omega) (by omega) (i := k)).2.1
  · rw [P.outside k (by omega)]
    simp [SCB25.bareVtx,ht]

theorem Pass.terminalFaces_map (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g) (hI : I ∈ q.parts) :
    D4.terminalFaces L x w (recd σ I.recd) =
      (D4.terminalFaces L x v I.recd).map (face d σ) := by
  have hl := coverLocalAll L p x v q hr hg P.record I hI
  have hc := placement_of_records L p x P.record
  obtain ⟨z,hz,hzc⟩ := List.mem_map.mp ((P21.Occurrence.placed_map L p x v).symm ▸ hc :
    q.parts ∈ (P21.Occurrence.placed L p x v).map Prod.snd)
  have ht := A22.Back.term_span hr hg (show (z.1,q.parts) ∈ P21.Occurrence.placed L p x v by
    rw [← hzc]; exact hz) hI
  have he : I.recd.base.term.e = I.recd.base.last := rfl
  have hlt := hl.last
  have h₁ := (P.window (i := I.recd.base.term.s) (by omega) hI (by omega) (by omega)).2.2.1
  have h₂ := (P.window (i := I.recd.base.term.e) (by omega) hI (by omega) (by omega)).2.2.1
  have hs (o : Option ℕ) :
      D4.stars x w (o.map (rid d σ)) (σ I.recd.base.term.s,σ I.recd.base.term.e) =
        (D4.stars x v o (I.recd.base.term.s,I.recd.base.term.e)).map (face d σ) := by
    apply star_map (z := (I.recd.base.term.s,I.recd.base.term.e))
      (z' := (σ I.recd.base.term.s,σ I.recd.base.term.e))
      (a := I.recd.base.first) (b := σ I.recd.base.first) o
      (h₁.trans (Nat.add_comm _ _)) (h₂.trans (Nat.add_comm _ _))
    intro k hk hn
    dsimp only at hk hn
    have hw := P.window (i := k) (by omega) hI (by omega) (by omega)
    exact ⟨hw.2.2.1.trans (Nat.add_comm _ _),congrArg Prod.fst hw.2.1⟩
  unfold D4.terminalFaces
  simp only [List.map_append,rows_map,List.flatMap_map,List.map_flatMap]
  congr 1
  · apply List.flatMap_congr
    intro r h
    exact row_map L r (P.vertex_on hg hI (hl.rows r h).1 (hl.rows r h).2)
  · simp only [recd,base,recTime,first_map]
    cases I.recd.base.tkind <;> first | rfl | exact hs _

open private CX.in_pad from CritFPTAS.CA1V2_P22K_A1_3t_cx

theorem Pass.stretchFaces_map (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g) (hI : I ∈ q.parts)
    {i : ℕ} (hi : i ∈ I.recd.base.strPiv.head?) (o : Option ℕ) :
    D4.stretchFaces L x w (o.map (rid d σ)) (σ i) (σ I.recd.base.tmark) =
      (D4.stretchFaces L x v o i I.recd.base.tmark).map (face d σ) := by
  have hc := placement_of_records L p x P.record
  have hpad := CX.in_pad hr hg hc hI
  have hgg : L.block.toV1.g = L.block.g := rfl
  have hm := mem_Icc.mp (hpad.marks_sub _ (mem_insert_self _ _))
  have hpi := mem_Icc.mp (hpad.marks_sub i (mem_insert_of_mem (by
    cases hp : I.recd.base.strPiv with
    | nil => simp [hp] at hi
    | cons j js => simp [hp] at hi; simp [hi])))
  simp only [ell0,hgg] at hm hpi
  have hj := CX.mark_le hr hg hc hI
  by_cases ht : i ≤ x.t
  · have h₁ := (P.window (i := i) (by omega) hI (by omega) (by omega)).2.2.1
    have h₂ := (P.window (i := I.recd.base.tmark) (by omega) hI (by omega) (by omega)).2.2.1
    apply stretch_map (a := I.recd.base.first) (b := σ I.recd.base.first) L o
      (h₁.trans (Nat.add_comm _ _)) (h₂.trans (Nat.add_comm _ _))
    intro k hk hn
    have hw := P.window (i := k) (by omega) hI (by omega) (by omega)
    exact ⟨hw.2.2.1.trans (Nat.add_comm _ _),hw.2.1⟩
  · have hu := P.le hj
    rw [P.outside i (by omega)]
    simp [D4.stretchFaces,show I.recd.base.tmark+1-i = 0 by omega,
      show σ I.recd.base.tmark+1-i = 0 by omega,show I.recd.base.tmark-i = 0 by omega,
      show σ I.recd.base.tmark-i = 0 by omega]

theorem Pass.decl_map (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g) (hI : I ∈ q.parts)
    (hH : Hist σ I b) :
    (D4.declarations L x w b (recd σ I.recd)).map trim =
      (D4.declarations L x v I.hist I.recd).map (decl d σ) := by
  have hl := coverLocalAll L p x v q hr hg P.record I hI
  have ht := hl.last
  have htags :
      (recd σ I.recd).base.rows.filterMap (D4.tagOf x) =
        I.recd.base.rows.filterMap (D4.tagOf x) := by
    simp only [recd,base,List.filterMap_map]
    rfl
  unfold D4.declarations
  simp only [List.map_append]
  congr 1
  · simp only [recd,base,first_map]
    cases he : I.recd.base.strPiv with
    | nil => rfl
    | cons i is =>
      have hi : i ∈ I.recd.base.strPiv.head? := by simp [he]
      simp only [List.map_cons,List.map_nil,trim,decl,paired_pair,
        P.stretchFaces_map hr hg hI hi]
      rfl
  · rcases Wire.terminal_spans hH with ⟨f,e,att,f',e',att',he,he',hz⟩|⟨u,u',he,he'⟩
    · rw [he,he']
      simp only [List.map_map]
      apply Wire.zip_map hz
      intro z hz' z' hzz n
      have hz₀ : I.recd.base.first ≤ z.2.1 ∧ z.2.2 ≤ I.recd.base.last := by
        rcases List.mem_append.mp hz' with h|h
        · obtain ⟨y,hy,rfl⟩ := List.mem_map.mp h
          exact hl.fixed y hy
        · obtain ⟨y,hy,rfl⟩ := List.mem_map.mp h
          exact hl.att f e att he y hy

      have hs : D4.stars x w none z'.2 = (D4.stars x v none z.2).map (face d σ) := by
        apply star_map (z := z.2) (z' := z'.2) (a := I.recd.base.first) (b := σ I.recd.base.first) none hzz.1 hzz.2
        intro k hk hnk
        have hw := P.window (i := k) (by omega) hI (by omega) (by omega)
        exact ⟨hw.2.2.1.trans (Nat.add_comm _ _),congrArg Prod.fst hw.2.1⟩
      simp only [Function.comp,trim,decl,paired_pair,hs,recd,base]
      rfl
    · rw [he,he']
      simp only [List.map_cons,List.map_nil,trim,decl,paired_pair,htags,
        P.terminalFaces_map hr hg hI]
      rfl

#print axioms Pass.vertex_on
#print axioms Pass.terminalFaces_map
#print axioms Pass.stretchFaces_map
#print axioms Pass.decl_map
end CritFPTAS.CA1V2J.P22.K.A1.P2.Transit
end
