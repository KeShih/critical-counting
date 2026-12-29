import CritFPTAS.CA1V2_P25_R12
import CritFPTAS.CA1V2_P25_Hidden

/-!
# CA-1 v2, P25. Active declaration sizes

Adapt P6:330–415 to bound the whole declaration before removing
demands, including nonstatic rows. Group prefixes with a common
endpoint before summing. A repeated unoriented edge incurs only
the two endpoint charges.
-/
noncomputable section
namespace CritFPTAS.CA1V2J.P25.Volume
open Finset AH ReadoutAsm CA2 SC.Phi SC.Words D4
set_option maxHeartbeats 550000
variable {d t m : ℕ} (L : Plan d) (p : Par) (x : Instc d) (w : Word d x.t)

def cap (d r : ℕ) : ℕ := 3 * (d+2) * d^r

def keys {V : Type} [DecidableEq V] (fs : List (Face V)) : Finset (Key V) :=
  (fs.map (·.tags)).toFinset.biUnion (fun S => S)

private theorem mem_keys {V : Type} [DecidableEq V] {a : Key V} {fs : List (Face V)} :
    a ∈ keys fs ↔ ∃ f ∈ fs, a ∈ f.tags := by
  simp [keys]

private theorem add_keys {V : Type} [DecidableEq V] (fs gs : List (Face V)) :
    (keys (fs ++ gs)).card ≤ (keys fs).card + (keys gs).card := by
  have he : keys (fs ++ gs) = keys fs ∪ keys gs := by
    ext a
    simp only [mem_keys,List.mem_append,mem_union]
    grind
  rw [he]
  exact card_union_le _ _

private theorem cap_ge (hd : 2 ≤ d) {r k : ℕ} (hk : k ≤ r) :
    2 * (3 * d^k) ≤ cap d r := by
  rw [← mul_assoc]
  exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by omega) hk)

private theorem star_card (x : Instc d) (hd : 2 ≤ d) {r : ℕ} (hr : 1 ≤ r) (y : x.V) :
    (physicalSet (SC.Cover.declBalls x.P.GS 1 [y])).card ≤ cap d r := by
  refine card_image_le.trans ?_
  simp only [SC.Cover.declBalls, List.toFinset_cons, List.toFinset_nil, insert_empty_eq,
    singleton_biUnion]
  have h := SCArms.N.geo_cnt_ball_card hd (fun z => x.P.GS_degree_le z) y 1
  exact h.trans ((by omega : 3 * d^1 ≤ 2 * (3 * d^1)).trans (cap_ge hd hr))

private theorem link_card (x : Instc d) (hd : 2 ≤ d) (r : ℕ) (v : ℕ → x.V) (i : ℕ) :
    (physicalSet (SC.Cover.strSet x.P.GS (r-1) v i (i+1))).card ≤ cap d r := by
  classical
  let ball := fun k => SCArms.N.geo_cnt_ball x.P.GS (v k) (r-1)
  have hsub : SC.Cover.strSet x.P.GS (r-1) v i (i+1) ⊆ (Icc i (i+1)).biUnion ball := by
    intro y hy
    rcases mem_union.mp hy with h | h
    · obtain ⟨k,hk,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
      obtain ⟨j,hj,rfl⟩ := List.mem_range'.mp hk
      refine mem_biUnion.mpr ⟨i + 1*j, mem_Icc.mpr ⟨?_,?_⟩, SCArms.N.geo_cnt_mem_ball.mpr ?_⟩
      · omega
      · omega
      · rw [SimpleGraph.edist_self]
        exact bot_le
    · obtain ⟨k,hk,hy⟩ := mem_biUnion.mp h
      obtain ⟨_,p,_,hlen,_⟩ := mem_filter.mp hy
      obtain ⟨hl,hu⟩ := mem_Ico.mp hk
      refine mem_biUnion.mpr ⟨k,mem_Icc.mpr ⟨hl,hu.le⟩,SCArms.N.geo_cnt_mem_ball.mpr ?_⟩
      exact (SimpleGraph.edist_le p).trans (by exact_mod_cast hlen)
  have hb := card_biUnion_le_card_mul (Icc i (i+1)) ball (3 * d^(r-1))
    (fun k _ => SCArms.N.geo_cnt_ball_card hd (fun z => x.P.GS_degree_le z) (v k) (r-1))
  rw [Nat.card_Icc, show i + 1 + 1 - i = 2 by omega] at hb
  exact card_image_le.trans ((card_le_card hsub).trans (hb.trans (cap_ge hd (Nat.sub_le _ _))))

private def Fits {V : Type} (C n : ℕ) (fs : List (Face V)) : Prop :=
  fs.length ≤ n ∧ ∀ f ∈ fs, f.tags.card ≤ C

private theorem Fits.card {V : Type} [DecidableEq V] {C n : ℕ} {fs : List (Face V)}
    (hf : Fits C n fs) : (keys fs).card ≤ n * C := by
  unfold keys
  refine (card_biUnion_le_card_mul _ _ C ?_).trans (Nat.mul_le_mul_right C ?_)
  · intro S hS
    obtain ⟨f,hm,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hS)
    exact hf.2 f hm
  · exact (List.toFinset_card_le _).trans (by rw [List.length_map]; exact hf.1)

private theorem stretch_fit (hd : 2 ≤ d) (L : Plan d) (x : Instc d) (w : Word d x.t)
    (rcv : Option ℕ) (i j : ℕ) :
    Fits (cap d L.block.Dc) (2 * (j+1-i)) (stretchFaces L x w rcv i j) := by
  unfold stretchFaces
  constructor
  · simp only [List.length_append,List.length_map,List.length_range']
    omega
  · intro f hf
    rcases List.mem_append.mp hf with h | h
    · obtain ⟨k,_,rfl⟩ := List.mem_map.mp h
      refine card_image_le.trans ?_
      rw [card_singleton]
      have hd0 : 0 < d := by omega
      exact Nat.succ_le_of_lt (by unfold cap; positivity)
    · obtain ⟨k,_,rfl⟩ := List.mem_map.mp h
      exact link_card x hd _ _ k

private theorem stars_fit (hd : 2 ≤ d) (x : Instc d) (w : Word d x.t)
    {r : ℕ} (hr : 1 ≤ r) (rcv : Option ℕ) (i j : ℕ) :
    Fits (cap d r) (j+1-i) (stars x w rcv (i,j)) := by
  refine ⟨by simp [stars],?_⟩
  intro f hf
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp hf
  exact star_card x hd hr _


private theorem one_cap (hd : 2 ≤ d) (r : ℕ) : 1 ≤ cap d r := by
  have : 0 < d := by omega
  exact Nat.succ_le_of_lt (by unfold cap; positivity)

private theorem vertex_mem (l : List ℕ) (u : ℕ) (hu : u ∈ l) :
    l.head? = some u ∨ ∃ e ∈ legEdges l, u ∈ e.toFinset := by
  induction l with
  | nil => contradiction
  | cons a l ih =>
    rcases List.mem_cons.mp hu with rfl|hu
    · exact .inl rfl
    right
    rcases ih hu with h|⟨e,he,hm⟩
    · cases l with
      | nil => contradiction
      | cons b l =>
        simp only [List.head?_cons,Option.some.injEq] at h
        subst b
        exact ⟨s(a,u), by simp [legEdges], by simp⟩
    · cases l with
      | nil => contradiction
      | cons b l =>
        refine ⟨e,?_,hm⟩
        simp [legEdges] at he ⊢
        exact .inr he

private def vertices (r : RowD) : Finset ℕ :=
  (r.legs.filterMap List.head?).toFinset ∪
    (r.legs.flatMap legEdges).toFinset.biUnion Sym2.toFinset

private theorem vertex_card (r : RowD) :
    (vertices r).card ≤ r.legs.length + 2 * legsEdgeCount r := by
  refine (card_union_le _ _).trans (Nat.add_le_add
    ((List.toFinset_card_le _).trans (List.length_filterMap_le _ _)) ?_)
  rw [mul_comm]
  exact card_biUnion_le_card_mul _ _ _ fun e _ => by
    rw [Sym2.card_toFinset]
    split <;> decide

private theorem all_vertices (r : RowD) (l : List ℕ) (hl : l ∈ r.legs)
    (u : ℕ) (hu : u ∈ l) : u ∈ vertices r := by
  rcases vertex_mem l u hu with h|⟨e,he,hm⟩
  · exact mem_union_left _ (List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨l,hl,h⟩))
  · exact mem_union_right _ (mem_biUnion.mpr
      ⟨e,List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨l,hl,he⟩),hm⟩)

open ConcreteC

private def centers (q : Inc d) : Finset x.V :=
  insert (SCB25.bareVtx x.P w q.1.pos) ((vertices q.1).image (vDec x.P))

private def prefixBall (q : Inc d) (path : List ℕ) : Face x.V :=
  let z := (path.getLast?.map (vDec x.P)).getD (SCB25.bareVtx x.P w q.1.pos)
  ⟨physicalSet (SC.Cover.declBalls x.P.GS (L.block.Dc-1) [z]), q.1.pos, false, false,
    some q.2.rid, path⟩

private def prefixFaces (q : Inc d) : List (Face x.V) :=
  q.1.legs.flatMap fun path =>
    (List.range' 1 path.length).map fun k => prefixBall L x w q (path.take k)

private theorem prefix_card (hd : 2 ≤ d) (q : Inc d) :
    (keys (prefixFaces L x w q)).card ≤
      (q.1.legs.length + 2 * legsEdgeCount q.1 + 1) * cap d L.block.Dc := by
  let S := centers x w q
  let balls := fun z => physicalSet (SC.Cover.declBalls x.P.GS (L.block.Dc-1) [z])
  have hs : S.card ≤ q.1.legs.length + 2 * legsEdgeCount q.1 + 1 :=
    (card_insert_le _ _).trans (Nat.add_le_add_right (card_image_le.trans (vertex_card _)) _)
  have hsub : keys (prefixFaces L x w q) ⊆ S.biUnion balls := by
    intro a ha
    obtain ⟨f,hf,ha⟩ := mem_keys.mp ha
    obtain ⟨l,hl,hf⟩ := List.mem_flatMap.mp hf
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp hf
    refine mem_biUnion.mpr ⟨_,?_,ha⟩
    cases he : (l.take k).getLast? with
    | none => exact mem_insert_self _ _
    | some u =>
      exact mem_insert_of_mem (mem_image.mpr
        ⟨u,all_vertices q.1 l hl u (List.mem_of_mem_take (List.mem_of_getLast? he)),rfl⟩)
  refine (card_le_card hsub).trans ((card_biUnion_le_card_mul S balls (cap d L.block.Dc)
    ?_).trans (Nat.mul_le_mul_right _ hs))
  intro z _
  refine card_image_le.trans ?_
  simp only [SC.Cover.declBalls,List.toFinset_cons,List.toFinset_nil,insert_empty_eq,
    singleton_biUnion]
  have h := SCArms.N.geo_cnt_ball_card hd (fun v => x.P.GS_degree_le v) z (L.block.Dc-1)
  exact h.trans ((by omega : 3 * d^(L.block.Dc-1) ≤ 2 * (3 * d^(L.block.Dc-1))).trans
    (cap_ge hd (Nat.sub_le _ _)))

def rowUnits (q : Inc d) : ℕ := q.1.legs.length + 2 * legsEdgeCount q.1 + 1 + 1

private theorem append_output (hd : 2 ≤ d) (q : Inc d)
    (o : Option (Key x.V)) (path : List ℕ) :
    (keys (prefixFaces L x w q ++ (o.map fun a =>
      (⟨{a},q.1.pos,false,false,some q.2.rid,path⟩ : Face x.V)).toList)).card ≤
      rowUnits q * cap d L.block.Dc := by
  rw [rowUnits,Nat.add_mul,one_mul]
  refine (add_keys _ _).trans (Nat.add_le_add (prefix_card L x w hd q) ?_)
  cases o with
  | none => simp [keys]
  | some a => simpa [keys] using one_cap hd L.block.Dc

theorem row_bound (hd : 2 ≤ d) (hr : 1 ≤ L.block.Dc) (q : Inc d) :
    (keys (rowFaces L x w q)).card ≤ rowUnits q * cap d L.block.Dc := by
  cases hc : q.1.ch with
  | fore =>
    simp only [rowFaces,hc,keys,List.map_cons,List.map_nil,List.toFinset_cons,
      List.toFinset_nil,insert_empty_eq,singleton_biUnion]
    refine (star_card x hd hr _).trans (Nat.le_mul_of_pos_left _ ?_)
    unfold rowUnits; omega
  | stop => simp [rowFaces,hc,keys]
  | _ =>
    simp only [rowFaces,hc]
    exact append_output L x w hd q _ _

private theorem rows_bound (hd : 2 ≤ d) (hr : 1 ≤ L.block.Dc) (qs : List (Inc d)) :
    (keys (qs.flatMap (rowFaces L x w))).card ≤
      (qs.map rowUnits).sum * cap d L.block.Dc := by
  induction qs with
  | nil => simp [keys]
  | cons q qs ih =>
    rw [List.flatMap_cons,List.map_cons,List.sum_cons,Nat.add_mul]
    exact (add_keys _ _).trans (Nat.add_le_add (row_bound L x w hd hr q) ih)

def terminalUnits (I : IRec2 d) :=
  ((D4.rows I).map rowUnits).sum + (I.base.term.e+1-I.base.term.s)

private theorem terminal_bound (hd : 2 ≤ d) (hr : 1 ≤ L.block.Dc) (I : IRec2 d) :
    (keys (terminalFaces L x w I)).card ≤ terminalUnits I * cap d L.block.Dc := by
  unfold terminalFaces terminalUnits
  rw [Nat.add_mul]
  refine (add_keys _ _).trans (Nat.add_le_add (rows_bound L x w hd hr _) ?_)
  cases I.base.tkind <;> first | exact (stars_fit hd x w hr _ _ _).card | simp [keys]

def spanUnits (z : D4.Span) : ℕ := z.2+1-z.1

def frontUnits (I : IRec2 d) : ℕ :=
  match I.base.strPiv with
  | [] => 0
  | i :: _ => 2 * (I.base.tmark+1-i)

def wallUnits (h : Replay d t) (att : List (SC.Phi.Rec d)) :=
  (h.fixed.map spanUnits).sum + (att.map fun a => spanUnits (a.s,a.e)).sum

def units (h : Replay d t) (I : IRec2 d) :=
  frontUnits I + match D4.terminal h with
  | .ob _ _ att => wallUnits h att
  | .wd _ => terminalUnits I

private theorem wall_bound (hd : 2 ≤ d) (hr : 1 ≤ L.block.Dc)
    (spans : List (ℕ × D4.Span)) (k : ℕ)
    (mk : ℕ → ℕ → D4.Span → List (Face x.V) → Declaration x.V)
    (hm : ∀ i j z fs, (mk i j z fs).faces = fs) :
    (((spans.zipIdx k).map fun ⟨(j,z),i⟩ =>
      mk i j z (stars x w none z)).map fun D => D.whole.card).sum ≤
      (spans.map fun q => spanUnits q.2).sum * cap d L.block.Dc := by
  induction spans generalizing k with
  | nil => simp
  | cons a l ih =>
    obtain ⟨j,i,e⟩ := a
    simp only [List.zipIdx_cons,List.map_cons,List.sum_cons,Nat.add_mul]
    refine Nat.add_le_add ?_ (ih (k+1))
    unfold Declaration.whole
    rw [hm]
    exact (stars_fit hd x w hr none i e).card

/-- Size of all receiving sets, counting a common key in two
declarations twice and once per declaration. -/
theorem declarations_bound (hd : 2 ≤ d) (hr : 1 ≤ L.block.Dc)
    (h : Replay d x.t) (I : IRec2 d) :
    ((D4.declarations L x w h I).map fun D => D.whole.card).sum ≤
      units h I * cap d L.block.Dc := by
  simp only [D4.declarations,units,List.map_append,List.sum_append,Nat.add_mul]
  apply Nat.add_le_add
  · cases hf : I.base.strPiv with
    | nil => simp [frontUnits,hf]
    | cons i is =>
      simp only [frontUnits,hf,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
      exact (stretch_fit hd L x w _ _ _).card
  · cases he : D4.terminal h with
    | wd u =>
      simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
      exact terminal_bound L x w hd hr I
    | ob lo hi att =>
      let mk := fun i j (z : D4.Span) fs =>
        (⟨I.base.tmark, Nat.pair I.base.tmark (i+1), decide (I.base.tkind = .wall),
          false,[j,z.1,z.2],fs,∅⟩ : Declaration x.V)
      have ht := wall_bound L x w hd hr ((h.fixed.map (2, ·)) ++
        (att.map fun a => (3,a.s,a.e))) 0 mk (by intros; rfl)
      rw [List.map_append,List.sum_append,List.map_map,List.map_map] at ht
      simpa only [wallUnits,List.map_map,Function.comp_def] using ht

private theorem empty_demands (h : Replay d x.t) (I : IRec2 d) :
    (((D4.declarations L x w h I).map fun D => D.demands.card).sum) ≤ I.base.rows.length := by
  simp only [D4.declarations,List.map_append,List.sum_append]
  cases hf : I.base.strPiv <;> cases ht : D4.terminal h <;>
    simp [List.map_map,Function.comp_def] <;>
    exact (List.toFinset_card_le _).trans (List.length_filterMap_le _ _)

theorem coverPrice_bound (hd : 2 ≤ d) (hr : 1 ≤ L.block.Dc)
    (I : Part d x.t) (hε : 0 < (D6.Grid L p x).ε0) :
    coverPrice L p x w I ≤
      SCAn.A20.a20C (D6.Grid L p x).ε0 ^ I.recd.base.rows.length *
        Real.exp ((D6.Grid L p x).ε0 * (units I.hist I.recd * cap d L.block.Dc : ℕ)) := by
  have hc := SCAn.A20.one_le_a20C hε
  have hn := SCAn.A20.a20C_pos hε
  simp only [coverPrice,tags,D4.tagSets,List.map_map,Function.comp_def,Declaration.tags]
  refine mul_le_mul (pow_le_pow_right₀ hc (empty_demands L x w I.hist I.recd))
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ hε.le)) (Real.exp_pos _).le
    (pow_nonneg hn.le _)
  apply Nat.cast_le.mpr
  refine le_trans ?_ (declarations_bound L x w hd hr I.hist I.recd)
  exact List.sum_le_sum fun _ _ => card_le_card sdiff_subset

def size (fs : List (Frame d t)) :=
  (fs.map fun F => units F.hist F.recd).sum

theorem supply_bound (hd : 2 ≤ d) (hr : 1 ≤ L.block.Dc) (fs : List (Frame d x.t)) :
    supplyBudget L x w fs ≤
      (allRows x fs).length + size fs * cap d L.block.Dc + (allRows x fs).length := by
  refine Nat.add_le_add_right (Nat.add_le_add_left ?_ _) _
  unfold P25.declarations size
  rw [List.map_flatMap]
  induction fs with
  | nil => simp
  | cons F fs ih =>
    simp only [List.flatMap_cons,List.sum_append,List.map_cons,List.sum_cons,Nat.add_mul]
    exact Nat.add_le_add (declarations_bound L x w hd hr F.hist F.recd) ih

theorem incidence (hd : 2 ≤ d) (hr : 1 ≤ L.block.Dc)
    (fs : List (Frame d x.t)) (A : ℝ) (hA : 1 ≤ A)
    (b : Fin (allRows x fs).length → ℕ)
    (hb : ∀ i, ((univ.filter fun j => P25.address x fs j = P25.address x fs i ∧ b j ≤ b i).card : ℝ)
        ≤ A ^ b i)
    (q K : ℕ) (hrows : (allRows x fs).length ≤ q)
    (hs : size fs ≤ K*q) (hc : (∑ i, b i) ≤ q) :
    IncidencePrice L x w fs ((Real.exp (2 + (K:ℝ) * cap d L.block.Dc) * A)^q) := by
  apply incidence_of_starts L x w fs _ A hA b hb
  rw [mul_pow,← Real.exp_nat_mul]
  apply mul_le_mul _ (pow_le_pow_right₀ hA hc) (by positivity) (Real.exp_pos _).le
  apply Real.exp_le_exp.mpr
  have h₁ := (supply_bound L x w hd hr fs).trans
    (Nat.add_le_add (Nat.add_le_add hrows (Nat.mul_le_mul_right _ hs)) hrows)
  refine le_trans (Nat.cast_le.mpr h₁) (le_of_eq ?_)
  push_cast
  ring

end CritFPTAS.CA1V2J.P25.Volume
end
