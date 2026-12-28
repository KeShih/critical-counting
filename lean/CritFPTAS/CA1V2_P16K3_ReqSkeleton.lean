import CritFPTAS.CA1V2_P16K3_ReqScalar
import CritFPTAS.CA1V2_P16K3_ReqScalarMass
import CritFPTAS.CA1V2_P25_Supply

/-! A declaration target is supplied by the fixed skeleton or by one
ordinary row of a terminal word. A row keeps the identifier of its word. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.ReqScalar
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words P16 P16K P16K2 P16K2S
open scoped Classical
open D4 P7K.S2w ReqLayout
set_option maxHeartbeats 850000
set_option maxRecDepth 4096
set_option autoImplicit false
variable {d m t : ℕ}

def shell (I : IRec2 d) := D4.project I.base []
def skeletonDs (L : Plan d) (x : Instc d) (w : Word d x.t) (c : List (Part d x.t)) :=
  c.flatMap fun I => declarations L x w I.hist (shell I.recd)
def rowDecl (L : Plan d) (x : Instc d) (w : Word d x.t) (q : Inc d) : Declaration x.V :=
  ⟨q.2.wd,Nat.pair q.2.wd 1,false,false,[],rowFaces L x w q,∅⟩

section Declarations
variable {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t}
    {c : List (Part d x.t)} {hs : List (Replay d x.t)}

theorem shell_decl {c' : List (Part d x.t)} {hs' : List (Replay d x.t)}
    (hc : c ∈ decorate L p x w hs) (hc' : c' ∈ decorate L p x w hs')
    {I J : Part d x.t} (hi : I ∈ c) (hj : J ∈ c')
    (hh : I.hist = J.hist) :
    declarations L x w I.hist (shell I.recd) = declarations L x w J.hist (shell J.recd) := by
  obtain ⟨_,hp,hm,_⟩ := front_spec hc hi
  obtain ⟨_,hp',hm',_⟩ := front_spec hc' hj
  obtain ⟨_,hk,hb⟩ := row_parts hc hi
  obtain ⟨_,hk',hb'⟩ := row_parts hc' hj
  rw [hh] at hk hb hp hm ⊢
  exact decls_congr L x w (I := shell I.recd) (J := shell J.recd) rfl rfl (hm.trans hm'.symm) (hk.trans hk'.symm)
    (hp.trans hp'.symm) (hb.trans hb'.symm) rfl

theorem skeleton_eq {c' : List (Part d x.t)} {hs' : List (Replay d x.t)}
    (hc : c ∈ decorate L p x w hs) (hc' : c' ∈ decorate L p x w hs')
    (hh : c.map Part.hist = c'.map Part.hist) :
    skeletonDs L x w c = skeletonDs L x w c' := by
  suffices ∀ a b : List (Part d x.t), a ⊆ c → b ⊆ c' → a.map Part.hist = b.map Part.hist →
      skeletonDs L x w a = skeletonDs L x w b from
    this c c' (List.Subset.refl _) (List.Subset.refl _) hh
  intro a
  induction a with
  | nil =>
    intro b _ _ h
    cases b <;> first | rfl | contradiction
  | cons I a ih =>
    intro b ha hb hh
    cases b with
    | nil => contradiction
    | cons J b =>
      obtain ⟨hh,hh'⟩ := List.cons.inj hh
      exact congrArg₂ List.append
        (shell_decl hc hc' (ha List.mem_cons_self) (hb List.mem_cons_self) hh)
        (ih b (fun y hy => ha (List.mem_cons_of_mem _ hy))
          (fun y hy => hb (List.mem_cons_of_mem _ hy)) hh')

theorem front_shell {I : IRec2 d} {r : Inc d} {D : Declaration x.V}
    (hm : D ∈ frontD L x w I) (ha : accepts x r D) :
    ∃ D' ∈ frontD L x w (shell I), D.id = D'.id ∧ accepts x r D' := by
  have hh : (shell I).base.strPiv = I.base.strPiv := rfl
  cases hp : I.base.strPiv <;> simp only [frontD,hh,hp] at hm ⊢
  · contradiction
  · obtain rfl := List.mem_singleton.mp hm
    refine ⟨_,List.mem_singleton_self _,rfl,ha.1,?_⟩
    obtain ⟨a,hm,hk⟩ := ha.2
    refine ⟨a,?_,hk⟩
    simp only [Declaration.whole,stretchFaces,List.map_append,List.map_map,Function.comp_def] at hm ⊢
    exact hm

def extra (x : Instc d) (w : Word d x.t) (I : IRec2 d) :=
  match I.base.tkind with
  | .O | .P => D4.stars x w ((firstOfWord I.rx I.base.tmark).map RowX.rid) (I.base.term.s,I.base.term.e)
  | _ => []

theorem extra_shell (x : Instc d) (w : Word d x.t) (I : IRec2 d) :
    (extra x w I).map Face.tags = (extra x w (shell I)).map Face.tags := by
  refine Classical.byContradiction fun hbad => hbad ?_
  clear hbad
  cases hk : I.base.tkind <;>
    simp [extra,shell,D4.project,hk,D4.stars,List.map_map,Function.comp_def]

theorem word_shell {I : Part d x.t} {r : Inc d} {u : WWord d}
    (hc : c ∈ decorate L p x w hs) (hi : I ∈ c)
    (ha : accepts x r (backW L x w I.recd u)) :
    accepts x r (backW L x w (shell I.recd) u) ∨
      ∃ q ∈ back I, (backW L x w I.recd u).id = (rowDecl L x w q).id ∧
        accepts x r (rowDecl L x w q) := by
  obtain ⟨a,hm,hk⟩ := ha.2
  obtain ⟨f,hf,haf⟩ := (mem_whole x).mp hm
  change f ∈ (D4.rows I.recd).flatMap (rowFaces L x w) ++ extra x w I.recd at hf
  rcases List.mem_append.mp hf with hf | hf
  · right
    rw [row_split,List.flatMap_append,(front_info (front_spec hc hi).1).2.2,List.nil_append] at hf
    obtain ⟨q,hq,hf⟩ := List.mem_flatMap.mp hf
    have hq' : q.1.ch ≠ .stop := by
      intro he
      simp [rowFaces,he] at hf
    have hw := (resolved_rows hc I hi q (List.mem_of_mem_drop hq)).2 hq'
    refine ⟨q,hq,congrArg (fun i => Nat.pair i 1) hw.symm,?_,a,
      (mem_whole x).mpr ⟨f,hf,haf⟩,hk⟩
    change r.2.wd ≠ q.2.wd ∨ false = true
    rw [hw]
    exact ha.1
  · left
    have ht : f.tags ∈ (extra x w (shell I.recd)).map Face.tags := by
      rw [← extra_shell]
      exact List.mem_map_of_mem hf
    obtain ⟨g,hg,hg'⟩ := List.mem_map.mp ht
    refine ⟨ha.1,a,(mem_whole x).mpr ⟨g,hg,?_⟩,hk⟩
    rwa [hg']

theorem local_shell {r : Inc d} {D : Declaration x.V} {I : Part d x.t}
    (hc : c ∈ decorate L p x w hs) (hi : I ∈ c)
    (hm : D ∈ declarations L x w I.hist I.recd) (ha : accepts x r D) :
    (∃ D' ∈ declarations L x w I.hist (shell I.recd), D.id = D'.id ∧ accepts x r D') ∨
      ∃ q ∈ back I, D.id = (rowDecl L x w q).id ∧ accepts x r (rowDecl L x w q) := by
  rw [decls_eq] at hm ⊢
  rcases List.mem_append.mp hm with hm | hm
  · obtain ⟨E,hE,he,h⟩ := front_shell hm ha
    exact .inl ⟨E,List.mem_append_left _ hE,he,h⟩
  cases ht : terminal I.hist with
  | ob lo hi att =>
    have he : backD L x w I.hist I.recd = backD L x w I.hist (shell I.recd) := by
      unfold backD
      rw [ht]
      rfl
    exact .inl ⟨D,List.mem_append_right _ (he ▸ hm),rfl,ha⟩
  | wd u =>
    rw [backD_wd L x w ht] at hm ⊢
    obtain rfl := List.mem_singleton.mp hm
    exact (word_shell hc hi ha).imp_left fun h =>
      ⟨_,List.mem_append_right _ (List.mem_singleton_self _),rfl,h⟩

theorem target_exists {u : List (Declaration x.V)} {r : Inc d}
    (hd : demand r.1 = true) {i : Option ℕ} :
    i ∈ targets x u r ↔ ∃ E ∈ u, some E.id = i ∧ accepts x r E := by
  simp only [targets,if_pos hd,List.mem_map,List.mem_filter,decide_eq_true_eq]
  constructor
  · rintro ⟨D,⟨hD,h⟩,he⟩
    exact ⟨D,hD,he,h⟩
  · rintro ⟨D,hD,he,h⟩
    exact ⟨D,⟨hD,h⟩,he⟩

theorem targets_local {r : Inc d} {i : Option ℕ}
    (hc : c ∈ decorate L p x w hs) (hm : i ∈ targets x (ds L x w c) r) :
    i ∈ targets x (skeletonDs L x w c) r ∨
      ∃ q ∈ c.flatMap back, i ∈ targets x [rowDecl L x w q] r := by
  cases hd : demand r.1 with
  | false =>
    left
    simpa only [targets,hd,Bool.false_eq_true,if_false] using hm
  | true =>
    obtain ⟨D,hD,rfl,ha⟩ := (target_exists hd).mp hm
    obtain ⟨I,hi,hD⟩ := List.mem_flatMap.mp hD
    rcases local_shell hc hi hD ha with ⟨E,hE,he,h⟩ | ⟨q,hq,he,h⟩
    · exact .inl ((target_exists hd).mpr
        ⟨E,List.mem_flatMap.mpr ⟨I,hi,hE⟩,congrArg some he.symm,h⟩)
    · exact .inr ⟨q,List.mem_flatMap.mpr ⟨I,hi,hq⟩,(target_exists hd).mpr
        ⟨_,List.mem_singleton_self _,congrArg some he.symm,h⟩⟩

theorem targets_nodup {u : List (Declaration x.V)} (r : Inc d)
    (hn : (u.map Declaration.id).Nodup) : (targets x u r).Nodup := by
  unfold targets
  split
  · refine List.Nodup.map_on (fun D hD E hE he => ?_) ((List.Nodup.of_map _ hn).filter _)
    exact List.inj_on_of_nodup_map hn (List.mem_filter.mp hD).1
      (List.mem_filter.mp hE).1 (Option.some.inj he)
  · exact List.nodup_singleton _

theorem row_cost (L : Plan d) (x : Instc d) (w : Word d x.t) (r : Inc d)
    (hd : demand r.1 = true) (qs : List (Inc d)) :
    ((qs.flatMap fun q => targets x [rowDecl L x w q] r).length : ℝ) =
    (qs.map fun q => if accepts x r (rowDecl L x w q) then (1 : ℝ) else 0).sum := by
  induction qs with
  | nil => simp
  | cons q qs ih =>
    rw [List.flatMap_cons,List.length_append,Nat.cast_add,ih,List.map_cons,List.sum_cons]
    by_cases h : accepts x r (rowDecl L x w q) <;> simp [targets,hd,h]

theorem rate_local (hc : c ∈ decorate L p x w hs) (hv : D4.valid L x w c) (r : Inc d) :
    rate x (ds L x w c) r ≤ rate x (skeletonDs L x w c) r +
      ((c.flatMap back).map fun q => if accepts x r (rowDecl L x w q) then (1 : ℝ) else 0).sum := by
  cases hd : demand r.1 with
  | false =>
    rw [rate_one x _ hd,rate_one x _ hd]
    exact le_add_of_nonneg_right (List.sum_nonneg fun a ha => by
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp ha
      exact ite_nonneg zero_le_one le_rfl)
  | true =>
    let a := targets x (ds L x w c) r
    let b := targets x (skeletonDs L x w c) r ++
      (c.flatMap back).flatMap fun q => targets x [rowDecl L x w q] r
    have he : a.toFinset ⊆ b.toFinset := by
      intro i hi
      rcases targets_local hc (List.mem_toFinset.mp hi) with h | h
      · exact List.mem_toFinset.mpr (List.mem_append_left _ h)
      · exact List.mem_toFinset.mpr (List.mem_append_right _ (List.mem_flatMap.mpr h))
    have hn := (card_le_card he).trans (List.toFinset_card_le _)
    rw [List.toFinset_card_of_nodup (targets_nodup _ (ids_nodup hv))] at hn
    rw [rate,rate,← row_cost L x w r hd,← Nat.cast_add,← List.length_append]
    exact Nat.cast_le.mpr hn

end Declarations

section Family
variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par)
    (x : Instc d) (w : Word d x.t) (hx : OK (plan hd Q ε h).K ε p x)
local notation "L₀" => (plan hd Q ε h)
local notation "C₀" => (D8.placements L₀ p x w)
local notation "Ω₀" => (Comp hd Q ε h p x w)
local notation "E₀" => (P1.ePl hd Q ε h p x w hx)
local notation "c₀" => (fun γ : Ω₀ => List.get C₀ (Subtype.val γ))
local notation "τ₀" => (ReqLayout.template hd Q ε h p x w hx)

theorem targets_skeleton {γ ref : Ω₀} {r : Inc d} {i : Option ℕ}
    (ht : τ₀ γ = τ₀ ref) (hm : i ∈ targets x (ds L₀ x w (c₀ γ)) r) :
    i ∈ targets x (skeletonDs L₀ x w (c₀ ref)) r ∨
      ∃ q ∈ (c₀ γ).flatMap back, i ∈ targets x [rowDecl L₀ x w q] r := by
  have hc := decorated hd Q ε h p x w hx γ
  rw [← skeleton_eq hc (decorated hd Q ε h p x w hx ref) (Prod.mk.inj (Prod.mk.inj ht).1).2]
  exact targets_local hc hm

theorem rate_skeleton {γ ref : Ω₀} (r : Inc d) (ht : τ₀ γ = τ₀ ref) :
    rate x (ds L₀ x w (c₀ γ)) r ≤ rate x (skeletonDs L₀ x w (c₀ ref)) r +
      (((c₀ γ).flatMap back).map fun q =>
        if accepts x r (rowDecl L₀ x w q) then (1 : ℝ) else 0).sum := by
  have hc := decorated hd Q ε h p x w hx γ
  have hv : D4.valid L₀ x w (c₀ γ) := by
    have hpl := (P21.Occurrence.placed_mem L₀ p x w).mp (E₀ γ.1).2
    rw [P1.ePl_spec] at hpl
    exact (hpl.2.resolve_left γ.2.1).2
  rw [← skeleton_eq hc (decorated hd Q ε h p x w hx ref) (Prod.mk.inj (Prod.mk.inj ht).1).2]
  exact rate_local hc hv r

end Family

open P25.Volume in
theorem row_size (hd : 2 ≤ d) (L : Plan d) (x : Instc d) (w : Word d x.t)
    (hr : 1 ≤ L.block.Dc) (q : Inc d) :
    (rowDecl L x w q).whole.card ≤ rowUnits q * cap d L.block.Dc :=
  row_bound L x w hd hr q

open P25.Volume in
theorem volume_units (hd : 2 ≤ d) (L : Plan d) (x : Instc d) (w : Word d x.t)
    (hr : 1 ≤ L.block.Dc) (c : List (Part d x.t)) :
    volume x (skeletonDs L x w c) ≤
      (((c.map fun I => units I.hist (shell I.recd)).sum * cap d L.block.Dc : ℕ) : ℝ) := by
  induction c with
  | nil => simp [volume,skeletonDs]
  | cons I c ih =>
    simp only [volume,skeletonDs,List.flatMap_cons,List.map_append,List.sum_append,
      List.map_cons,List.sum_cons,Nat.add_mul,Nat.cast_add] at ih ⊢
    refine add_le_add ?_ ih
    simpa only [Nat.cast_list_sum,List.map_map,Function.comp_def] using
      (Nat.cast_le (α := ℝ) |>.mpr (declarations_bound L x w hd hr I.hist (shell I.recd)))


section Extent
open P25.Volume SC.Phi.N SC.Phi.N.lemmaB_inj_aux P3
open private P25.Volume.front_le P25.Volume.aligned P25.Volume.Pivots from CritFPTAS.CA1V2_P25_Supply
open private P5.group_proper P5.Before P5.Proper P5.terminal_local from CritFPTAS.CA1V2_P5

theorem extent_bound {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t}
    {c : List (Part d x.t)} {hs : List (Replay d x.t)}
    (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    {a : Replay d x.t} {n : ℕ} (ha : a ∈ P3.layer L p x w n)
    {bs : List (Block d)} (hbs : bs ∈ group L.block.g a a.work [])
    {B : Block d} (hb : B ∈ bs) (hc : c ∈ decorate L p x w hs)
    {I : Part d x.t} (hi : I ∈ c)
    (hh : I.hist = restrictTo L.block.g p.R a B) :
    units I.hist (shell I.recd) ≤ 4 * spanUnits B.span := by
  have hv := (P3.layer_valid p x L w hr hg ha).1
  have hp := P5.group_proper (Barrier.all_gaps hv.gap hv.lohi) hv.lohi
    (by simp [P5.Before]) bs hbs B hb
  have hA := P25.Volume.aligned hv (List.Subset.refl a.work) (by simp [P25.Volume.Pivots]) bs hbs B hb
  have hf : frontUnits (shell I.recd) ≤ 2 * spanUnits B.span := by
    have he : frontUnits (shell I.recd) =
        frontUnits (D4.project (D4.skeleton p.R I.hist I.recd.base.tslot) []) := by
      rw [(front_spec hc hi).2.2.2.1]
      rfl
    rw [he,hh]
    exact P25.Volume.front_le _ _ hp hA
  have ht := (row_parts hc hi).2.2
  rw [hh,P5.terminal_local] at ht
  have hs := hp.1
  have he : B.span.2 = B.terminal.hi := rfl
  rw [units,hh,P5.terminal_local]
  cases hB : B.terminal with
  | wd u =>
    rw [hB] at ht hs he
    have hu : terminalUnits (shell I.recd) ≤ spanUnits B.span := by
      change 0 + (I.recd.base.term.e + 1 - I.recd.base.term.s) ≤ B.span.2 + 1 - B.span.1
      rw [ht]
      change 0 + (u.e + 1 - u.s) ≤ _
      change B.span.1 ≤ u.s at hs
      change B.span.2 = u.e at he
      omega
    change frontUnits (shell I.recd) + terminalUnits (shell I.recd) ≤ _
    omega
  | ob lo z att =>
    have hw := wall_bound_of_group L p x w hr hg ha hbs hb hB
    rw [hB] at hs he
    have hu : spanUnits (lo,z) ≤ spanUnits B.span := by
      change B.span.1 ≤ lo at hs
      change B.span.2 = z at he
      change z+1-lo ≤ B.span.2+1-B.span.1
      omega
    change frontUnits (shell I.recd) + wallUnits (restrictTo L.block.g p.R a B) att ≤ _
    omega

variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par)
    (x : Instc d) (w : Word d x.t) (hx : OK (plan hd Q ε h).K ε p x)
local notation "L₀" => (plan hd Q ε h)
local notation "C₀" => (D8.placements L₀ p x w)
local notation "Ω₀" => (Comp hd Q ε h p x w)
local notation "E₀" => (P1.ePl hd Q ε h p x w hx)
local notation "c₀" => (fun γ : Ω₀ => List.get C₀ (Subtype.val γ))

include hx in
theorem shell_units (γ : Ω₀) {I : Part d x.t} (hi : I ∈ c₀ γ) :
    units I.hist (shell I.recd) ≤ 4 * (I.recd.base.last + 1 - I.recd.base.first) := by
  have hk := (P21.Occurrence.placed_mem L₀ p x w).mp (E₀ γ.1).2
  rw [P1.ePl_spec] at hk
  obtain ⟨bs,hbs,he⟩ := P21.Occurrence.layout_of_split (P3.perm_bound x w) hk.1.1 hk.1.2
  obtain ⟨B,hB,hf,hl,_,hh⟩ := altAgy.W2.forall2_mem_left
    (altAgy.W2.forall2_shape_of_layout he hk.2) hi
  let a := P21.Path.replayAt L₀ p x (permanents x.P w) (E₀ γ.1).1.1
  have ha : a ∈ P3.layer L₀ p x w (CA1V2J.rounds L₀ p x (permanents x.P w)) :=
    P21.Slice.final_mem hk.1.1
  rw [hf,hl]
  exact extent_bound hx.1 (P1.g_two hd Q ε h) ha hbs hB
    (decorated hd Q ε h p x w hx γ) hi hh

include hx in
theorem volume_skeleton (γ : Ω₀) :
    volume x (skeletonDs L₀ x w (c₀ γ)) ≤
    ((4 * ((c₀ γ).map fun I => I.recd.base.last + 1 - I.recd.base.first).sum *
      P25.Volume.cap d (L₀).block.Dc : ℕ) : ℝ) := by
  have hD : 1 ≤ (L₀).block.Dc := by
    change 1 ≤ D0.last d (D0.small hd ε) + 1
    omega
  refine le_trans (volume_units hd L₀ x w hD _) (Nat.cast_le.mpr (Nat.mul_le_mul_right _ ?_))
  rw [← List.sum_map_mul_left]
  exact List.sum_le_sum (fun I hi => shell_units hd Q ε h p x w hx γ hi)

end Extent



section Menu
open private P25.Volume.LeanRow P25.Volume.terminal_legs P25.Volume.slot_legs
  P25.Volume.side_legs from CritFPTAS.CA1V2_P25_Supply
variable (L : Plan d) (x : Instc d) (w : Word d x.t)

theorem row_eq_of_unw {q q' : Inc d} (he : unw q = unw q') :
    rowDecl L x w q = rowDecl L x w q' := by
  refine Classical.byContradiction fun hbad => hbad ?_
  clear hbad
  have h := congrArg (rowDecl L x w) he
  exact h

theorem targets_eq_of_unw (u : List (Declaration x.V)) {q q' : Inc d}
    (he : unw q = unw q') : targets x u q = targets x u q' := by
  refine Classical.byContradiction fun hbad => hbad ?_
  clear hbad
  have h := congrArg (targets x u) he
  exact h

theorem row_traj (hd : 2 ≤ d) (hr : 1 ≤ L.block.Dc) (q : Inc d)
    (h1 : q.1.legs.length ≤ 2) (h2 : q.1.traj = legsEdgeCount q.1) :
    (rowDecl L x w q).whole.card ≤ (4 + 2 * q.1.traj) * P25.Volume.cap d L.block.Dc := by
  refine (row_size hd L x w hr q).trans (Nat.mul_le_mul_right _ ?_)
  unfold P25.Volume.rowUnits
  omega

theorem terminal_row (hd : 2 ≤ d) (hr : 1 ≤ L.block.Dc)
    {a : Replay d x.t} {s : Fin d} {l : List (Inc d)} (hl : l ∈ terminalRows L x w a s)
    {q : Inc d} (hq : q ∈ l) :
    (rowDecl L x w q).whole.card ≤ (4 + 2 * q.1.traj) * P25.Volume.cap d L.block.Dc := by
  obtain ⟨h1,h2⟩ := P25.Volume.terminal_legs L x w a s l hl q hq
  exact row_traj L x w hd hr q h1 h2

theorem slot_row (hd : 2 ≤ d) (hr : 1 ≤ L.block.Dc)
    {n i : ℕ} {a : Option (TieName d)} {s : Fin d} {q : Inc d}
    (hq : q ∈ atSlot L x w n i a s) :
    (rowDecl L x w q).whole.card ≤ (4 + 2 * q.1.traj) * P25.Volume.cap d L.block.Dc := by
  obtain ⟨h1,h2⟩ := P25.Volume.slot_legs L x w n i a s q hq
  exact row_traj L x w hd hr q h1 h2

theorem side_row (hd : 2 ≤ d) (hr : 1 ≤ L.block.Dc)
    {a : Replay d x.t} {u : WWord d} {R : Role} {b : Side d} {q : Inc d}
    (hq : q ∈ sideMenu L x w a u R b) :
    (rowDecl L x w q).whole.card ≤ (4 + 2 * q.1.traj) * P25.Volume.cap d L.block.Dc := by
  obtain ⟨h1,h2⟩ := P25.Volume.side_legs L x w a u R b q hq
  exact row_traj L x w hd hr q h1 h2

end Menu

end CritFPTAS.CA1V2J.P16.P16K3.ReqScalar
end
