import CritFPTAS.CA1V2_P16K3_ReqLayout
import CritFPTAS.CA1V2_P7K_S2w_Fibre

/-! Scalar arrow decoding on a fixed layout. The targets are selected
by declaration identifier. Reconstructing the declarations does not
read the labels of the stopped rows. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.ReqScalar
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words P16 P16K P16K2 P16K2S
open scoped Classical
open D4 P7K.S2w ReqLayout
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
set_option autoImplicit false
variable {d m t : ℕ}

section Landing

variable {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t}
    {c : List (Part d x.t)} {hs : List (Replay d x.t)}

def ds (L : Plan d) (x : Instc d) (w : Word d x.t) (c : List (Part d x.t)) :=
  c.flatMap fun I => D4.declarations L x w I.hist I.recd

def Resolved (x : Instc d) (w : Word d x.t) (ds : List (Declaration x.V)) (a : Inc d) : Prop :=
  ∃ (rs : List (Inc d)) (q : Inc d), unw q = q ∧ a ∈ arrows x w ds rs q

theorem ids_nodup (hv : D4.valid L x w c) :
    ((ds L x w c).map Declaration.id).Nodup := by
  obtain ⟨_,_,_,_,_,_,_,_,v9,_⟩ := hv.2.2
  have hnd : (c.map fun I => I.recd.base.tmark).Nodup := by
    rw [List.nodup_iff_injective_get]
    intro i j hij
    simp only [List.get_eq_getElem,List.getElem_map] at hij
    have h := v9 (Fin.cast (List.length_map _) i) (mem_univ _) (Fin.cast (List.length_map _) j)
      (mem_univ _) hij
    exact Fin.ext (by simpa using congrArg Fin.val h)
  rw [ds,List.map_flatMap,List.nodup_flatMap]
  refine ⟨fun F _ => (decls_ids L x w F.hist F.recd).2, ?_⟩
  have hp : c.Pairwise (fun I J => I.recd.base.tmark ≠ J.recd.base.tmark) :=
    List.pairwise_map.mp hnd
  refine hp.imp (fun {F F'} hne => ?_)
  simp only [Function.onFun]
  intro k hk hk'
  obtain ⟨D, hD, rfl⟩ := List.mem_map.mp hk
  obtain ⟨D', hD', hDD⟩ := List.mem_map.mp hk'
  apply hne
  rw [← ((decls_ids L x w F.hist F.recd).1 D hD).2.1,
    ← ((decls_ids L x w F'.hist F'.recd).1 D' hD').2.1, hDD]

theorem resolved_cases {u : List (Declaration x.V)} {q : Inc d} (ha : Resolved x w u q) :
    (D4.demand (scal q).1 = false ∧ q = scal q ∧ q.1.decl = none) ∨
    (D4.demand (scal q).1 = true ∧ ∃ a D, D ∈ u ∧ D4.tagOf x (scal q).1 = some a ∧
      q.1.decl = some D.id ∧ D4.land x w (scal q) a D = some q ∧
      ∃ f ∈ D.faces, a ∈ f.tags) := by
  obtain ⟨rs,r,hr,ha⟩ := ha
  cases hd : D4.demand r.1 with
  | true =>
    have he : scal q = r := (er_arrow hr ha).1 hd
    right
    rw [he]
    refine ⟨hd,?_⟩
    rw [arrows_demand hd] at ha
    split at ha
    · rename_i a htag
      obtain ⟨D,hD,hland⟩ := List.mem_filterMap.mp ha
      obtain ⟨_,f,_,hf,haf,heq⟩ := land_some hland
      exact ⟨a,D,hD,htag,congrArg (fun z : Inc d => z.1.decl) heq,hland,
        f,List.fst_mem_of_mem_zipIdx hf,haf⟩
    · contradiction
  | false =>
    have he : scal q = q := (er_arrow hr ha).2 hd
    have hu := (unw_arrow ha).trans hr
    have hd' : demand q.1 = false := by rw [← demand_unw q,hu,hd]
    left
    rw [he]
    refine ⟨hd',rfl,?_⟩
    have hdecl : r.1.decl = none := congrArg (fun z : Inc d => z.1.decl) hr.symm
    unfold arrows at ha
    split at ha
    · obtain ⟨y,_,hy⟩ := List.mem_filterMap.mp ha
      rw [matchInput_some hy]
      exact hdecl
    · rw [if_neg (by simp [hd])] at ha
      rw [List.mem_singleton.mp ha]
      exact hdecl

theorem landing_unique {u : List (Declaration x.V)} (hn : (u.map Declaration.id).Nodup)
    {r : Inc d} {a : Key x.V} {q q' : Inc d}
    (hq : q ∈ u.filterMap (land x w r a)) (hq' : q' ∈ u.filterMap (land x w r a))
    (he : q.1.decl = q'.1.decl) : q = q' := by
  obtain ⟨D,hD,hd⟩ := List.mem_filterMap.mp hq
  obtain ⟨E,hE,he'⟩ := List.mem_filterMap.mp hq'
  have h : D.id = E.id := by
    obtain ⟨_,_,_,_,_,rfl⟩ := land_some hd
    obtain ⟨_,_,_,_,_,rfl⟩ := land_some he'
    exact Option.some.inj he
  have hDE : D = E := List.inj_on_of_nodup_map hn hD hE h
  subst E
  exact Option.some.inj (hd.symm.trans he')

theorem row_unique {u : List (Declaration x.V)} (hn : (u.map Declaration.id).Nodup)
    {q q' : Inc d} (hq : Resolved x w u q) (hq' : Resolved x w u q')
    (hb : scal q = scal q') (he : q.1.decl = q'.1.decl) : q = q' := by
  obtain ⟨rs,r,hr,ha⟩ := hq
  obtain ⟨rs',r',hr',ha'⟩ := hq'
  have he' : er q = er q' := hb
  have hu : r = r' := by
    have hu := congrArg unw he'
    rwa [unw_er,unw_er,unw_arrow ha,unw_arrow ha',hr,hr'] at hu
  subst r'
  cases hd : demand r.1 with
  | false => exact ((er_arrow hr ha).2 hd).symm.trans (he'.trans ((er_arrow hr ha').2 hd))
  | true =>
    rw [arrows_demand hd] at ha ha'
    split at ha
    · rename_i a htag
      rw [htag] at ha'
      exact landing_unique hn ha ha' he
    · contradiction

theorem build_data {fs : List (Frame d x.t)} (hfr : ∀ F ∈ fs, FrameOK x F)
    {u : List (Declaration x.V)} {rs : List (Inc d)} (ms : List (Inc d))
    {qss : List (List (Inc d))} (hq : List.Forall₂ (fun qs F => qs ∈ AQ x w u rs F) qss fs) :
    ds L x w (build L x w ms fs qss) = dsOf x w L fs ∧
      ∀ I ∈ build L x w ms fs qss, ∀ q ∈ D4.rows I.recd, Resolved x w u q ∧
        (q.1.ch ≠ .stop → q.2.wd = I.recd.base.tmark) := by
  unfold build ds dsOf
  induction hq with
  | nil => exact ⟨rfl,fun _ h => by contradiction⟩
  | @cons qs F qss fs hqs _ ih =>
    have hF := hfr F List.mem_cons_self
    obtain ⟨hi,hj⟩ := ih (fun F' hF' => hfr F' (List.mem_cons_of_mem _ hF'))
    simp only [List.zipWith_cons_cons,List.map_cons,List.flatMap_cons]
    constructor
    · rw [hi]
      congr 1
      change declarations L x w F.hist (D4.signed ms (wfr F qs).recd) = _
      have hb := bare_qs (fun q hq => (hF.row q hq).bare) hqs
      have hu : (D4.rows (D4.signed ms (wfr F qs).recd)).map unw = (D4.rows F.recd).map unw := by
        rw [rows_signed,show D4.rows (wfr F qs).recd = qs from rows_project _ _,hb]
        exact ((List.map_congr_left (fun q hq => (hF.row q hq).bare)).trans (List.map_id _)).symm
      exact decls_congr L x w (h := F.hist) (I := D4.signed ms (wfr F qs).recd) (J := F.recd)
        (by change (qs.map Prod.snd).length = (qs.map Prod.fst).length; simp) hF.len rfl rfl rfl rfl hu
    · intro I hI q hq
      rcases List.mem_cons.mp hI with rfl | hI
      · rw [rows_emit] at hq
        obtain ⟨r,hr,ha⟩ := exists_of_forall₂ (forall₂_arrows hqs) _ hq
        refine ⟨⟨rs,r,(hF.row r hr).bare,ha⟩,?_⟩
        have hu := (unw_arrow ha).trans (hF.row r hr).bare
        have he : (unw q).1.ch = r.1.ch := congrArg (fun a : Inc d => a.1.ch) hu
        have hw : (unw q).2.wd = r.2.wd := congrArg (fun a : Inc d => a.2.wd) hu
        change q.1.ch = r.1.ch at he
        change q.2.wd = r.2.wd at hw
        exact fun hs => hw.trans (hF.wd r hr (he ▸ hs))
      · exact hj I hI q hq

theorem resolved_rows (hc : c ∈ decorate L p x w hs) :
    ∀ I ∈ c, ∀ q ∈ D4.rows I.recd, Resolved x w (ds L x w c) q ∧
      (q.1.ch ≠ .stop → q.2.wd = I.recd.base.tmark) := by
  obtain ⟨fs,hfs,qss,hq,_,rfl⟩ := (mem_decorate x w).mp hc
  have hf : List.Forall₂ (fun F h => F ∈ frames L p x w h) fs hs :=
    List.forall₂_map_right_iff.mp (mem_product.mp hfs)
  have hfr (F) (hF : F ∈ fs) : FrameOK x F := by
    obtain ⟨r,_,hr⟩ := exists_of_forall₂ hf _ hF
    exact frame_ok hr
  let ms := matrix (List.zipWith wfr fs qss)
  obtain ⟨he,hm⟩ := build_data (L := L) hfr ms hq
  rw [← he] at hm
  exact hm

theorem resolved (hc : c ∈ decorate L p x w hs) :
    ∀ q ∈ c.flatMap back, Resolved x w (ds L x w c) q := by
  intro q hq
  obtain ⟨I,hI,hq⟩ := List.mem_flatMap.mp hq
  exact (resolved_rows hc I hI _ (List.mem_of_mem_drop hq)).1

theorem row_parts (hc : c ∈ decorate L p x w hs) {I : Part d x.t} (hi : I ∈ c) :
    I.recd.rx.length = I.recd.base.rows.length ∧
      I.recd.base.tkind = D4.kind (terminal I.hist) ∧
      I.recd.base.term = termRec p.R I.hist.src (terminal I.hist) := by
  have he := (front_spec hc hi).2.2.2.1
  rw [he]
  refine ⟨?_,rfl,rfl⟩
  change ((D4.rows I.recd).map Prod.snd).length = ((D4.rows I.recd).map Prod.fst).length
  rw [List.length_map,List.length_map]

def stamp (q : Inc d) : ℕ × ℕ := (q.2.wd,q.2.rid)

theorem stamp_front {s : D4.Span} {q : Inc d} (hq : q ∈ stopped L x w s) :
    stamp q = (s.1,s.1 * (d+5)) ∧ q.1.ch = .stop := by
  have hh := P7K.S4c.stopped_data L x w hq
  obtain ⟨_,hp,_,hc,_⟩ := hh
  unfold stopped at hq
  dsimp only at hq
  split at hq
  · obtain ⟨r,_,rfl⟩ := List.mem_map.mp hq
    change r.pos = _ at hp
    exact ⟨congrArg (fun n => (s.1,n*(d+5))) hp,hc⟩
  · contradiction

theorem front_info {xs : List D4.Span} {l : List (Inc d)}
    (hf : List.Forall₂ (fun z q => q ∈ stopped L x w z) xs l) :
    l.map stamp = xs.map (fun z => (z.1,z.1 * (d+5))) ∧
    l.filterMap (tagOf x ∘ Prod.fst) = [] ∧
    l.flatMap (rowFaces L x w) = [] := by
  induction hf with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | @cons z q xs l hq _ ih =>
    obtain ⟨he,hc⟩ := stamp_front hq
    have htag : (D4.tagOf x ∘ Prod.fst : Inc d → Option (Key x.V)) q = none := by simp [D4.tagOf,hc]
    have hface : D4.rowFaces L x w q = [] := by simp [D4.rowFaces,hc]
    rw [List.map_cons,List.map_cons,List.flatMap_cons,List.filterMap_cons_none htag,
      hface,List.nil_append,he,ih.1,ih.2.1,ih.2.2]
    exact ⟨rfl,rfl,rfl⟩

theorem first_eq {a b : List (Inc d)} (hm : a.map stamp = b.map stamp) (j : ℕ) :
    (firstOfWord (a.map Prod.snd) j).map (·.rid) =
      (firstOfWord (b.map Prod.snd) j).map (·.rid) := by
  refine Classical.byContradiction fun hbad => hbad ?_
  clear hbad
  unfold firstOfWord
  induction a generalizing b with
  | nil => cases b <;> first | rfl | contradiction
  | cons q a ih =>
    cases b with
    | nil => contradiction
    | cons q' b =>
      obtain ⟨he,hm⟩ := List.cons.inj hm
      have hw : q.2.wd = q'.2.wd := congrArg Prod.fst he
      have hr : q.2.rid = q'.2.rid := congrArg Prod.snd he
      simp only [List.map_cons,List.find?_cons,hw]
      split
      · exact congrArg some hr
      · exact ih hm

theorem row_split (I : Part d t) : D4.rows I.recd = front I ++ back I := by
  refine Classical.byContradiction fun hbad => hbad ?_
  clear hbad
  exact (List.take_append_drop ..).symm

theorem read_back (hc : c ∈ decorate L p x w hs) {I : Part d x.t} (hi : I ∈ c) :
    let z := (back I).map unw
    I.recd.base.rows.filterMap (tagOf x) = z.filterMap (tagOf x ∘ Prod.fst) ∧
      (D4.rows I.recd).flatMap (rowFaces L x w) = z.flatMap (rowFaces L x w) ∧
      (D4.rows I.recd).map stamp =
      ((links I.hist).map (fun z => (z.1,z.1 * (d+5)))) ++ z.map stamp := by
  obtain ⟨hm,ht,hf⟩ := front_info (front_spec hc hi).1
  dsimp only
  rw [← rows_fst (row_parts hc hi).1,List.filterMap_map,row_split,List.filterMap_append,
    List.flatMap_append,List.map_append,hm,ht,hf,List.nil_append,List.nil_append,
    List.filterMap_map,List.flatMap_map,List.map_map]
  exact ⟨rfl,rfl,rfl⟩

theorem decl_eq {c' : List (Part d x.t)} {hs' : List (Replay d x.t)}
    (hc : c ∈ decorate L p x w hs) (hc' : c' ∈ decorate L p x w hs')
    {I J : Part d x.t} (hi : I ∈ c) (hj : J ∈ c')
    (hh : I.hist = J.hist) (hb : (back I).map scal = (back J).map scal) :
    declarations L x w I.hist I.recd = declarations L x w J.hist J.recd := by
  have hu := unw_of_er (l := back I) (l₀ := back J) hb
  obtain ⟨h1,h2,h3⟩ := read_back hc hi
  obtain ⟨h1',h2',h3'⟩ := read_back hc' hj
  rw [hu] at h1 h2
  rw [hu,hh] at h3
  have ht := h1.trans h1'.symm
  have hf := h2.trans h2'.symm
  obtain ⟨hl,hk,hb⟩ := row_parts hc hi
  obtain ⟨hl',hk',hb'⟩ := row_parts hc' hj
  have hC : (firstOfWord I.recd.rx J.recd.base.tmark).map (·.rid) =
      (firstOfWord J.recd.rx J.recd.base.tmark).map (·.rid) := by
    rw [← rows_snd hl,← rows_snd hl']
    exact first_eq (h3.trans h3'.symm) _
  obtain ⟨_,hp,hm,_⟩ := front_spec hc hi
  obtain ⟨_,hp',hm',_⟩ := front_spec hc' hj
  rw [hh] at hk hb hp hm
  have hM := hm.trans hm'.symm
  have hK := hk.trans hk'.symm
  have hB := hb.trans hb'.symm
  have hP := hp.trans hp'.symm
  have hF : terminalFaces L x w I.recd = terminalFaces L x w J.recd := by
    unfold terminalFaces
    dsimp only
    rw [hf,hM,hC,hK,hB]
  unfold declarations
  dsimp only
  rw [hh,hF,hM,hC,hK,hP,ht]

theorem ds_eq {c' : List (Part d x.t)} {hs' : List (Replay d x.t)}
    (hc : c ∈ decorate L p x w hs) (hc' : c' ∈ decorate L p x w hs')
    (hh : c.map Part.hist = c'.map Part.hist)
    (hb : c.map (fun I => (back I).map scal) = c'.map (fun I => (back I).map scal)) :
    ds L x w c = ds L x w c' := by
  suffices ∀ a b : List (Part d x.t), a ⊆ c → b ⊆ c' → a.map Part.hist = b.map Part.hist →
      a.map (fun I => (back I).map scal) = b.map (fun I => (back I).map scal) →
      ds L x w a = ds L x w b from this c c' (List.Subset.refl _) (List.Subset.refl _) hh hb
  intro a
  induction a with
  | nil =>
    intro b _ _ h _
    cases b <;> first | rfl | contradiction
  | cons I a ih =>
    intro b ha hb hh he
    cases b with
    | nil => contradiction
    | cons J b =>
      obtain ⟨hh,hh'⟩ := List.cons.inj hh
      obtain ⟨he,he'⟩ := List.cons.inj he
      exact congrArg₂ List.append
        (decl_eq hc hc' (ha List.mem_cons_self) (hb List.mem_cons_self) hh he)
        (ih b (fun y hy => ha (List.mem_cons_of_mem _ hy))
          (fun y hy => hb (List.mem_cons_of_mem _ hy)) hh' he')

theorem recover_flat {u : List (Declaration x.V)} (hn : (u.map Declaration.id).Nodup)
    {l l' : List (Inc d)}
    (ha : ∀ q ∈ l, Resolved x w u q) (hb : ∀ q ∈ l', Resolved x w u q)
    (he : l.map scal = l'.map scal)
    (hd : l.map (fun q => q.1.decl) = l'.map (fun q => q.1.decl)) :
    l = l' := by
  induction l generalizing l' with
  | nil => cases l' <;> first | rfl | contradiction
  | cons q l ih =>
    cases l' with
    | nil => contradiction
    | cons q' l' =>
      obtain ⟨he,he'⟩ := List.cons.inj he
      obtain ⟨hd,hd'⟩ := List.cons.inj hd
      exact congrArg₂ List.cons (row_unique hn (ha _ List.mem_cons_self)
        (hb _ List.mem_cons_self) he hd) (ih (fun y hy => ha y (List.mem_cons_of_mem _ hy))
          (fun y hy => hb y (List.mem_cons_of_mem _ hy)) he' hd')

theorem unflatten {l l' : List (Part d t)}
    (he : l.map (fun I => (back I).map scal) = l'.map (fun I => (back I).map scal))
    (hf : l.flatMap back = l'.flatMap back) : l.map back = l'.map back := by
  refine Classical.byContradiction fun hbad => hbad ?_
  clear hbad
  induction l generalizing l' with
  | nil => cases l' <;> first | rfl | contradiction
  | cons I l ih =>
    cases l' with
    | nil => contradiction
    | cons J l' =>
      obtain ⟨he,he'⟩ := List.cons.inj he
      have hl : (back I).length = (back J).length := by
        simpa only [List.length_map] using congrArg List.length he
      rw [List.flatMap_cons,List.flatMap_cons] at hf
      have hi : back I = back J := by
        have hh := congrArg (List.take (back I).length) hf
        rw [List.take_left,hl,List.take_left] at hh
        exact hh
      rw [hi] at hf
      exact congrArg₂ List.cons hi (ih he' (List.append_cancel_left hf))

end Landing

variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par)
    (x : Instc d) (w : Word d x.t) (hx : OK (plan hd Q ε h).K ε p x)
local notation "L₀" => (plan hd Q ε h)
local notation "C₀" => (D8.placements L₀ p x w)
local notation "Ω₀" => (Comp hd Q ε h p x w)
local notation "E₀" => (P1.ePl hd Q ε h p x w hx)
local notation "c₀" => (fun γ : Ω₀ => List.get C₀ (Subtype.val γ))
local notation "β₀" => (ReqLayout.branch hd Q ε h p x w hx)
local notation "τ₀" => (ReqLayout.template hd Q ε h p x w hx)

theorem branch_eq {γ β : Ω₀} (ht : τ₀ γ = τ₀ β)
    (hb : (c₀ γ).map (fun I => (back I).map scal) = (c₀ β).map (fun I => (back I).map scal))
    (hdcl : ((c₀ γ).flatMap back).map (fun q => q.1.decl) =
      ((c₀ β).flatMap back).map (fun q => q.1.decl)) : β₀ γ = β₀ β := by
  have hc := decorated hd Q ε h p x w hx γ
  have hc' := decorated hd Q ε h p x w hx β
  have hv : D4.valid L₀ x w (c₀ γ) := by
    have hpl := (P21.Occurrence.placed_mem L₀ p x w).mp (E₀ γ.1).2
    rw [P1.ePl_spec] at hpl
    exact (hpl.2.resolve_left γ.2.1).2
  obtain ⟨hl,hm⟩ := Prod.mk.inj ht
  have he := ds_eq hc hc' (Prod.mk.inj hl).2 hb
  have hr := resolved hc'
  rw [← he] at hr
  refine ReqLayout.branch_eq hd Q ε h p x w hx hl hm (unflatten hb
    (recover_flat (ids_nodup hv) (resolved hc) hr ?_ hdcl))
  rw [List.map_flatMap,List.map_flatMap,List.flatMap_def,List.flatMap_def,hb]

end CritFPTAS.CA1V2J.P16.P16K3.ReqScalar
end
