import CritFPTAS.CA1V2_P16K3_ReqLandArms
import CritFPTAS.CA1V2_P16K3_ReqRoleRows

/-! # Contact geometry on role atoms

The same role receives all shifted hits on one terminal word.
Carry the geometry to the clipped rows used by the role encoding.
-/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.ReqLand
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words P16 altAgy altAgy.W2
open Predict P16K P7K P7K.S1 ReqRole
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

variable {d : ℕ} {x : Instc d} {w : Word d x.t} {L : Plan d} {p : Par}
    {c : List (Part d x.t)} {I J : Part d x.t} {q y : D4.Inc d}
    {u v : Atom d x.t}

theorem carrier_head (hd : 2 ≤ d) (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    (hc : c ∈ D8.placements L p x w) (hj : J ∈ c) :
    (firstOfWord J.recd.rx J.recd.base.tmark).map (·.rid) =
      (ReqLayout.back J).head?.map (fun q => q.2.rid) := by
  have hdec := ((of_decide_eq_true (List.mem_filter.mp hc).2).resolve_left
    (List.ne_nil_of_mem hj)).1
  have hf : ((ReqLayout.front J).map Prod.snd).find?
      (fun r => decide (r.wd = J.recd.base.tmark)) = none := by
    refine List.find?_eq_none.mpr ?_
    intro z hz
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hz
    have he := stop_lt hd hr hg hc hj (List.mem_of_mem_take hq) (front_fields hdec hj hq).1
    simp [he.ne]
  rw [firstOfWord,← S3w.rows_snd (ReqScalar.row_parts hdec hj).1,ReqScalar.row_split,
      List.map_append,List.find?_append,hf,Option.none_or]
  cases hb : ReqLayout.back J with
  | nil => rfl
  | cons q qs =>
    have hw := (back_fields hdec hj (q := q) (by rw [hb]; exact List.mem_cons_self)).2
    simp [hw]

theorem carrier_primary (hd : 2 ≤ d) (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    (hc : c ∈ D8.placements L p x w) (hj : J ∈ c)
    (hv : v ∈ ReqRole.atoms (canonPart L p J)) (hy : v.row = some y)
    (hcar : (firstOfWord J.recd.rx J.recd.base.tmark).map (·.rid) = some y.2.rid) :
    v = primary (canonPart L p J) := by
  have hdec := ((of_decide_eq_true (List.mem_filter.mp hc).2).resolve_left
    (List.ne_nil_of_mem hj)).1
  rw [carrier_head hd hr hg hc hj] at hcar
  rcases mem_atoms.mp hv with h|⟨q,hq,rfl⟩
  · exact h
  have hids : J.recd.rids.Nodup := by
    obtain ⟨_,_,_,_,_,hids,_⟩ := (P7.valid_of_placement L p x w hc (List.ne_nil_of_mem hj)).2.2
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hj
    exact hids j (mem_univ _)
  rw [IRec2.rids,← S3w.rows_snd (ReqScalar.row_parts hdec hj).1,ReqScalar.row_split,
    List.map_append,List.map_append] at hids
  have hnd := (List.nodup_append.mp hids).2.1
  change (ReqLayout.back J)[1]? = some q at hq
  change some (ReqRole.clip q) = some y at hy
  obtain rfl := Option.some.inj hy
  change (ReqLayout.back J).head?.map (fun q => q.2.rid) = some q.2.rid at hcar
  cases h : ReqLayout.back J with
  | nil => simp [h] at hq
  | cons a xs =>
    rw [h] at hnd hq hcar
    have he : a.2.rid = q.2.rid := Option.some.inj hcar
    have hm : q ∈ xs := List.mem_of_getElem? (show xs[0]? = some q from hq)
    rw [List.map_cons,List.map_cons] at hnd
    exact ((List.nodup_cons.mp hnd).1 (he.symm ▸
      (show q.2.rid ∈ (xs.map Prod.snd).map (·.rid) from
        List.mem_map_of_mem (List.mem_map_of_mem hm)))).elim

/-- The preceding stretch length is readable from the primary header. -/
def stretchWidth {t : ℕ} (a : Atom d t) : ℕ :=
  match a.hdr with
  | none => 0
  | some h => match (SC.Phi.words h.work.dropLast).map (fun u => u.st.cdPiv.getD 0) with
    | [] => 0
    | i :: _ => a.mark - i

theorem primary_width {hs : List (Replay d x.t)} (hc : c ∈ D4.decorate L p x w hs) (hj : J ∈ c) :
    stretchWidth (primary (canonPart L p J)) = J.recd.base.Gst := by
  rw [IRec.Gst,(ReqLayout.front_spec hc hj).2.1]
  change (match ReqLayout.pivots J.hist with
    | [] => 0
    | i :: _ => J.recd.base.tmark - i) = _
  cases ReqLayout.pivots J.hist <;> rfl

theorem shift_range {hs : List (Replay d x.t)} (hc : c ∈ D4.decorate L p x w hs) (hj : J ∈ c)
    {k : ℕ} (h : ShiftWindow J.recd k) :
    let a := primary (canonPart L p J)
    a.mark ≤ k + stretchWidth a + 1 ∧ k ≤ a.mark + a.span := by
  dsimp only
  rw [primary_width hc hj]
  change J.recd.base.tmark ≤ k + J.recd.base.Gst + 1 ∧
    k ≤ J.recd.base.tmark + J.recd.base.term.span
  rcases h with ⟨hlo,hhi⟩|⟨hkind,hlo,hhi⟩
  · omega
  have he : J.recd.base.tmark = J.recd.base.term.s := by
    obtain ⟨_,hk,ht⟩ := ReqScalar.row_parts hc hj
    rw [hk] at hkind
    rw [(ReqLayout.front_spec hc hj).2.2.1,ht]
    cases hs : D4.terminal J.hist with
    | ob lo hi att => rw [hs] at hkind; simp [D4.kind] at hkind
    | wd u =>
      rw [hs] at hkind
      simp only [D4.kind] at hkind
      cases hu : u.st <;> rw [hu] at hkind <;> simp [kindOf] at hkind <;>
        simp [D4.mark, D4.termRec, hu, WSt.cdPiv]
  unfold SC.Phi.Rec.span
  omega

theorem sending_rows (hu : u ∈ ReqRole.atoms (canonPart L p I)) (hv : v ∈ ReqRole.atoms (canonPart L p J))
    (he : sends u v) (hq : u.row = some q) (hy : v.row = some y) :
    ∃ q₀ ∈ ReqLayout.back I, ∃ y₀ ∈ ReqLayout.back J, ReqRole.clip q₀ = q ∧ ReqRole.clip y₀ = y ∧
      q₀.2.rcv = some y₀.2.rid := by
  obtain ⟨q₀,hq₀,rfl⟩ := row_of_atom hu hq
  obtain ⟨y₀,hy₀,rfl⟩ := row_of_atom hv hy
  obtain ⟨z,hz,_,h⟩ := he
  rw [hq] at hz
  obtain rfl := Option.some.inj hz
  exact ⟨q₀,hq₀,y₀,hy₀,rfl,rfl,h (ReqRole.clip y₀) hy⟩

theorem role_scalar (hd : 2 ≤ d) (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g) (hdc : 1 ≤ L.block.Dc)
    (hw : (x.P.bareRun w).isSome) (hc : c ∈ D8.placements L p x w)
    (hi : I ∈ c) (hj : J ∈ c) (hu : u ∈ ReqRole.atoms (canonPart L p I)) (hv : v ∈ ReqRole.atoms (canonPart L p J))
    (he : sends u v) (hq : u.row = some q) (hy : v.row = some y) (hsc : D4.demand q.1 = true) :
    let X := P2cx.backbone x w
    let A := MatJoint.arm x true q
    let G := fun n => q.2.nm ≠ none → n ≤ L.block.S9 * ((D4.mainLeg q.1).length - 1 + L.block.K9)
    SC.Hrel.IsArm X q.1.pos A ∧
    ((∃ n, n ≤ (D4.mainLeg y.1).length - 1 ∧ G n ∧
      SC.Hrel.RelUn X (L.block.Dc+1) q.1.pos A y.1.pos
        (if y.1.ch = .fore then [SCB25.bareVtx x.P w y.1.pos] else
          (MatJoint.arm x true y).take (n+1))) ∨
     (∃ n, y.1.ch = .mat ∧ n ≤ (D4.testLeg y.1).length - 1 - 1 ∧ G n ∧
      SC.Hrel.RelUn X (L.block.Dc+1) q.1.pos A y.1.pos
        ((MatJoint.arm x false y).take (n+1))) ∨
     (v = primary (canonPart L p J) ∧ ∃ k ≤ x.t,
        v.mark ≤ k + stretchWidth v + 1 ∧ k ≤ v.mark + v.span ∧
        SC.Hrel.G3Sh X (L.block.Dc+1) q.1.pos k A)) := by
  have hdec := ((of_decide_eq_true (List.mem_filter.mp hc).2).resolve_left
    (List.ne_nil_of_mem hi)).1
  have hnow : J.recd.base.tkind ≠ .wall := by
    intro h
    rw [(row_empty hdec hj hv).mpr h] at hy
    contradiction
  obtain ⟨q₀,hq₀,y₀,hy₀,rfl,rfl,hcarr⟩ := sending_rows hu hv he hq hy
  have hnn : (ReqRole.clip q₀).2.nm ≠ none → q₀.2.nm ≠ none := by
    intro h hz
    apply h
    simp [ReqRole.clip,hz]
  obtain ⟨hA,hcases⟩ := scalar_arms hr hg hdc hw hc hi (List.mem_of_mem_drop hq₀)
    hsc hj (List.mem_of_mem_drop hy₀) hcarr hnow
  refine ⟨hA,?_⟩
  rcases hcases with ⟨n,h1,hg',h2⟩|⟨n,hm,h1,hg',h2⟩|⟨k,hk,hs,hc',_,hsh⟩
  · exact .inl ⟨n,h1,fun h => hg' (.inr (hnn h)),h2⟩
  · exact .inr (.inl ⟨n,hm,h1,fun h => hg' (.inr (hnn h)),h2⟩)
  have heq := carrier_primary hd hr hg hc hj hv hy hc'
  obtain ⟨hlo,hhi⟩ := shift_range hdec hj hs
  rw [heq]
  exact .inr (.inr ⟨rfl,k,hk,hlo,hhi,hsh⟩)

theorem role_matrix (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g) (hdc : 1 ≤ L.block.Dc)
    (hw : (x.P.bareRun w).isSome) (hc : c ∈ D8.placements L p x w)
    (hi : I ∈ c) (hj : J ∈ c) (hu : u ∈ ReqRole.atoms (canonPart L p I)) (hv : v ∈ ReqRole.atoms (canonPart L p J))
    (he : sends u v) (hq : u.row = some q) (hy : v.row = some y) (hm : q.1.ch = .mat) :
    let X := P2cx.backbone x w
    let A := (MatJoint.arm x false q).dropLast
    let B := MatJoint.arm x true y
    let a := (D4.testLeg q.1).length - 1 - 1
    let b := (D4.mainLeg y.1).length - 1
    q.2.wd ≠ y.2.wd ∧ y.1.ch = .mat ∧
    SC.Hrel.IsArm X q.1.pos A ∧ A.length = a + 1 ∧
    SC.Hrel.IsArm X y.1.pos B ∧ B.length = b + 1 ∧
    SC.Hrel.RelUn X (L.block.Dc+1) q.1.pos A y.1.pos B ∧
    MatJoint.length q.1 ≤ a + ((D4.mainLeg q.1).length - 1) := by
  obtain ⟨q₀,hq₀,y₀,hy₀,rfl,rfl,hcarr⟩ := sending_rows hu hv he hq hy
  have hq' : q₀ ∈ D4.rows I.recd := List.mem_of_mem_drop hq₀
  have hy' : y₀ ∈ D4.rows J.recd := List.mem_of_mem_drop hy₀
  obtain ⟨hw',hm',_⟩ := matrix_pair hc hi hq' hm hj hy' hcarr
  exact ⟨hw',hm',matrix_arms (f := q₀) (e := y₀) hr hg hdc hw hc hi hq' hm hj hy' hcarr⟩

/-- If the sending and receiving word agree, the unshifted alternatives
are excluded. The carrier is exactly the primary role. -/
theorem role_same_shift (hd : 2 ≤ d) (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g) (hdc : 1 ≤ L.block.Dc)
    (hw : (x.P.bareRun w).isSome) (hc : c ∈ D8.placements L p x w)
    (hi : I ∈ c) (hj : J ∈ c) (hu : u ∈ ReqRole.atoms (canonPart L p I)) (hv : v ∈ ReqRole.atoms (canonPart L p J))
    (he : sends u v) (hq : u.row = some q) (hy : v.row = some y) (hsame : q.2.wd = y.2.wd) :
    D4.demand q.1 = true ∧ v = primary (canonPart L p J) ∧
      ∃ k ≤ x.t, v.mark ≤ k + stretchWidth v + 1 ∧ k ≤ v.mark + v.span ∧
        SC.Hrel.G3Sh (P2cx.backbone x w) (L.block.Dc+1) q.1.pos k (MatJoint.arm x true q) := by
  have hdec := ((of_decide_eq_true (List.mem_filter.mp hc).2).resolve_left
    (List.ne_nil_of_mem hi)).1
  obtain ⟨q₀,hq₀,y₀,hy₀,rfl,rfl,hcarr⟩ := sending_rows hu hv he hq hy
  have hq' : q₀ ∈ D4.rows I.recd := List.mem_of_mem_drop hq₀
  have hy' : y₀ ∈ D4.rows J.recd := List.mem_of_mem_drop hy₀
  obtain ⟨hstop,hw'⟩ := back_fields hdec hj hy₀
  change q₀.2.wd = y₀.2.wd at hsame
  have hout := (same_word hc hi hq' hj hy' hstop hcarr hsame).2.1
  have hv' := P7.valid_of_placement L p x w hc (List.ne_nil_of_mem hi)
  have hsc : D4.demand q₀.1 = true :=
    S3w.demand_iff.mpr ((coupled hv' hi hq').2.2.1.mp (.inr (.inl ⟨_,hout⟩)))
  have hnow := ((fields hdec hj hy').1 hstop).1
  obtain ⟨a,D,f,r,_,_,_,_,howner,hguard,hcase⟩ := scalar_face hr hg hdc hc hi hq' hsc hj hy' hcarr hnow
  have hstr := hguard.resolve_left (not_not.mpr (hsame.trans (hw'.trans howner.symm)))
  obtain ⟨hsh,hk,_,hwindow,hcar,hside⟩ := hcase.resolve_right fun h => by rw [h.1] at hstr; contradiction
  have heq := carrier_primary hd hr hg hc hj hv hy hcar
  have hArm := (scalar_arms hr hg hdc hw hc hi hq' hsc hj hy' hcarr hnow).1
  obtain ⟨hlo,hhi⟩ := shift_range hdec hj hwindow
  rw [heq]
  refine ⟨hsc,rfl,_,hk,hlo,hhi,?_⟩
  have hpi := (P7.placement_info L p x w hr hg hc hi hq').2.1
  have henc : (MatJoint.arm x true q₀).map ConcreteC.vEnc = D4.mainLeg q₀.1 := by
    obtain ⟨wd,nm,s,z,hz,hs⟩ := P22.K.A2.CX.row_shape hc hi hq' (back_fields hdec hi hq₀).1
    have hd' : D4.demand z.1 = true := by unfold D4.demand at hsc ⊢; rwa [hs.ch] at hsc
    obtain ⟨A,_,hlegs,_⟩ := C1c.atSlot_demand hz hd'
    have hmain : D4.mainLeg q₀.1 = A.map ConcreteC.vEnc := by simp [D4.mainLeg,hs.legs,hlegs]
    change ((D4.mainLeg q₀.1).map (ConcreteC.vDec x.P)).map ConcreteC.vEnc = _
    rw [hmain]
    simp [List.map_map,Function.comp_def,ConcreteC.vDec_vEnc]
  rw [← henc] at hsh hside
  exact shift_relation hpi hk hArm hsh hside

end CritFPTAS.CA1V2J.P16.P16K3.ReqLand
