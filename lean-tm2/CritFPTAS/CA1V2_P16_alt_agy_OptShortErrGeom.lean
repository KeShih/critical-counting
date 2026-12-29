import CritFPTAS.CA1V2_P16_alt_agy_OptShortSum

/-!
# Directional short-arm geometry for all U2 terminal terms

A nonzero term enforces the backwards cap even when it is a low correction
or a high difference. The same geometric truncation therefore applies to
the static contributions and to the marked error menus.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.altAgy

open Finset MeasureTheory AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words D4 P21 P12 P12.altCodex P16
open AH.N.RD8S (slotL)
open ConcreteC (vEnc vDec)
open CritFPTAS.CA1V2J.P16.altAgy.W2
open CritFPTAS.CA1V2J.P16.altAgyR2

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)

namespace ShortGeo
private theorem mapM_some {α : Type} : ∀ {l : List (Option α)} {vs : List α}, l.mapM id = some vs →
    l = vs.map some
  | [], vs, h => by
    simp only [List.mapM_nil, pure, Option.some.injEq] at h
    subst h
    rfl
  | a :: l, vs, h => by
    simp only [List.mapM_cons, id, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨b, rfl, bs, hbs, rfl⟩ := h
    simp [mapM_some hbs]

private theorem vEnc_inj (x : Instc d) : Function.Injective (vEnc : x.V → ℕ) := fun a b h => by
  rw [← ConcreteC.vDec_vEnc x.P a, ← ConcreteC.vDec_vEnc x.P b, h]

/-- A node whose arm is the main leg `path` is labelled by the last vertex of `path`. -/
private theorem zVD_of_arm (x : Instc d) {D : D8.SlotD x.V d} {z : SC.Proj.Pos (d - 1)}
    {path : List x.V} (_hne : path ≠ []) (h : D8.arm x D z = some (path.map vEnc)) :
    D8.zVD D z = path.getLast?.getD x.P.root := by
  unfold D8.arm SCShort.armOf at h
  generalize hpref : (List.range (z.length + 1)).map
    (fun k => CompT11.layLab D.c (z.take k)) = pref at h
  dsimp only at h
  rcases hm : pref.mapM id with _ | vs
  · rw [hm] at h
    simp at h
  rw [hm] at h
  simp only [Option.map_some, Option.some.injEq] at h
  have hpv := mapM_some hm
  have hlast : pref.getLast? = some (CompT11.layLab D.c z) := by
    rw [← hpref, List.getLast?_map, List.getLast?_range]
    simp
  rw [hpv, List.getLast?_map] at hlast
  have hvs : vs ≠ [] := by
    rintro rfl
    simp at hlast
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (List.getLast?_isSome.mpr hvs)
  rw [hv, Option.map_some, Option.some.injEq] at hlast
  have hA : D.u :: vs = path := List.map_injective_iff.mpr (vEnc_inj x) h
  have hpl : path.getLast? = some v := by
    rw [← hA, List.getLast?_cons, hv]
    rfl
  unfold D8.zVD
  rw [← hlast, hpl]
  rfl


variable (p : Par) (x : Instc d)
local notation "L₀" => (plan hd Q ε h)
local notation "K₀" => (D6.Grid L₀ p x)

private def u2Val (A : ℕ → ℂ) (ρ S ℓ N R : ℕ) (t : CTerm) : ℂ :=
  let k := SC.KID.RowSplitKind.u2 A ρ S ℓ N R
  match t with
  | .u2hi j => if N ≤ j ∧ j < R then k.termVal 0 t else 0
  | _ => k.termVal 0 t

private lemma u2Val_zero (A : ℕ → ℂ) (ρ S ℓ N R : ℕ) (t : CTerm)
    (hA : ∀ n, A n = 0) : u2Val A ρ S ℓ N R t = 0 := by
  cases t <;> simp [u2Val, SC.KID.RowSplitKind.termVal, hA]

private lemma u2Val_vanish (A : ℕ → ℂ) (ρ S ℓ N R : ℕ) (t : CTerm)
    (hρ : ρ ≤ S) (hS : S < N) (hA : ∀ n ≤ S, A n = 0) :
    u2Val A ρ S ℓ N R t = 0 := by
  have hρN := hρ.trans_lt hS
  cases t <;> simp [u2Val, SC.KID.RowSplitKind.termVal, hρN, hρN.not_ge, hS, hA ρ hρ, hA S le_rfl]

private lemma unit_eq (w : Word d x.t) (η : D6.Sample L₀ p x) (I : IRec2 d) (r : RowD)
    (hch : r.ch = .phys ∨ r.ch = .aux ∨ r.ch = .mat) (j : Fin (x.t + 1)) (s : Fin d) :
    let i : D6.Index d x.t := .inr (j,s)
    let rp := D6.actual x w L₀ (D6.observed x L₀ p η).status
    let R := rp.F.R i
    let S := (min (R : ℕ∞) (Geo3.capHi x.P.GS (D6.vertex x w) (L₀).Cm r.pos)).toNat
    let g := SCStops.gOf 3 (r.traj + (r.alt.map Prod.fst).getD 0)
    let ℓ := D8.first L₀ p x w (P7.Matrix.env L₀ p x η (P7.Matrix.initial L₀ p x)) i g R (g + (L₀).block.Dc)
    altAgy.unitBefore L₀ p x w η I r i =
      u2Val (fun n => altAgy.unitAtDepth L₀ p x w η I r i n none)
        (D6.cap x w L₀ rp i) S ℓ (D4.lowRange L₀ r) R r.term := by
  dsimp only
  have hshort : (D6.actual x w L₀ (D6.observed x L₀ p η).status).short (.inr (j,s)) = false := rfl
  rcases hch with hc | hc | hc <;>
    simp only [altAgy.unitBefore, hc, hshort, Bool.false_eq_true, if_false, u2Val]
  all_goals cases r.term <;> rfl

private lemma rhoCap_le_backward (R : ℕ) (H F : ℕ∞) :
    Probe3LEVELS.rhoCap R H F ≤ (min (R : ℕ∞) H).toNat := by
  have h1 : min (R : ℕ∞) (min H F) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.natCast_ne_top R) (min_le_left _ _)
  have h2 : min (R : ℕ∞) H ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.natCast_ne_top R) (min_le_left _ _)
  apply (Nat.cast_le (α := ℕ∞)).mp
  unfold Probe3LEVELS.rhoCap
  rw [ENat.natCast_toNat h1, ENat.natCast_toNat h2]
  exact min_le_min le_rfl (min_le_left _ _)

/-- The backwards-cap condition for every nonzero directional short term,
including both low and high U2 corrections. -/
theorem mem_Jcap_of_nonzero (w : Word d x.t) (_hw : (x.P.bareRun w).isSome)
    (η : D6.Sample L₀ p x) (I : IRec2 d) (r : RowD)
    (hch : r.ch = .phys ∨ r.ch = .aux ∨ r.ch = .mat)
    (j : Fin (x.t + 1)) (s : Fin d) (hpos : r.pos = j.val)
    (htraj : (D4.mainLeg r).length - 1 ≤ r.traj)
    (hne : altAgy.unitBefore L₀ p x w η I r (.inr (j, s)) ≠ 0) :
    j.val ∈ SCGeom.Jcap (fgeomOf x w) (L₀).Cm 0 ((D4.mainLeg r).length - 1) := by
  unfold SCGeom.Jcap
  rw [mem_filter, mem_range]
  refine ⟨j.isLt, ?_⟩
  simp only [Nat.sub_zero]
  let i : D6.Index d x.t := .inr (j,s)
  let rp := D6.actual x w L₀ (D6.observed x L₀ p η).status
  let R := rp.F.R i
  let S := (min (R : ℕ∞) (Geo3.capHi x.P.GS (D6.vertex x w) (L₀).Cm r.pos)).toNat
  let N := D4.lowRange L₀ r
  have hρ : D6.cap x w L₀ rp i ≤ S := by
    change Geo3.rhoN4 x.P.GS (D6.vertex x w) R (L₀).Cm (L₀).Cp x.t j.val ≤ S
    unfold S
    rw [hpos]
    exact rhoCap_le_backward _ _ _
  have hle_S : (D4.mainLeg r).length - 1 ≤ S := by
    by_cases hSN : S < N
    · by_contra hlt
      apply hne
      rw [unit_eq hd Q ε h p x w η I r hch j s]
      apply u2Val_vanish _ _ _ _ _ _ _ hρ hSN
      intro n hn
      exact unitAtDepth_short_zero_of_lt_armLen hd Q ε h p x w η I r hch i n
        (hn.trans_lt (lt_of_not_ge hlt))
    · push Not at hSN
      have hM : 1 ≤ (L₀).M := (show 1 ≤ 4 by decide).trans (D0.stopSlope_ge hd)
      have hN_ge : r.traj ≤ N := by
        unfold N D4.lowRange SCStops.Ng SCStops.gOf
        dsimp only
        have : r.traj ≤ r.traj + (r.alt.map Prod.fst).getD 0 := Nat.le_add_right _ _
        nlinarith
      exact htraj.trans (hN_ge.trans hSN)
  have hS_le : (S : ℕ∞) ≤ Geo3.capHi x.P.GS (SCB25.bareVtx x.P w) (L₀).Cm j.val := by
    change (S : ℕ∞) ≤ Geo3.capHi x.P.GS (D6.vertex x w) (L₀).Cm j.val
    rw [← hpos]
    have hfin : min (R : ℕ∞) (Geo3.capHi x.P.GS (D6.vertex x w) (L₀).Cm r.pos) ≠ ⊤ :=
      ne_top_of_le_ne_top (WithTop.coe_ne_top (a := R)) (min_le_left _ _)
    have hcoe : (S : ℕ∞) = min (R : ℕ∞) (Geo3.capHi x.P.GS (D6.vertex x w) (L₀).Cm r.pos) :=
      ENat.natCast_toNat hfin
    rw [hcoe]
    exact min_le_right _ _
  exact (Nat.cast_le.mpr hle_S).trans hS_le

private lemma actual_arm (w : Word d x.t) (η : D6.Sample L₀ p x) (I : IRec2 d)
    (r : RowD) (hch : r.ch = .phys)
    (j : Fin (x.t + 1)) (s : Fin d)
    (hne : altAgy.unitBefore L₀ p x w η I r (.inr (j,s)) ≠ 0) :
    ∃ (n : ℕ) (z : SC.Proj.Pos (d-1)), z ∈ SC.Proj.nodes (D8.T0D (D8.slot x w (.inr (j,s)) n)) ∧
      D8.arm x (D8.slot x w (.inr (j,s)) n) z = some (D4.mainLeg r) := by
  let i : D6.Index d x.t := .inr (j,s)
  obtain ⟨n, hn⟩ : ∃ n, altAgy.unitAtDepth L₀ p x w η I r i n none ≠ 0 := by
    by_contra! hall
    apply hne
    rw [unit_eq hd Q ε h p x w η I r (Or.inl hch) j s]
    exact u2Val_zero _ _ _ _ _ _ _ hall
  have hmatch : altAgy.unitAtDepth L₀ p x w η I r i n none =
      ∑ z ∈ SC.Proj.nodes (D8.T0D (D8.slot x w i n)),
        if D8.arm x (D8.slot x w i n) z = some (D4.mainLeg r) then
          D8.endpoint x w r fun g =>
            altAgy.unitOutput L₀ p x η r (D8.slot x w i n)
              (D8.terminals x K₀ (D8.slot x w i n) none) z
              (D8.status L₀ p x w (P7.Matrix.env L₀ p x η (P7.Matrix.initial L₀ p x)) i)
              (D8.heat x K₀ (D8.slot x w i n) none (D8.terminals x K₀ (D8.slot x w i n) none)
                (D6.observed x L₀ p η).spin g z)
        else 0 := by
    simp [altAgy.unitAtDepth, hch, D8.layout]

  refine ⟨n, ?_⟩
  by_contra hnz
  apply hn
  rw [hmatch]
  exact sum_eq_zero fun z hz => if_neg fun harm => hnz ⟨z,hz,harm⟩

include hd in
private lemma slot_dist (w : Word d x.t) (i : D6.Index d x.t) (n : ℕ) (u : x.V)
    (T : SCCutsPre.Cut x.V d) (he : D6.cut x w i (D6.physical x w i) = T)
    (hgeo : SCCutsPre.IsGeod d x.P.GS u T)
    {z : SC.Proj.Pos (d-1)} (hz : z ∈ SC.Proj.nodes (D8.T0D (D8.slot x w i n))) :
    x.P.GS.dist u (D8.zVD (D8.slot x w i n) z) = z.length := by
  obtain ⟨γ, hγS, hword, hlen⟩ := CompT11.nodes_layT_t11 (D8.slot x w i n).c hz
  have heq : D8.zVD (D8.slot x w i n) z = (D8.slot x w i n).c.lab γ := by
    simp [D8.zVD, CompT11.layLab, hword]
  rw [heq, ← hlen]
  have hDc : (D8.slot x w i n).c = D8.cutC x.P (SCLevels.truncCut T n) := by rw [← he]; rfl
  rw [hDc] at hγS ⊢
  unfold D8.cutC at hγS ⊢
  have hdeq : d = d - 1 + 1 := by omega
  rw [dif_pos hdeq] at hγS ⊢
  have hcast : ∀ {d₁ d₂ : ℕ} (he : d₁ = d₂) (A : SCCutsPre.Cut x.V d₁)
      (γ : List (Fin (d₂ + 1))), γ ∈ (cast (congrArg (SCCutsPre.Cut x.V) he) A).S →
      ∃ γ' ∈ A.S, γ'.length = γ.length ∧
        A.lab γ' = (cast (congrArg (SCCutsPre.Cut x.V) he) A).lab γ := by
    rintro d₁ _ rfl A γ hγ; exact ⟨γ,hγ,rfl,rfl⟩
  obtain ⟨γ', hγ', hlen', hlab⟩ := hcast hdeq _ γ hγS
  rw [← hlab, ← hlen']
  exact hgeo γ' (mem_union_left _ (mem_filter.mp hγ').1)

private lemma distance_to_stretch (w : Word d x.t) (hw : (x.P.bareRun w).isSome)
    (j k D : ℕ) (hj : j ≤ x.t) (hkj : k < j) (u v : x.V)
    (hadj : x.P.GS.Adj (SCB25.bareVtx x.P w j) u)
    (hv : v = SCB25.bareVtx x.P w k ∨
      v ∈ SC.Cover.strSet x.P.GS (D - 1) (SCB25.bareVtx x.P w) k (k+1)) :
    x.P.GS.dist u v ≤ j - k + D + 1 := by
  classical
  let bb := SCB25.bareVtx x.P w
  obtain ⟨hbb0, _⟩ := ConcreteD.N.bb_backbone_proof x.P w hw
  have hvtx : SCB25.bareVtx x.P w = ConcreteD.bbOf x.P w := D6.vertex_eq x w hw
  have hbb : SCLevels.IsBackbone x.P.GS (SCB25.bareVtx x.P w) x.t := hvtx.symm ▸ hbb0
  obtain ⟨k', hk', hk'j, P, hP⟩ : ∃ k', k ≤ k' ∧ k' ≤ j ∧
      ∃ P : x.P.GS.Walk (bb k') v, P.length ≤ D := by
    rcases hv with rfl | hv
    · exact ⟨k,le_rfl,hkj.le,.nil,Nat.zero_le _⟩
    rcases mem_union.mp hv with hb | hb
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hb)
      rw [List.mem_range'] at hi
      exact ⟨i, by omega, by omega, .nil, Nat.zero_le _⟩
    · obtain ⟨i, hi, hv⟩ := mem_biUnion.mp hb
      obtain ⟨hi1, hi2⟩ := mem_Ico.mp hi
      obtain ⟨P,_,hl,_⟩ := (mem_filter.mp hv).2
      exact ⟨i,hi1,by omega,P,by omega⟩
  have hex : ∀ a, k' ≤ a → a ≤ x.t → ∃ W : x.P.GS.Walk (bb a) (bb k'), W.length = a - k' := by
    intro a hka
    induction a, hka using Nat.le_induction with
    | base => intro _; exact ⟨.nil, by simp⟩
    | succ a hka ih =>
      intro ha
      obtain ⟨W,hW⟩ := ih (by omega)
      exact ⟨.cons (hbb.1 a ha).symm W, by rw [SimpleGraph.Walk.length_cons, hW]; omega⟩
  obtain ⟨W,hW⟩ := hex j hk'j hj
  have hle := SimpleGraph.dist_le (SimpleGraph.Walk.cons hadj.symm (W.append P))
  rw [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_append] at hle
  omega

/-- Every nonzero terminal at a directional physical slot is carried by
a geodesic. A hit on the preceding stretch restricts its length regardless
of the selected correction or truncation depth. -/
theorem length_le_of_nonzero (ht : 1 ≤ x.t) (w : Word d x.t) (hw : (x.P.bareRun w).isSome)
    (η : D6.Sample L₀ p x) (I : IRec2 d) (r : RowD) (hch : r.ch = .phys)
    (j : Fin (x.t + 1)) (s : Fin d) (path : List x.V)
    (hleg : D4.mainLeg r = path.map vEnc) (k : ℕ) (hkj : k < j.val)
    (hv : path.getLast?.getD x.P.root = SCB25.bareVtx x.P w k ∨
      path.getLast?.getD x.P.root ∈ SC.Cover.strSet x.P.GS ((D0.layout hd ε).Dc - 1)
        (SCB25.bareVtx x.P w) k (k+1))
    (hne : altAgy.unitBefore L₀ p x w η I r (.inr (j,s)) ≠ 0) :
    path.length - 1 ≤ j.val - k + (D0.layout hd ε).Dc + 2 := by
  let i : D6.Index d x.t := .inr (j,s)
  obtain ⟨n,z,hz,harm⟩ := actual_arm hd Q ε h p x w η I r hch j s hne
  have htriv : ¬ (D4.slotRoot x w j.val s = none ∨ D6.weight x w i (some (j.val,s)) = 1) := by
    intro htr
    have he := altAgyR2.slot_nodes_empty_of_trivial hd x w i n
      (Or.inr (Or.inr ⟨j.val,s,rfl,htr⟩))
    change z ∈ SC.Proj.nodes (D8.T0D (D8.slot x w i n)) at hz
    rw [he] at hz
    exact (notMem_empty z) hz
  obtain ⟨u,hroot⟩ := Option.ne_none_iff_exists'.mp (not_or.mp htriv).1
  have hadj : x.P.GS.Adj (D6.vertex x w j.val) u :=
    (P15.chosen_adj x ht w hw (j.val,s) u hroot (Nat.le_of_lt_succ j.isLt)).1
  have hcut : D6.cut x w i (D6.physical x w i) = D6.forward x (D6.vertex x w j.val) u := by
    have hw1 := (not_or.mp htriv).2
    simp [i] at hw1
    simp [i,D6.physical,D6.cut,hw1,D6.tree,hroot]
  have hdist := slot_dist hd x w i n u _ hcut (P15.forward hd x _ _ hadj).geod hz
  rw [hleg] at harm
  have hlen := altAgyR2.arm_length_eq x _ harm
  rw [List.length_map] at hlen
  have hpne : path ≠ [] := by intro hp; simp [hp] at hlen
  have heq := zVD_of_arm x hpne harm
  change D8.zVD (D8.slot x w i n) z = _ at heq
  rw [heq] at hdist
  have hub := distance_to_stretch x w hw j.val k _ (Nat.le_of_lt_succ j.isLt) hkj u _ hadj hv
  omega

/-- Truncation, cap and stretch incidence from a single nonzero member
of the terminal menu. All depths and both U2 corrections are allowed. -/
theorem trunc_and_cap (ht : 1 ≤ x.t) (w : Word d x.t) (hw : (x.P.bareRun w).isSome)
    (η : D6.Sample L₀ p x) (I : IRec2 d) (r : RowD) (hch : r.ch = .phys)
    (j : Fin (x.t + 1)) (s : Fin d) (path : List x.V)
    (hpath : path ∈ D4.arms x w j.val s false) (hleg : D4.mainLeg r = path.map vEnc)
    (htraj : r.traj = (legEdges (path.map vEnc)).toFinset.card)
    (hpos : r.pos = j.val) (htm : I.base.tmark = j.val)
    {i₀ k : ℕ} {rest : List ℕ} (hpiv : I.base.strPiv = i₀ :: rest)
    (hik : i₀ ≤ k) (hkj : k < j.val)
    (hv : path.getLast?.getD x.P.root = SCB25.bareVtx x.P w k ∨
      path.getLast?.getD x.P.root ∈ SC.Cover.strSet x.P.GS ((D0.layout hd ε).Dc - 1)
        (SCB25.bareVtx x.P w) k (k+1))
    (hne : ∃ (t : CTerm) (q : ℕ), D8.before L₀ p x w
      (P7.Matrix.env L₀ p x η (P7.Matrix.initial L₀ p x)) I
      {r with term := t, qry := q} (.inr (j,s)) ≠ 0) :
    let R := path.length - 1
    R ∈ Icc 1 (min (Fintype.card x.V) (I.base.Gst + (D0.layout hd ε).Dc + 2)) ∧
      (j,path) ∈ cappedArms x w R ∧
      ∃ k' < j.val, (k' = k ∨ k' = k+1) ∧
        SC.Hrel.G3Sh (fgeomOf x w) ((D0.layout hd ε).Dc - 1) j.val k' path := by
  classical
  dsimp only
  obtain ⟨t,q,hne⟩ := hne
  let rr := {r with term := t, qry := q}
  have hunit : altAgy.unitBefore L₀ p x w η I rr (.inr (j,s)) ≠ 0 := by
    rw [before_initial] at hne
    exact right_ne_zero_of_mul hne
  have hbound := length_le_of_nonzero hd Q ε h p x ht w hw η I rr hch j s path hleg k hkj hv hunit
  obtain ⟨h2,hcard,harm⟩ := arms_false_mem_SCLevels_arms x ht w hw
    (Nat.le_of_lt_succ j.isLt) s hpath
  have hG : I.base.Gst = j.val - i₀ := by rw [IRec.Gst, hpiv, htm]
  refine ⟨mem_Icc.mpr ⟨by omega, by omega⟩, ?_, ?_⟩
  · have hnd := ((SCLevels.mem_arms x.P.GS).mp harm).1.2.1
    have htr : (D4.mainLeg rr).length - 1 ≤ rr.traj := by
      change (D4.mainLeg r).length - 1 ≤ r.traj
      rw [hleg, List.length_map, htraj, legEdges_map_vEnc_card_of_nodup x hnd]
    have hc := mem_Jcap_of_nonzero hd Q ε h p x w hw η I rr (Or.inl hch) j s hpos htr hunit
    have hleg' : D4.mainLeg rr = path.map vEnc := hleg
    rw [hleg', List.length_map] at hc
    exact (mem_cappedArms_iff x w _ _).mpr ⟨hc,harm⟩
  · have hlast : path.getLast? = some (path.getLast?.getD x.P.root) := by
      rw [List.getLast?_eq_some_getLast (show path ≠ [] by intro he; simp [he] at h2)]
      rfl
    exact stretch_hit_G3Sh hd ε x w (Nat.le_of_lt_succ j.isLt) hkj
      (show 1 ≤ path.length - 1 by omega) harm hlast hv

/-- A nonzero optional component gives a nonzero terminal-menu witness
at each of its directional rows. No assumption on the term or channel is
needed because all optional components are free of Z4 changes. -/
theorem before_of_cutOptW (w : Word d x.t) (η : D6.Sample L₀ p x) (a : D7.Cover L₀ p x)
    (u : U3) (z v : ℂ) (θ : Fin x.t → Fin m) (γ : CutOptComp hd Q ε h p x w)
    (hne : cutOptW hd Q ε h p x w η a u z v θ γ ≠ 0)
    {I : Part d x.t} (hI : I ∈ γ.1.1.2) {q : D4.Inc d} (hq : q ∈ D4.rows I.recd)
    (j : Fin (x.t + 1)) (s : Fin d) (hpos : q.1.pos = j.val)
    (hslot : q.1.slot = some s.val) (hnm : q.2.nm = none) :
    D8.before L₀ p x w (P7.Matrix.env L₀ p x η (P7.Matrix.initial L₀ p x))
      I.recd q.1 (.inr (j,s)) ≠ 0 := by
  classical
  have hterm : q.1.term ≠ .z4 := (γ.2.1 I hI).2.2.2 q hq
  have hind : D6.index x I.recd q = some (.inr (j,s)) := by
    unfold D6.index D6.atFin
    rw [hslot, hnm, hpos]
    simp [j.isLt, s.isLt]
  have hm : (I.recd,q) ∈ P7.ordered x γ.1.1.2 :=
    List.mem_flatMap.mpr ⟨I,hI,List.mem_map.mpr ⟨q,hq,rfl⟩⟩
  obtain ⟨i,hi⟩ := List.mem_iff_get.mp hm
  rw [before_initial]
  apply mul_ne_zero (by unfold matScale; split <;> norm_num)
  intro he
  have hz : altAgy.unitFixedProduct L₀ p x w γ.1.1.2 hd η = 0 := by
    unfold altAgy.unitFixedProduct
    apply prod_eq_zero (mem_univ i)
    rw [hi]
    simp only [altAgy.unitFixedRow, hind, if_neg hterm, he, mul_zero]
  apply hne
  simp only [cutOptW, rawExact, altAgy.unitStoppedRows, hz, zero_mul, mul_zero]

end ShortGeo
end CritFPTAS.CA1V2J.P16.altAgy
end
