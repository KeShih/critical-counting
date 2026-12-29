import CritFPTAS.CA1V2_P22K_TransitHistI

/-! # P22K. Projecting and joining grouped histories without changing their local data

In a genuine successful local replay the sequence of origins and events determines
the run entries. For joining, project to the two sublists by wall deletion. This
projection is injective since the local sources and event lists recover the joint
index. The reverse injection from A2.2c then gives surjectivity by finiteness.
-/
noncomputable section
namespace CritFPTAS.CA1V2J.P22.K.A1.P2.Transit.Run
open Finset AH AH.N ReadoutAsm CA2 SC.Phi SC.Words P21 P3.Cut
open SC.Phi.N.lemmaB_inj_aux P16.altAgy.W2 A22 A22.Back
open private P21.altAgy.foldRun_of_perform from CritFPTAS.CA1V2_P21_Replay
open private A1.blank from CritFPTAS.CA1V2_P22K_A1_1_cx
open private A22.CX.compare_events A22.CX.key_formula from CritFPTAS.CA1V2_P22K_A2_2b1_cx
open private P22.K.m_pos from CritFPTAS.CA1V2_P22K_T
open private P21.SourceCut.recipe_eq from CritFPTAS.CA1V2_P21_Source
set_option maxHeartbeats 900000
set_option maxRecDepth 4096
variable {d m t : ℕ} {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t}
  {bs cs : List (D4.Block d)} {B : D4.Block d}

private theorem read_runs {g : ℕ} {xs : List (Item d)} {s : Step} {b : D3.Move d}
    (hm : D4.localMove g xs s = some b) : b.runs.map D3.Run.entry = s.runs := by
  unfold D4.localMove at hm
  obtain ⟨⟨_,_,_,_,_⟩,_,hm⟩ := Option.bind_eq_some_iff.mp hm
  obtain ⟨_,hf,he⟩ := Option.bind_eq_some_iff.mp hm
  rw [← Option.some.inj he]
  have ht := List.find?_some hf
  exact (of_decide_eq_true ht).2.2.2.2.2.1

private theorem same_steps (hd : 2 ≤ d) {g : ℕ} {ss ts : List Step}
    (he : (ss.map fun s => (s.origin,D4.events s)) =
      (ts.map fun s => (s.origin,D4.events s)))
    {l l' a b : D3.Layer d} (hw : l.work.map A1.blank = l'.work.map A1.blank)
    (h : ss.foldlM (fun l s => (D4.localMove g l.work s).map l.applyMove) l = some a)
    (h' : ts.foldlM (fun l s => (D4.localMove g l.work s).map l.applyMove) l' = some b) :
    List.Forall₂ (StepShift 0) ss ts := by
  induction ss generalizing ts l l' with
  | nil =>
    cases ts with
    | nil => exact .nil
    | cons t ts => simp at he
  | cons s ss ih =>
    cases ts with
    | nil => simp at he
    | cons t ts =>
      simp only [List.map_cons,List.cons.injEq,Prod.mk.injEq] at he
      simp only [List.foldlM_cons,Option.bind_eq_bind] at h h'
      obtain ⟨_,h₁,hr⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨_,h₂,hr'⟩ := Option.bind_eq_some_iff.mp h'
      obtain ⟨q,hq,rfl⟩ := Option.map_eq_some_iff.mp h₁
      obtain ⟨q',hq',rfl⟩ := Option.map_eq_some_iff.mp h₂
      obtain ⟨hw',hm⟩ := A22.CX.compare_events hd hw he.1.2 hq hq'
      have hruns : q'.runs = q.runs := by unfold D3.Move.runs; rw [hm.issuer,hm.same]
      have applyMove_work (v : D3.Layer d) (m : D3.Move d) : (v.applyMove m).work = m.work := by
        unfold D3.Layer.applyMove
        cases m.result <;> rfl
      refine .cons ⟨he.1.1.symm,he.1.2.symm,?_⟩ (ih he.2 ?_ hr hr')
      · rw [← read_runs hq',hruns,read_runs hq,show entryShift 0 = id from rfl,List.map_id]
      · rw [applyMove_work,applyMove_work]
        exact hw'

private theorem local_ident (hd : 2 ≤ d) (Q : Quadrature d m) (hr : 1 ≤ p.R)
    (hg : 2 ≤ L.block.g) (i : Gp L p x w bs) (j : Gp L p x w cs)
    (hb : B ∈ bs) (hc : B ∈ cs) (hs : CX.Survives L p x w i.val j.val B) :
    Ident (piece L p x w i.val B) (piece L p x w j.val B) := by
  let ρ : Fin x.t → Fin m := fun _ => ⟨0,P22.K.m_pos Q⟩
  let P := permanents x.P w
  have ha : runAt L p x w i.val ∈ finals L p x P := Slice.final_mem i.property.1
  have hb' : runAt L p x w j.val ∈ finals L p x P := Slice.final_mem j.property.1
  obtain ⟨_,hla,_⟩ := P3.layer_replay Q L p x w ρ (rounds L p x P) ha
  obtain ⟨_,hlb,_⟩ := P3.layer_replay Q L p x w ρ (rounds L p x P) hb'
  have A := P7.Shuffle.allocate hd hr hg Q ρ ha hla i.property.2
  have C := P7.Shuffle.allocate hd hr hg Q ρ hb' hlb j.property.2
  obtain ⟨hsi,_,hri,_⟩ := (Path.mem_indices L p x P).mp i.property.1
  obtain ⟨hsj,_,hrj,_⟩ := (Path.mem_indices L p x P).mp j.property.1
  obtain ⟨_,_,hf₁,_,_⟩ := P21.altAgy.foldRun_of_perform hd Q L p x hr hg w ρ A.sorted hb
    hsi hri (A.covers_work hd hr hg ha i.property.2)
  obtain ⟨_,_,hf₂,_,_⟩ := P21.altAgy.foldRun_of_perform hd Q L p x hr hg w ρ C.sorted hc
    hsj hrj (C.covers_work hd hr hg hb' j.property.2)
  have e : Transport.changeTape (runAt L p x w j.val) (piece L p x w i.val B) =
      piece L p x w j.val B := hs.1
  refine ⟨?_,rfl,?_,?_,same_steps hd ?_ ?_ hf₁.foldlM hf₂.foldlM⟩
  · rw [← e]; rfl
  · rw [← e]; rfl
  · rw [← e]; rfl
  · unfold piece runAt
    rw [A22.CX.key_formula,A22.CX.key_formula]
    exact hs.2
  · let startWork (u : CA2.Replay d x.t) :=
      (D2.beginReplay L.block.g p.R (D4.blockers u) u.src).work.map A1.blank
    have hw := congrArg startWork e
    exact hw

private theorem delete_wall : CX.DeleteWall :=
  CX.deleteWall_of_wallOnly (CX.wallOnly_of_path (CX.wallPath_of_script CX.wallMoves CX.wallGroup))

section
variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d)
local notation "L₀" => (plan hd Q ε h)

theorem projectOne : ProjectOne hd Q ε h p x := by
  intro hx w hw bs i B hb
  have hg : 2 ≤ (L₀).block.g := le_trans (by decide : 2 ≤ 6) (le_max_left _ _)
  obtain ⟨j,hj⟩ := CX.sub_group hd Q ε h p x hx w hw delete_wall
    (List.singleton_sublist.mpr hb) [] i
  exact ⟨j,local_ident hd Q hx.1 hg i j hb List.mem_cons_self (hj B List.mem_cons_self)⟩

end

private theorem masked_ext {r s : Recipe d t}
    (hs : ∀ B ∈ bs, SourceCut.mask (D4.inside B.span) r = SourceCut.mask (D4.inside B.span) s) :
    SourceCut.mask (owns bs) r = SourceCut.mask (owns bs) s := by
  classical
  have covered {n} (hn : owns bs n = true) : ∃ B ∈ bs, D4.inside B.span n = true :=
    of_decide_eq_true hn
  apply P21.SourceCut.recipe_eq
  · by_cases h : owns bs 0 = true
    · obtain ⟨C,hC,hi⟩ := covered h
      simpa [SourceCut.mask,h,hi] using congrArg Recipe.pin (hs C hC)
    · simp [SourceCut.mask,h]
  · intro i
    by_cases h : owns bs i.val = true
    · obtain ⟨C,hC,hi⟩ := covered h
      simpa [SourceCut.mask,h,hi] using congrFun (congrArg Recipe.arm (hs C hC)) i
    · simp [SourceCut.mask,h]
  · intro i
    by_cases h : owns bs i.val = true
    · obtain ⟨C,hC,hi⟩ := covered h
      simpa [SourceCut.mask,h,hi] using congrFun (congrArg Recipe.ends (hs C hC)) i
    · simp [SourceCut.mask,h]
  · intro i
    by_cases h : owns bs i.val = true
    · obtain ⟨C,hC,hi⟩ := covered h
      simpa [SourceCut.mask,h,hi] using congrFun (congrArg Recipe.side (hs C hC)) i
    · simp [SourceCut.mask,h]
  · intro i
    by_cases h : owns bs i.val = true
    · obtain ⟨C,hC,hi⟩ := covered h
      simpa [SourceCut.mask,h,hi] using congrArg (fun u => i ∈ u.cen) (hs C hC)
    · simp [SourceCut.mask,h]

/-- Sources and step keys on the prescribed blocks recover the grouped index. -/
theorem local_ext (hd : 2 ≤ d) (Q : Quadrature d m) (hr : 1 ≤ p.R)
    (hg : 2 ≤ L.block.g) (i j : Gp L p x w bs)
    (hs : ∀ B ∈ bs, (piece L p x w i.val B).src = (piece L p x w j.val B).src)
    (he : ∀ B ∈ bs, ((piece L p x w i.val B).steps.map fun s => (s.origin,D4.events s)) =
      ((piece L p x w j.val B).steps.map fun s => (s.origin,D4.events s))) : i = j := by
  apply grouped_ext hd Q hr hg i j
  · have hi := ((Path.mem_indices L p x _).mp i.property.1).1
    have hj := ((Path.mem_indices L p x _).mp j.property.1).1
    rw [← SourceCut.mask_self hi (grouped_confined hd Q hr hg i),
        ← SourceCut.mask_self hj (grouped_confined hd Q hr hg j)]
    apply masked_ext
    intro C hC
    apply mask_eq_of_restrictSource_eq
    have h : D4.restrictSource (Path.replayAt L p x (permanents x.P w) i.val).src C.span =
        D4.restrictSource (Path.replayAt L p x (permanents x.P w) j.val).src C.span := hs C hC
    rwa [Slice.source_eq,Slice.source_eq] at h
  · intro C hC
    have h := he C hC
    unfold piece runAt at h
    rw [A22.CX.key_formula,A22.CX.key_formula] at h
    have hinj : Function.Injective (fun z : ℕ × List (Ev d) => (z.1,z.2.flatMap D3.eventTape)) := by
      rintro ⟨n₁,es₁⟩ ⟨n₂,es₂⟩ hz
      simp only [Prod.mk.injEq] at hz
      exact Prod.ext hz.1 (P7.events_injective hd hz.2)
    apply List.map_injective_iff.mpr hinj
    simp only [SourceCut.code,List.filter_map,List.map_map] at h
    simp only [keys,List.map_map]
    exact h

private theorem finite_group (L : Plan d) (p : Par) (x : Instc d)
    (w : Word d x.t) (bs : List (D4.Block d)) : Finite (Gp L p x w bs) := by
  classical
  let idx := (Path.indices L p x (permanents x.P w)).toFinset
  exact Finite.of_injective
    (fun i : Gp L p x w bs => (⟨i.val,List.mem_toFinset.mpr i.property.1⟩ : idx))
    (fun _ _ h => Subtype.ext (congrArg (fun y : idx => y.val) h))

private theorem survives_ext (hd : 2 ≤ d) (Q : Quadrature d m) (hr : 1 ≤ p.R)
    (hg : 2 ≤ L.block.g) (i j : Gp L p x w bs)
    (hs : ∀ B ∈ bs, CX.Survives L p x w i.val j.val B) : i = j := by
  apply local_ext hd Q hr hg i j
  · intro C hc
    have eq := congrArg CA2.Replay.src (hs C hc).1
    exact eq
  · intro C hc
    unfold piece runAt
    rw [A22.CX.key_formula,A22.CX.key_formula]
    exact (hs C hc).2

section
variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d)
local notation "L₀" => (plan hd Q ε h)

private theorem projection (hx : OK (L₀).K ε p x) (v : Word d x.t) (hv : x.P.live v)
    (hs : Separated L₀ bs cs) :
    ∃ f : Gp L₀ p x v (mergeBlocks bs cs) → Gp L₀ p x v bs × Gp L₀ p x v cs,
      Function.Injective f ∧ ∀ u,
      (∀ B ∈ bs, CX.Survives L₀ p x v u.val (f u).1.val B) ∧
      (∀ B ∈ cs, CX.Survives L₀ p x v u.val (f u).2.val B) := by
  classical
  have hg : 2 ≤ (L₀).block.g := le_trans (by decide : 2 ≤ 6) (le_max_left _ _)
  have hf := mergeBlocks_filter (fun B => decide (B ∈ bs)) bs cs
    (fun B hb => decide_eq_true hb) (fun B hb => decide_eq_false (fun h' => hs.2.2 B h' hb))
  have hl := List.filter_sublist (l := mergeBlocks bs cs) (p := fun B => decide (B ∈ bs))
  have hr := List.filter_sublist (l := mergeBlocks bs cs) (p := fun B => !decide (B ∈ bs))
  rw [hf.1] at hl
  rw [hf.2] at hr
  have project {ds : List (D4.Block d)} (hd' : ds.Sublist (mergeBlocks bs cs))
      (u : Gp L₀ p x v (mergeBlocks bs cs)) :
      ∃ i : Gp L₀ p x v ds, ∀ B ∈ ds, CX.Survives L₀ p x v u.val i.val B :=
    CX.sub_group hd Q ε h p x hx v hv delete_wall hd' [] u
  choose l left using project hl
  choose r right using project hr
  refine ⟨fun u => (l u, r u),?_,fun u => ⟨left u,right u⟩⟩
  intro u z he
  obtain ⟨el,er⟩ := Prod.mk.inj he
  apply survives_ext hd Q hx.1 hg u z
  intro B hb
  rcases (mergeBlocks_mem_iff bs cs B).mp hb with hB | hB
  · exact (left u B hB).trans (by rw [el]; exact (left z B hB).symm)
  · exact (right u B hB).trans (by rw [er]; exact (right z B hB).symm)

theorem joinTwo : JoinTwo hd Q ε h p x := by
  intro hx v hv bs cs i j hs hb hc
  have hg : 2 ≤ (L₀).block.g := le_trans (by decide : 2 ≤ 6) (le_max_left _ _)
  have wall : WallJoin := wallJoin_of_pure (pureJoin_of_path wallPath_proof)
  obtain ⟨g,hg',_⟩ := joins_of_wall hd Q ε h p x v wall hx hv bs cs hs hb hc
  obtain ⟨f,hf,hproj⟩ := projection hd Q ε h p x hx v hv hs
  let := finite_group L₀ p x v bs
  let := finite_group L₀ p x v cs
  obtain ⟨z,hz⟩ := Finite.surjective_of_injective (hf.comp hg') (i,j)
  change f (g z) = (i,j) at hz
  have hy := hproj (g z)
  rw [hz] at hy
  refine ⟨g z,?_,?_⟩
  · intro B hB
    exact local_ident hd Q hx.1 hg i (g z) hB ((mergeBlocks_mem_iff bs cs B).mpr (Or.inl hB))
      (hy.1 B hB).symm
  · intro B hB
    exact local_ident hd Q hx.1 hg j (g z) hB ((mergeBlocks_mem_iff bs cs B).mpr (Or.inr hB))
      (hy.2 B hB).symm

end

#print axioms local_ext
#print axioms projectOne
#print axioms joinTwo

end CritFPTAS.CA1V2J.P22.K.A1.P2.Transit.Run
end
