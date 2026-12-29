import CritFPTAS.CA1V2_P7K_S6_g_2_cx_Layout

/-! Frame menus in the order of the incidence tags. Source projection.md:134–169. Span lemmas adapted from CA1V2_P7_alt_agy_R_K10_Layout.lean:566–610. -/

noncomputable section
namespace CritFPTAS.CA1V2J.P7K.S6.G.CX
open Finset AH ReadoutAsm CA2 SC.Phi SC.Words D8 P7K P7K.S6
open AH.N.RD8S (slotL)

set_option maxHeartbeats 1400000
set_option maxRecDepth 4096
set_option pp.maxSteps 1600
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

variable {d m t : ℕ}
theorem slots_take_one {d : ℕ} (hd : 2 ≤ d) :
    (List.finRange d).take 1 = [P7.slot0 hd] := by
  obtain ⟨n, hn⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  subst hn
  rw [List.finRange_succ]; rfl

theorem sideMenuL_restrictTo_eq (x : Instc d) {g R : ℕ} {w : Word d x.t} {r : Replay d x.t}
    {B : D4.Block d} {u : WWord d} {ro : Role} {a : Side d}
    (hlo : B.span.1 ≤ a.piv) (hhi : a.piv ≤ B.span.2) :
    S6.sideMenuL x w (D4.restrictTo g R r B) u ro a = S6.sideMenuL x w r u ro a := by
  unfold S6.sideMenuL
  split_ifs with hpt
  · have hcen : (⟨a.piv, hpt⟩ : Fin x.t) ∈ (D4.restrictTo g R r B).src.centered ↔
        (⟨a.piv, hpt⟩ : Fin x.t) ∈ r.src.centered := by
      unfold D4.restrictTo D4.restrictSource D2.source
      simp only [Finset.mem_filter, D4.inside, decide_eq_true_eq]
      exact ⟨fun h => h.1, fun h => ⟨h, hlo, hhi⟩⟩
    dsimp only
    by_cases hc : (⟨a.piv, hpt⟩ : Fin x.t) ∈ r.src.centered
    · rw [if_pos (hcen.mpr hc), if_pos hc]
    · rw [if_neg (fun h => hc (hcen.mp h)), if_neg hc]
  · rfl

theorem span_mem_of_blockOK {g t : ℕ} {B : D4.Block d} (hbok : P7K.S3w.BlockOK g t B)
    {it : Item d} (hit : it ∈ B.work) : B.span.1 ≤ it.lo ∧ it.hi ≤ B.span.2 := by
  have hord := hbok.ord it hit
  have hgap := hbok.gap
  unfold D4.Block.work at hit hgap
  unfold D4.Block.span
  cases hst : B.stretch with
  | nil =>
    rw [hst] at hit; simp only [List.map_nil, List.nil_append, List.mem_singleton] at hit
    subst hit; simp
  | cons v₀ vs =>
    simp only [List.head?_cons, Option.map_some, Option.getD_some]
    rw [hst] at hit hgap
    simp only [List.map_cons, List.cons_append] at hit hgap
    constructor
    · rcases List.mem_cons.mp hit with rfl | hit'
      · exact le_rfl
      · have hlt := (List.pairwise_cons.mp hgap).1 it hit'
        have hv0 := hbok.ord (.wd v₀) (by unfold D4.Block.work; rw [hst]; simp)
        simp only [Item.lo, Item.hi] at hlt hv0 ⊢; omega
    · rcases List.mem_append.mp (by simpa [List.cons_append] using hit :
          it ∈ (Item.wd v₀ :: vs.map Item.wd) ++ [B.terminal]) with h1 | h2
      · have hgap_app : ((Item.wd v₀ :: vs.map Item.wd) ++ [B.terminal]).Pairwise
            (fun a₁ a₂ => a₁.hi + g < a₂.lo) := hgap
        have hlt : it.hi + g < B.terminal.lo :=
          (List.pairwise_append.mp hgap_app).2.2 it h1 B.terminal List.mem_cons_self
        have htb := hbok.ord B.terminal (by unfold D4.Block.work; simp)
        omega
      · rw [List.mem_singleton.mp h2]


abbrev Rows (d : ℕ) := Tag d → D4.Inc d

def slot (hd : 2 ≤ d) (f : Rows d) : Item d → Fin d
  | .ob .. => P7.slot0 hd
  | .wd v => if v.st.cdPiv.isSome then
      (slotFin (f (.inr v)).1).getD (P7.slot0 hd) else P7.slot0 hd

def frame (hd : 2 ≤ d) (g : ℕ) (p : Par) (r : Replay d t) (f a : Rows d)
    (b : D4.Block d) : D4.Frame d t :=
  let h := D4.restrictTo g p.R r b
  ⟨h, D4.project (D4.skeleton p.R h (slot hd f b.terminal)) ((tags b).map a)⟩

def batch (hd : 2 ≤ d) (g : ℕ) (p : Par) (r : Replay d t) (bs : List (D4.Block d))
    (f a : Rows d) := bs.map (frame hd g p r f a)

theorem rows_frame (hd : 2 ≤ d) (g : ℕ) (p : Par) (r : Replay d t) (f a : Rows d)
    (b : D4.Block d) : D4.rows (frame hd g p r f a b).recd = (tags b).map a :=
  S1.rows_project _ _

theorem rows_batch (hd : 2 ≤ d) (g : ℕ) (p : Par) (r : Replay d t) (bs : List (D4.Block d))
    (f a : Rows d) : MP.rsOf (batch hd g p r bs f a) = (bs.flatMap tags).map a := by
  simp only [MP.rsOf, batch, List.flatMap_map, Function.comp_def, rows_frame, List.map_flatMap]

variable (x : Instc d) (w : Word d x.t) (r : Replay d x.t)

def backOK (f : Rows d) : Item d → Prop
  | .ob .. => True
  | .wd v =>
    match v.st with
    | .CD i => ∃ s, f (.inr v) ∈ atSlotL x w i i none s
    | .CP a => f (.inl (v,.p,a)) ∈ sideMenuL x w r v .p a
    | .CO a b => f (.inl (v,.oA,a)) ∈ sideMenuL x w r v .oA a ∧
        f (.inl (v,.oB,b)) ∈ sideMenuL x w r v .oB b ∧
        D4.pairOK x a b (f (.inl (v,.oA,a))).1 (f (.inl (v,.oB,b))).1
    | _ => False

def stops (v : WWord d) := stoppedL x w (pivOf v, P7.Stretch.following r v)

def valid (f : Rows d) (b : D4.Block d) : Prop :=
  (∀ v ∈ b.stretch, f (.inr v) ∈ stops x w r v) ∧ backOK x w r f b.terminal

variable (hd : 2 ≤ d) (g : ℕ) (p : Par) {b : D4.Block d}

theorem stop_eq (b : D4.Block d) (s : Fin d) :
    stopMenusL x w (D4.skeleton p.R (D4.restrictTo g p.R r b) s) =
    b.stretch.map (stops x w r) := by
  let I := D4.skeleton p.R (D4.restrictTo g p.R r b) s
  let ns := I.strPiv.tail ++ [I.tmark]
  have hf : (I.strPiv.zip ns).map Prod.fst = b.stretch.map pivOf := by
    rw [List.map_fst_zip (by simp [ns]; omega)]
    simp [I,D4.skeleton,S3w.restrict_stretch,pivOf]
  have he := congrArg (List.map fun i => stoppedL x w (i,0)) hf
  rw [List.map_map,List.map_map] at he
  exact he

theorem back_len {s : Fin d} {qs : List (D4.Inc d)}
    (hq : qs ∈ terminalRowsL x w (D4.restrictTo g p.R r b) s) :
    (termTags b.terminal).length = qs.length := by
  unfold terminalRowsL at hq
  rw [S3w.restrict_terminal] at hq
  cases ht : b.terminal with
  | ob => simp [ht] at hq; simp [termTags,hq]
  | wd v =>
    rw [ht] at hq
    cases hv : v.st <;> simp [hv,List.mem_flatMap,List.mem_filterMap] at hq
    all_goals
      simp [termTags,wordTags,hv]
      rcases hq with ⟨_,_,_,h'⟩
      first
      | subst qs; rfl
      | obtain ⟨_,_,_,_,rfl⟩ := h'; rfl

theorem back_iff (hb : S3w.BlockOK g x.t b) (f : Rows d) (s : Fin d) :
    (s ∈ D4.slots (D4.restrictTo g p.R r b) ∧
      (termTags b.terminal).map f ∈ terminalRowsL x w (D4.restrictTo g p.R r b) s) ↔
      s = slot hd f b.terminal ∧ backOK x w r f b.terminal := by
  classical
  unfold terminalRowsL D4.slots
  rw [S3w.restrict_terminal]
  cases ht : b.terminal with
  | ob => simp [D4.kind,slots_take_one hd,slot,termTags,backOK]
  | wd v =>
    have hm : Item.wd v ∈ b.work := by simp [D4.Block.work,ht]
    have hspan := span_mem_of_blockOK hb hm
    simp only [Item.lo,Item.hi] at hspan
    have hst := (hb.words v hm).2
    unfold WWord.StPos at hst
    cases hv : v.st <;> rw [hv] at hst <;>
      simp [-List.mem_flatMap,-List.mem_filterMap,D4.kind,kindOf,slots_take_one hd,slot,termTags,backOK,wordTags,hv,WSt.cdPiv]
    case CD i =>
      have aux (j : Fin d) (hj : f (.inr v) ∈ atSlotL x w i i none j) :
          slotFin (d := d) (f (.inr v)).1 = some j := by
        obtain ⟨lab, hl, he⟩ := List.mem_map.mp hj
        rw [← he]
        exact MP.slotFin_some (MP.labelsAt_props x w hl).2.1
      constructor
      · intro hs; exact ⟨by rw [aux s hs]; rfl, s,hs⟩
      · rintro ⟨he,j,hj⟩
        rw [he, aux j hj]; exact hj
    case CP a =>
      rw [sideMenuL_restrictTo_eq x (a := a) (by omega) (by omega)]
      simp
    case CO a c =>
      rw [sideMenuL_restrictTo_eq x (a := a) (by omega) (by omega),
          sideMenuL_restrictTo_eq x (a := c) (by omega) (by omega)]
      intro _
      simp only [List.mem_flatMap,List.mem_filterMap]
      constructor
      · rintro ⟨z,hz,q,hq,he⟩
        split at he <;> simp only [Option.some.injEq,List.cons.injEq,and_true,reduceCtorEq] at he
        obtain ⟨rfl,rfl⟩ := he
        exact ⟨hz,hq,by assumption⟩
      · rintro ⟨ha,hc,hp⟩; exact ⟨_,ha,_,hc,if_pos hp⟩

theorem frame_len (hb : S3w.BlockOK g x.t b) {F : D4.Frame d x.t}
    (hm : F ∈ framesL p x w (D4.restrictTo g p.R r b)) :
    (tags b).length = (D4.rows F.recd).length := by
  obtain ⟨s,_,front,hf,back,hb',rfl⟩ := (MP.mem_framesL p x w).mp hm
  rw [stop_eq, MP.mem_product_map] at hf
  simp only [tags_eq hb,List.length_append,List.length_map,S1.rows_project,
    hf.length_eq,back_len x w r g p hb']

theorem frame_iff (hb : S3w.BlockOK g x.t b) (f : Rows d) {F : D4.Frame d x.t}
    (he : D4.rows F.recd = (tags b).map f) :
    F ∈ framesL p x w (D4.restrictTo g p.R r b) ↔ valid x w r f b ∧ F = frame hd g p r f f b := by
  rw [MP.mem_framesL]
  rw [tags_eq hb, List.map_append,List.map_map] at he
  constructor
  · rintro ⟨s,hs,front,hf,back,hb',rfl⟩
    simp only [S1.rows_project] at he
    rw [stop_eq, MP.mem_product_map] at hf
    have hl : front.length = (b.stretch.map (f ∘ Sum.inr)).length := by rw [List.length_map,hf.length_eq]
    have he₁ := List.append_inj_left he hl
    have he₂ := List.append_inj_right he hl
    subst front back
    rw [List.forall₂_map_right_iff,List.forall₂_same] at hf
    obtain ⟨rfl,hv⟩ := (back_iff x w r hd g p hb f s).mp ⟨hs,hb'⟩
    exact ⟨⟨hf,hv⟩,by simp [frame,tags_eq hb]⟩
  · rintro ⟨⟨hf,hb'⟩,rfl⟩
    obtain ⟨hs,ht⟩ := (back_iff x w r hd g p hb f _).mpr ⟨rfl,hb'⟩
    refine ⟨_,hs, b.stretch.map (fun v => f (.inr v)), ?_, _, ht, ?_⟩
    · rw [stop_eq, MP.mem_product_map, List.forall₂_map_right_iff,List.forall₂_same]
      exact hf
    · simp [frame,tags_eq hb,Function.comp_def]


end CritFPTAS.CA1V2J.P7K.S6.G.CX
