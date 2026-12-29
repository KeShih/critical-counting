import CritFPTAS.CA1V2I
import CritFPTAS.CA1V2_P21_alt_agy_Setup
import CritFPTAS.CA1V2_P21_ClassD
import CritFPTAS.CA1V2_P23
import CritFPTAS.CA1V2_P23_Run
import CritFPTAS.CA1V2_P23_Window
import CritFPTAS.CA1V2_P16_Replay
import CritFPTAS.CA1V2_P7_Frontier
import CritFPTAS.CA1V2_P3_Setup

/-!
# CA-1 v2, P21 (altAgy). Priority factor extraction on a clean singleton

Proves `weight_eq_priority`: for clean singletons, `P16.ReplayScale.weight` equals `D9.priorityFactor`.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P21.altAgy
open Finset MeasureTheory AH AH.N ReadoutAsm CA2 SC.Phi SC.Words P8 P21
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

variable {d m t : ℕ}

/-! ### 1. Spin-independence of `.CD` words in `D9.layer` -/


/-! ### 2. Priority factor extraction on a clean singleton -/

section Priority

open D3 P16 P16.ReplayScale SC.Phi.N.lemmaB_inj_aux

private lemma flatMap_update_perm {α β : Type} [DecidableEq α] {f : α → List β}
    {xs : List α} {a : α} {ys : List β} (ha : a ∉ xs) :
    xs.flatMap (Function.update f a ys) = xs.flatMap f := by
  apply List.flatMap_congr
  intro x hx
  have hne : x ≠ a := fun h => ha (h ▸ hx)
  simp [Function.update_of_ne hne]

private lemma words_nodup_of_inv {g : ℕ} {xs : List (Item d)} (hi : SC.Phi.Inv g xs) :
    (words xs).Nodup := by
  have hp := P3.Barrier.all_gaps hi.gap hi.lohi
  have hlo_all := hi.lohi
  have hlt : (words xs).Pairwise (fun u v => u.s < v.s) := by
    clear hi
    induction xs with
    | nil => simp [words]
    | cons x xs ih =>
      obtain ⟨hx, hxs⟩ := List.pairwise_cons.mp hp
      have hlo := hlo_all x List.mem_cons_self
      have hlo' : ∀ y ∈ xs, y.lo ≤ y.hi := fun y hy => hlo_all y (List.mem_cons_of_mem _ hy)
      cases x with
      | ob => exact ih hxs hlo'
      | wd u =>
        refine List.pairwise_cons.mpr ⟨fun v hv => ?_, ih hxs hlo'⟩
        obtain ⟨z, hz, hz'⟩ := List.mem_filterMap.mp hv
        cases z with
        | ob => simp at hz'
        | wd v' =>
          cases hz'
          have hgap : u.e + g < v.s := hx (.wd v) hz
          change u.s ≤ u.e at hlo
          omega
  exact hlt.imp fun h he => (ne_of_lt h) (congrArg (fun w : WWord d => w.s) he)

private lemma trace_move_perm {g : ℕ} {r : Trace d} {work : List (Item d)} {b : Move d}
    {v : WWord d} (hm : b ∈ moves g work) (hr : b.result = .wd v) (hn : SC.Phi.Inv g b.work) :
    ((words b.work).flatMap (r.move b).free).Perm ((words work).flatMap r.free) := by
  obtain ⟨hf, _, _⟩ := P3.Coordinates.move_focus (l := ⟨work, fun _ _ => 0, []⟩) hm
  have hw : work = b.pre ++ b.left :: .wd b.word :: b.right :: b.post := (focus_spec hf).1
  have hnd := words_nodup_of_inv hn
  have hbw : b.work = b.pre ++ wrap b.left b.right (jLE b.events) (jRE b.events) (.wd v) ++ b.post := by
    rw [Move.work, hr]
  rw [hbw] at hnd
  have hv_pre : v ∉ words b.pre := by
    intro h
    rw [words, List.filterMap_append, List.filterMap_append, List.nodup_append] at hnd
    have hm1 : v ∈ words b.pre ++ words (wrap b.left b.right (jLE b.events) (jRE b.events) (.wd v)) :=
      List.mem_append_left _ h
    have hv_wrap : v ∈ words (wrap b.left b.right (jLE b.events) (jRE b.events) (.wd v)) := by
      cases jLE b.events <;> cases jRE b.events <;> simp [wrap, words]
    have hnd1 := (List.nodup_append.mp hnd.1).2.2 v h v hv_wrap rfl
    exact hnd1
  have hv_post : v ∉ words b.post := by
    intro h
    rw [words, List.filterMap_append, List.filterMap_append, List.nodup_append] at hnd
    have hv_wrap : v ∈ words (wrap b.left b.right (jLE b.events) (jRE b.events) (.wd v)) := by
      cases jLE b.events <;> cases jRE b.events <;> simp [wrap, words]
    exact hnd.2.2 v (List.mem_append_right _ hv_wrap) v h rfl
  have hv_left : jLE b.events = false → ∀ u, b.left = .wd u → v ≠ u := by
    intro hj u hu hvu
    subst u
    rw [hj, hu] at hnd
    cases hre : jRE b.events <;> cases hbr : b.right <;> rw [hre, hbr] at hnd <;>
      simp [wrap, words, List.nodup_append] at hnd
  have hv_right : jRE b.events = false → ∀ u, b.right = .wd u → v ≠ u := by
    intro hj u hu hvu
    subst u
    rw [hj, hu] at hnd
    cases hle : jLE b.events <;> cases hbl : b.left <;> rw [hle, hbl] at hnd <;>
      simp [wrap, words, List.nodup_append] at hnd
  have hwd_wrap : words (wrap b.left b.right (jLE b.events) (jRE b.events) (.wd v)) =
      (if jLE b.events then [] else words [b.left]) ++ [v] ++
      (if jRE b.events then [] else words [b.right]) := by
    cases jLE b.events <;> cases jRE b.events <;> cases b.left <;> cases b.right <;>
      simp [wrap, words]
  have hwords_old : words work =
      words b.pre ++ words [b.left] ++ [b.word] ++ words [b.right] ++ words b.post := by
    rw [hw]
    simp only [words, List.filterMap_append, List.filterMap_cons, List.filterMap_nil, List.append_assoc]
    cases b.left <;> cases b.right <;> simp
  have hwords_new : words b.work =
      words b.pre ++ (if jLE b.events then [] else words [b.left]) ++ [v] ++
      (if jRE b.events then [] else words [b.right]) ++ words b.post := by
    have hfa : ∀ xs ys : List (Item d), words (xs ++ ys) = words xs ++ words ys :=
      fun _ _ => List.filterMap_append
    rw [hbw, hfa, hfa, hwd_wrap]
    simp [List.append_assoc]
  have hmv : (r.move b).free = Function.update r.free v (r.merge b) := by
    simp [Trace.move, hr]
  rw [hwords_new, hwords_old, hmv]
  simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    Function.update_self, flatMap_update_perm hv_pre, flatMap_update_perm hv_post]
  have hL : (if jLE b.events then [] else words [b.left]).flatMap (Function.update r.free v (r.merge b)) ++
      r.nextTo (jLE b.events) b.left = (words [b.left]).flatMap r.free := by
    cases hl : b.left with
    | ob => cases jLE b.events <;> simp [Trace.nextTo, words]
    | wd u =>
      cases hj : jLE b.events
      · simp [Trace.nextTo, words, Function.update_of_ne (hv_left hj u hl).symm]
      · simp [Trace.nextTo, words]
  have hR : (if jRE b.events then [] else words [b.right]).flatMap (Function.update r.free v (r.merge b)) ++
      r.nextTo (jRE b.events) b.right = (words [b.right]).flatMap r.free := by
    cases hr' : b.right with
    | ob => cases jRE b.events <;> simp [Trace.nextTo, words]
    | wd u =>
      cases hj : jRE b.events
      · simp [Trace.nextTo, words, Function.update_of_ne (hv_right hj u hr').symm]
      · simp [Trace.nextTo, words]
  have ha : ∀ a₁ a₂ a₃ a₄ a₅ a₆ : List D4.Span,
      List.Perm (a₁ ++ ((a₂ ++ a₃) ++ a₄) ++ a₅ ++ a₆)
        ((a₁ ++ a₄) ++ a₂ ++ (a₅ ++ a₃) ++ a₆) := by
    intro a₁ a₂ a₃ a₄ a₅ a₆
    have h1 : List.Perm (((a₂ ++ a₃) ++ a₄)) (a₄ ++ (a₂ ++ a₃)) := List.perm_append_comm
    have h2 : List.Perm (a₁ ++ ((a₂ ++ a₃) ++ a₄) ++ a₅ ++ a₆)
        (a₁ ++ (a₄ ++ (a₂ ++ a₃)) ++ a₅ ++ a₆) :=
      ((h1.append_left a₁).append_right a₅).append_right a₆
    refine h2.trans ?_
    have h3 : a₁ ++ (a₄ ++ (a₂ ++ a₃)) ++ a₅ ++ a₆ =
        (a₁ ++ a₄) ++ (a₂ ++ (a₃ ++ a₅)) ++ a₆ := by simp [List.append_assoc]
    have h4 : (a₁ ++ a₄) ++ (a₂ ++ (a₅ ++ a₃)) ++ a₆ =
        (a₁ ++ a₄) ++ a₂ ++ (a₅ ++ a₃) ++ a₆ := by simp [List.append_assoc]
    rw [h3, ← h4]
    exact (((List.perm_append_comm (l₁ := a₃) (l₂ := a₅)).append_left a₂).append_left (a₁ ++ a₄)).append_right a₆
  have hperm1 := List.Perm.append_left ((words b.pre).flatMap r.free)
    (ha ((if jLE b.events then [] else words [b.left]).flatMap (Function.update r.free v (r.merge b)))
        (r.free b.word) (r.nextTo (jRE b.events) b.right) (r.nextTo (jLE b.events) b.left)
        ((if jRE b.events then [] else words [b.right]).flatMap (Function.update r.free v (r.merge b)))
        ((words b.post).flatMap r.free))
  rw [hL, hR] at hperm1
  simpa only [Trace.merge, List.append_assoc] using hperm1

private lemma trace_run_clean (hd : 2 ≤ d) (L : Plan d) (p : Par) (x : Instc d)
    (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g) {n : ℕ} {a : Replay d x.t}
    (ha : a ∈ P23.sentinel L p x n) (hc : P23.Clean a) :
    let b := D2.beginReplay L.block.g p.R (insert 0 (insert x.t ∅)) a.src
    let r₀ : Trace d := ⟨fun v => [(v.s, v.e)], []⟩
    let r := Trace.run L.block.g r₀ b.work a.steps
    r.frozen = [] ∧
    ((words a.work).flatMap r.free).Perm ((words b.work).map fun v => (v.s, v.e)) := by
  induction n generalizing a with
  | zero =>
    obtain ⟨s, _, rfl⟩ := List.mem_map.mp ha
    have hP : insert 0 (insert x.t (insert 0 (insert x.t (∅ : Finset ℕ)))) =
        insert 0 (insert x.t ∅) := by ext; simp
    refine ⟨rfl, ?_⟩
    change ((words (D2.beginReplay L.block.g p.R ∅ s).work).flatMap (fun v => [(v.s, v.e)])).Perm
      ((words (D2.beginReplay L.block.g p.R (insert 0 (insert x.t ∅)) s).work).map fun v => (v.s, v.e))
    have hfm : ∀ (l : List (WWord d)), l.flatMap (fun v => [(v.s, v.e)]) = l.map (fun v => (v.s, v.e)) := by
      intro l; induction l <;> simp_all
    rw [hfm]
    simp only [D2.beginReplay, hP]
    exact List.Perm.refl _
  | succ n ih =>
    have hn := (P23.sentinel_valid L p x hr hg ha).1
    have ht := P23.time_bound L p x hr hg ha
    rw [P23.sentinel_succ] at ha
    obtain ⟨y, hy, h⟩ := List.mem_flatMap.mp ha
    unfold reduce at h
    split at h
    · obtain ⟨⟨m, j⟩, hj, rfl⟩ := List.mem_map.mp h
      have hm : m ∈ moves L.block.g y.work :=
        List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp hj)
      have hi := (P23.sentinel_valid L p x hr hg hy).1
      obtain ⟨hc', v, hv⟩ := P23.clean_advance hg hi hm hn ht hc
      obtain ⟨hfr, hperm⟩ := ih hy hc'
      obtain ⟨_, ly, hly, hwy, _, _⟩ := P23.local_clean L p x hd hr hg hy hc'
      have hrun_work : ∀ ss (r : Trace d) (l : Layer d) (l' : Layer d),
          D9.layer L p {y with fixed := []} = some l' →
          ss.foldlM (fun v s => (D4.localMove L.block.g v.work s).map v.applyMove) l = some l' →
          ∀ s, D4.localMove L.block.g l'.work s = some m →
          Trace.run L.block.g r l.work (ss ++ [s]) = (Trace.run L.block.g r l.work ss).move m := by
        intro ss
        induction ss with
        | nil =>
          intro r l l' _ hfold s hloc
          simp only [List.foldlM_nil] at hfold
          cases Option.some.inj hfold
          simp [Trace.run, hloc]
        | cons s₀ ss ihs =>
          intro r l l' hly' hfold s hloc
          simp only [List.cons_append, List.foldlM_cons] at hfold ⊢
          cases hloc₀ : D4.localMove L.block.g l.work s₀ with
          | none => simp [hloc₀] at hfold
          | some m₀ =>
            simp only [hloc₀, Option.map_some] at hfold
            have hmw : (l.applyMove m₀).work = m₀.work := by
              unfold Layer.applyMove; split <;> rfl
            simp only [Trace.run, hloc₀]
            rw [← hmw]
            exact ihs (r.move m₀) (l.applyMove m₀) l' hly' hfold s hloc
      have hbl : D4.blockers {y with fixed := []} = insert 0 (insert x.t ∅) :=
        (P23.local_clean L p x hd hr hg hy hc').1
      have hloc := P23.local_move_self hd L.block.g j (insert 0 (insert x.t ∅)) hm
      let b0 := D2.beginReplay L.block.g p.R (insert 0 (insert x.t ∅)) y.src
      let r0 : Trace d := ⟨fun v => [(v.s, v.e)], []⟩
      let l0 : Layer d := ⟨b0.work, fun u => D9.spinTable y.src (u.s, u.e)
        (keptSides u.st) (keptForward u.st), []⟩
      have hfold : y.steps.foldlM
          (fun v s => (D4.localMove L.block.g v.work s).map v.applyMove) l0 = some ly := by
        unfold D9.layer at hly
        rw [hbl] at hly
        exact hly
      have hstep := hrun_work y.steps r0 l0 ly hly hfold
        (m.record L.block.g (insert 0 (insert x.t ∅)) j) (hwy.symm ▸ hloc)
      change (Trace.run L.block.g r0 b0.work (y.steps ++ [m.record L.block.g (insert 0 (insert x.t ∅)) j])).frozen = [] ∧
        ((words m.work).flatMap (Trace.run L.block.g r0 b0.work (y.steps ++ [m.record L.block.g (insert 0 (insert x.t ∅)) j])).free).Perm
          ((words b0.work).map fun v => (v.s, v.e))
      rw [hstep]
      refine ⟨by simp [Trace.move, hv]; exact hfr, ?_⟩
      exact (trace_move_perm hm hv hn).trans hperm
    · rw [List.mem_singleton.mp h] at hc ⊢
      exact ih hy hc

theorem weight_eq_priority (hd : 2 ≤ d) (Q : Quadrature d m) (L : Plan d) (p : Par) (x : Instc d)
    (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g) (w : Word d x.t) (ρ : Fin x.t → Fin m)
    {I : Part d x.t} (hi : I ∈ D9.singles L p x) (hs : I.recd.base.implicitShape = true) :
    P16.ReplayScale.weight Q L p I.hist (D3.draw w ρ) = D9.priorityFactor Q I.hist.src w ρ := by
  obtain ⟨y, hy, b, hb, hhist, v, hv⟩ := P23.decode hi hs
  obtain ⟨hwords, _, hclean, hcov⟩ := P23.single_free hd L p x hr hg hy hb hv.word
  obtain ⟨hstep, hfix⟩ := P23.clean_steps hd L p x hr hg hy hclean
  have hv_inv := (P23.sentinel_valid L p x hr hg (n := rounds L p x ∅) hy).1
  have hin : ∀ u ∈ words y.work, b.span.1 ≤ u.s ∧ u.e ≤ b.span.2 := by
    rw [hwords]
    have hgap := P3.Barrier.all_gaps hv_inv.gap hv_inv.lohi
    have hpw : (b.stretch ++ [v]).Pairwise (fun a b => a.e < b.s) := by
      rw [← hwords]
      clear hwords hcov hstep hfix
      generalize y.work = ys at hgap
      induction ys with
      | nil => simp [words]
      | cons a as ih =>
        obtain ⟨ha, has⟩ := List.pairwise_cons.mp hgap
        cases a with
        | ob => exact ih has
        | wd u =>
          refine List.pairwise_cons.mpr ⟨fun z hz => ?_, ih has⟩
          obtain ⟨q, hq, hq'⟩ := List.mem_filterMap.mp hz
          cases q <;> simp at hq'
          subst z
          exact lt_of_le_of_lt (Nat.le_add_right ..) (ha _ hq)
    intro u hu
    have hl : b.span.1 ≤ u.s := by
      unfold D4.Block.span; rw [hv.word]
      cases hst : b.stretch with
      | nil => rw [hst] at hu; simp [List.mem_singleton.mp hu, Item.lo]
      | cons z zs =>
        rw [hst, List.cons_append] at hu hpw
        change z.s ≤ u.s
        rcases List.mem_cons.mp hu with rfl | hu
        · exact le_rfl
        · have hz : z.s ≤ z.e := by
            have hm : Item.wd z ∈ y.work := by
              have : z ∈ words y.work := by rw [hwords, hst]; simp
              obtain ⟨q, hq, hq'⟩ := List.mem_filterMap.mp this
              cases q <;> simp at hq'; exact hq' ▸ hq
            exact hv_inv.lohi _ hm
          exact hz.trans ((List.pairwise_cons.mp hpw).1 u hu).le
    have hr' : u.e ≤ b.span.2 := by
      unfold D4.Block.span; rw [hv.word]; change u.e ≤ v.e
      rcases List.mem_append.mp hu with hu | hu
      · have hv_le : v.s ≤ v.e := by
          have hm : Item.wd v ∈ y.work := by
            have : v ∈ words y.work := by rw [hwords]; simp
            obtain ⟨q, hq, hq'⟩ := List.mem_filterMap.mp this
            cases q <;> simp at hq'; exact hq' ▸ hq
          exact hv_inv.lohi _ hm
        exact ((List.pairwise_append.mp hpw).2.2 u hu v List.mem_cons_self).le.trans hv_le
      · rw [List.mem_singleton.mp hu]
    exact ⟨hl, hr'⟩
  have hsite (i : ℕ) (h : ∃ u ∈ words y.work, i ∈ Icc u.s u.e) : D4.inside b.span i := by
    obtain ⟨u, hu, h⟩ := h
    obtain ⟨hl, hr'⟩ := hin u hu
    exact decide_eq_true ⟨hl.trans (mem_Icc.mp h).1, (mem_Icc.mp h).2.trans hr'⟩
  have hsrc : I.hist.src = y.src := by
    rw [hhist]
    exact P23.restrict_all (P23.sentinel_reach L p x hy).1 (fun i hi => hsite i (hcov i hi))
  have hsteps : I.hist.steps = y.steps := by
    rw [hhist]
    exact List.filter_eq_self.mpr (fun e he => hsite _ (hstep _ he))
  have hfixed : I.hist.fixed = [] := by
    rw [hhist]
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro z hz
    obtain ⟨hz, hz'⟩ := List.mem_filter.mp hz
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hz'
    have hsrc' : D4.restrictSource y.src b.span = y.src := by
      change (D4.restrictTo L.block.g p.R y b).src = y.src
      rw [← hhist]; exact hsrc
    exact hz'.2 (hsrc'.symm ▸ hfix _ hz)
  have hbl_y : D4.blockers y = insert 0 (insert x.t ∅) :=
    (P23.local_clean L p x hd hr hg hy hclean).1
  have hbl_I : insert 0 (insert x.t (D4.blockers I.hist)) = insert 0 (insert x.t ∅) := by
    rw [hhist, P23.blockers_restrict, hbl_y]
    ext i; simp; tauto
  have hwords_I : words I.hist.work = words y.work := by
    rw [hhist, hwords]
    change words (b.stretch.map Item.wd ++ [b.terminal]) = _
    simp [words, hv.word, List.filterMap_map]
  obtain ⟨hfr, hperm⟩ := trace_run_clean hd L p x hr hg hy hclean
  have hspans_perm : (P16.ReplayScale.spans L p I.hist).Perm
      ((words (D2.beginReplay L.block.g p.R (insert 0 (insert x.t ∅)) y.src).work).map
        fun u => (u.s, u.e)) := by
    unfold P16.ReplayScale.spans Trace.output
    have hbeg : D2.beginReplay L.block.g p.R (D4.blockers I.hist) I.hist.src =
        D2.beginReplay L.block.g p.R (insert 0 (insert x.t ∅)) y.src := by
      simp only [D2.beginReplay, hsrc, hbl_I]
      have : insert 0 (insert x.t (insert 0 (insert x.t (∅ : Finset ℕ)))) = insert 0 (insert x.t ∅) := by
        ext; simp
      rw [this]
    dsimp only
    rw [hbeg, hfixed, hsteps, hwords_I, hfr, List.append_nil]
    exact hperm
  rw [P16.ReplayScale.weight, P16.ReplayScale.at_spans, ← P16.all_factors]
  refine prod_congr rfl fun k _ => ?_
  rw [← P16.ReplayScale.at_entry, hsrc]
  apply congrArg List.prod
  apply congrArg (List.map _)
  have hcol_perm : (P16.ReplayScale.collect y.src (P16.ReplayScale.spans L p I.hist) k).Perm
      (P16.ReplayScale.collect y.src
        ((words (D2.beginReplay L.block.g p.R (insert 0 (insert x.t ∅)) y.src).work).map
          fun u => (u.s, u.e)) k) :=
    hspans_perm.flatMap (fun _ _ => List.Perm.refl _)
  suffices hinit : P16.ReplayScale.collect y.src
      ((words (D2.beginReplay L.block.g p.R (insert 0 (insert x.t ∅)) y.src).work).map
        fun u => (u.s, u.e)) k = P16.ReplayScale.entry y.src k by
    rw [hinit] at hcol_perm
    rcases he : P16.ReplayScale.entry y.src k with _ | ⟨a, l⟩
    · exact List.perm_nil.mp (he ▸ hcol_perm)
    · have hl : l = [] := by
        unfold P16.ReplayScale.entry at he
        split at he
        · cases he; rfl
        · split at he
          · cases he; rfl
          · cases he
      subst l
      exact List.perm_singleton.mp (he ▸ hcol_perm)
  by_cases hent : P16.ReplayScale.entry y.src k = []
  · simp [P16.ReplayScale.collect, hent]
  · have hmem_sup : k.val ∈ D2.support p.R y.src := by
      have hused : P3.Used y.src k := by
        unfold P16.ReplayScale.entry at hent
        split at hent
        · exact P3.centered_used (P23.sentinel_reach L p x hy).1 k (by assumption)
        · split at hent
          · exact Or.inr (by assumption)
          · exact (hent rfl).elim
      exact P3.used_mem (P23.sentinel_reach L p x hy).1 k hused
    have hy0_inv : SC.Phi.Inv L.block.g
        (D2.beginReplay L.block.g p.R (insert 0 (insert x.t ∅)) y.src).work := by
      have hP : insert 0 (insert x.t (insert 0 (insert x.t (∅ : Finset ℕ)))) =
          insert 0 (insert x.t ∅) := by ext; simp
      have h' := (P23.sentinel_valid L p x hr hg (n := 0)
        (List.mem_map.mpr ⟨y.src, (P23.sentinel_reach L p x hy).1, rfl⟩)).1
      simpa only [start, D2.beginReplay, hP] using h'
    have hP0 : insert 0 (insert x.t (insert 0 (insert x.t (∅ : Finset ℕ)))) =
        insert 0 (insert x.t ∅) := by ext; simp
    let S := insert 0 (insert x.t (∅ : Finset ℕ))
    let zs := D2.spans L.block.g x.t (D2.support p.R y.src ∪ S)
    obtain ⟨z, hz, hkz⟩ := P3.Cut.containing_span (mem_union_left S hmem_sup)
      (P3.support_bound (P23.sentinel_reach L p x hy).1 k.val hmem_sup) L.block.g
    have hdisj : Disjoint S (Icc z.1 z.2) := by
      by_contra hnd
      have hf_mem : ∃ f ∈ y.fixed, k.val ∈ Icc f.1 f.2 := by
        have hy_fix : y.fixed = (start L p x ∅ y.src).fixed := by
          have hgen : ∀ rn (z : Replay d x.t), z ∈ P23.sentinel L p x rn →
              z.fixed = (start L p x ∅ z.src).fixed := by
            intro rn
            induction rn with
            | zero =>
              intro z hz
              obtain ⟨s', _, rfl⟩ := List.mem_map.mp hz; rfl
            | succ rn ih_f =>
              intro z hz
              rw [P23.sentinel_succ] at hz
              obtain ⟨y', hy', hstep'⟩ := List.mem_flatMap.mp hz
              unfold reduce at hstep'
              split at hstep'
              · obtain ⟨⟨m', j'⟩, _, rfl⟩ := List.mem_map.mp hstep'
                exact ih_f y' hy'
              · rw [List.mem_singleton.mp hstep']; exact ih_f y' hy'
          exact hgen (rounds L p x ∅) y hy
        rw [hy_fix]
        have hbU : ∀ i ∈ insert 0 (insert x.t (D2.support p.R y.src)), i ≤ x.t := by
          intro i hi; simp only [mem_insert] at hi
          rcases hi with rfl | rfl | hi
          · exact Nat.zero_le _
          · exact le_rfl
          · exact P3.support_bound (P23.sentinel_reach L p x hy).1 i hi
        have hbS : ∀ i ∈ S, i ≤ x.t := by simp [S]
        obtain ⟨f, hf, hkf⟩ := P3.Cut.containing_span
          (show k.val ∈ insert 0 (insert x.t (D2.support p.R y.src)) by simp [hmem_sup])
          (P3.support_bound (P23.sentinel_reach L p x hy).1 k.val hmem_sup) L.block.g
        have hwit : (witOf L.block.g S f).isSome := by
          by_contra hnone
          have hfree := (P3.free_iff (by omega) hbU hbS).mpr ⟨hf, by simpa using hnone⟩
          have hEq : insert 0 (insert x.t (D2.support p.R y.src)) ∪ S = D2.support p.R y.src ∪ S := by
            ext i; simp [S]
          rw [hEq] at hfree
          have heq := (P3.mem_spans.mp hfree.1).unique (P3.mem_spans.mp hz) hkf hkz
          exact hnd (heq ▸ hfree.2)
        exact ⟨f, List.mem_filter.mpr ⟨hf, hwit⟩, hkf⟩
      obtain ⟨f, hf, hkf⟩ := hf_mem
      exact disjoint_left.mp (hfix f hf) hmem_sup hkf
    have hmem_w : (z.1, z.2) ∈
        (words (D2.beginReplay L.block.g p.R (insert 0 (insert x.t ∅)) y.src).work).map
          fun u => (u.s, u.e) := by
      refine List.mem_map.mpr ⟨D2.freeWord p.R y.src z, ?_, rfl⟩
      rw [D2.beginReplay, hP0]
      have hdisj' : Disjoint (insert 0 (insert x.t (∅ : Finset ℕ))) (Icc z.1 z.2) := hdisj
      exact mem_words (List.mem_map.mpr ⟨z, hz, by simp only [D2.item, if_pos hdisj']⟩)
    -- All spans in words beginReplay are pairwise disjoint (separated by > g)
    have hpw_w : ((words (D2.beginReplay L.block.g p.R (insert 0 (insert x.t ∅)) y.src).work).map
        fun u => (u.s, u.e)).Pairwise (fun a b => a.2 + L.block.g < b.1) := by
      rw [List.pairwise_map]
      have hgap := P3.Barrier.all_gaps hy0_inv.gap hy0_inv.lohi
      generalize (D2.beginReplay L.block.g p.R (insert 0 (insert x.t ∅)) y.src).work = ws at hgap
      induction ws with
      | nil => simp [words]
      | cons a as ih =>
        obtain ⟨ha, has⟩ := List.pairwise_cons.mp hgap
        cases a with
        | ob => exact ih has
        | wd u =>
          refine List.pairwise_cons.mpr ⟨fun u' hu' => ?_, ih has⟩
          obtain ⟨q, hq, hq'⟩ := List.mem_filterMap.mp hu'
          cases q <;> simp at hq'
          subst u'
          exact ha _ hq
    -- A pairwise-disjoint list containing exactly one interval covering k.val collects entry once
    generalize ((words (D2.beginReplay L.block.g p.R (insert 0 (insert x.t ∅)) y.src).work).map
      fun u => (u.s, u.e)) = ls at hmem_w hpw_w
    induction ls with
    | nil => cases hmem_w
    | cons a ls ih =>
      obtain ⟨ha, hls⟩ := List.pairwise_cons.mp hpw_w
      simp only [P16.ReplayScale.collect, List.flatMap_cons]
      rcases List.mem_cons.mp hmem_w with rfl | hmem'
      · rw [if_pos hkz]
        have hnil : P16.ReplayScale.collect y.src ls k = [] := by
          apply List.flatMap_eq_nil_iff.mpr
          intro u hu
          have hlt := ha u hu
          rw [if_neg]
          intro hku
          rw [mem_Icc] at hkz hku
          omega
        change P16.ReplayScale.entry y.src k ++ P16.ReplayScale.collect y.src ls k = _
        rw [hnil, List.append_nil]
      · have hnot : k.val ∉ Icc a.1 a.2 := by
          intro hka
          have hlt := ha z hmem'
          rw [mem_Icc] at hkz hka
          omega
        rw [if_neg hnot, List.nil_append]
        exact ih hmem' hls

end Priority

end CritFPTAS.CA1V2J.P21.altAgy
end
