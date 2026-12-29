import CritFPTAS.CA1V2_P16_alt_agy_OptShort
import CritFPTAS.CA1V2_P7K_S6_g_4

/-! P16. Single optional blocks without short rows, including the U4 link corrections. -/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.LinkForm

open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words D4 P21 P12 P16 altAgy altAgy.W2
open AH.N.RD8S (slotL)
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

variable {d m t : ℕ}

def NoShort (I : Part d t) : Prop := ∀ q ∈ D4.rows I.recd, D4.short q.1 = false

def tags (I : Part d t) : List CTerm := (D4.rows I.recd).map fun q => q.1.term

def spans (I : Part d t) : List D4.Span :=
  I.recd.base.strPiv.zip (I.recd.base.strPiv.tail ++ [I.recd.base.tmark])

/-- A front row uses the actual path slot and the gap to the next pivot. -/
def Stop (x : Instc d) (w : Word d x.t) (q : D4.Inc d) (ij : D4.Span) : Prop :=
  ∃ hi : ij.1 < x.t,
    let s := slotL (letterAt w ⟨ij.1, hi⟩)
    q = D4.annotate ij.1 none { D4.vacant ij.1 s .stop with term := q.1.term } ∧
    (q.1.term = .static ∨ ∃ r < D4.depth x w ij.1 s, q.1.term = .u4E (ij.2 - ij.1) r)

/-- The terminal slot is chosen independently of the path slot. -/
def Back (x : Instc d) (w : Word d x.t) (j : ℕ) (s : Fin d) (q : D4.Inc d) : Prop :=
  q = D4.annotate j none { D4.vacant j s .fore with term := q.1.term } ∧
    (q.1.term = .static ∨ (∃ r < D4.depth x w j s, q.1.term = .n16A r) ∨
      (∃ r < D4.depth x w j s, q.1.term = .n16E r))

structure Rows (L : Plan d) (p : Par) (x : Instc d) (w : Word d x.t)
    (I : Part d x.t) (front : List (D4.Inc d)) (qb : D4.Inc d) : Prop where
  rows : D4.rows I.recd = front ++ [qb]
  length : front.length = I.recd.base.strPiv.length
  stops : List.Forall₂ (Stop x w) front (spans I)
  back : Back x w I.recd.base.tmark I.recd.base.tslot qb
  emit : I = D4.emit L x w [] ⟨I.hist,
    D4.project (D4.skeleton p.R I.hist I.recd.base.tslot) (front ++ [qb])⟩

section
variable {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t} {I : Part d x.t}

theorem stop_of_mem {ij : D4.Span} {q : D4.Inc d}
    (hm : q ∈ D4.stopped L x w ij) (hz : q.1.term ≠ .z4) : Stop x w q ij := by
  unfold D4.stopped at hm
  dsimp only at hm
  split at hm
  · rename_i hi
    refine ⟨hi, ?_⟩
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hm
    unfold D4.terms at hr
    dsimp only at hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact ⟨rfl, Or.inl rfl⟩
    rcases List.mem_append.mp hr with hr | hr
    · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hr
      exact ⟨rfl, Or.inr ⟨k, List.mem_range.mp hk, rfl⟩⟩
    · obtain ⟨k, _, rfl⟩ := List.mem_map.mp hr
      exact (hz rfl).elim
  · cases hm

theorem back_of_mem {j : ℕ} {s : Fin d} {q : D4.Inc d}
    (hm : q ∈ D4.atSlot L x w j j none s) (hns : D4.short q.1 = false)
    (hz : q.1.term ≠ .z4) : Back x w j s q := by
  unfold D4.atSlot at hm
  dsimp only at hm
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hm
  obtain ⟨r₁, h₁, ht⟩ := List.mem_flatMap.mp hr
  obtain ⟨r₀, h₀, ha⟩ := List.mem_flatMap.mp h₁
  have hc := (terms_ch' L x w s true 0 ht).trans (alternatives_ch' x.t true ha)
  rcases List.mem_cons.mp h₀ with rfl | h₀
  · have ha' : r₁ = D4.vacant j s .fore := List.mem_singleton.mp ha
    subst r₁
    unfold D4.terms at ht
    dsimp only at ht
    rcases List.mem_cons.mp ht with rfl | ht
    · exact ⟨rfl, Or.inl rfl⟩
    rcases List.mem_append.mp ht with ht | ht
    · change _ ∈ ([] ++ (List.range (D4.depth x w j s)).flatMap (fun k =>
        [{D4.vacant j s .fore with term := .n16A k},
         {D4.vacant j s .fore with term := .n16E k}])) at ht
      rw [List.nil_append] at ht
      obtain ⟨k, hk, he⟩ := List.mem_flatMap.mp ht
      rcases List.mem_cons.mp he with rfl | he
      · exact ⟨rfl, Or.inr (Or.inl ⟨k, List.mem_range.mp hk, rfl⟩)⟩
      · rcases List.mem_singleton.mp he with rfl
        exact ⟨rfl, Or.inr (Or.inr ⟨k, List.mem_range.mp hk, rfl⟩)⟩
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp ht
      exact (hz rfl).elim
  · have hn := outputs_ch_ne' x w j s h₀
    change D4.short r = false at hns
    cases h : r₀.ch <;> simp [D4.short, hc, h] at hns hn

private theorem noShort_arrow {ds : List (D4.Declaration x.V)} {rs : List (D4.Inc d)}
    {q r : D4.Inc d} (hm : r ∈ D4.arrows x w ds rs q) (hs : D4.short r.1 = false) :
    r = q := by
  unfold D4.arrows at hm
  split at hm
  · rename_i hc
    obtain ⟨y, _, he⟩ := List.mem_filterMap.mp hm
    simp only [D4.matchInput, bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at he
    obtain ⟨_, _, _, _, _, _, rfl⟩ := he
    simp [D4.short, hc] at hs
  split at hm
  · rename_i hd
    split at hm
    · obtain ⟨D, _, he⟩ := List.mem_filterMap.mp hm
      simp only [D4.land, bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at he
      obtain ⟨_, _, _, _, rfl⟩ := he
      cases h : q.1.ch <;> simp [D4.short, D4.demand, h] at hs hd
    · cases hm
  exact List.mem_singleton.mp hm

private theorem noShort_wire {ds : List (D4.Declaration x.V)} {rs : List (D4.Inc d)}
    {us vs : List (D4.Inc d)}
    (h : List.Forall₂ (fun u v => u ∈ D4.arrows x w ds rs v) us vs)
    (hs : ∀ q ∈ us, D4.short q.1 = false) : us = vs := by
  induction h with
  | nil => rfl
  | cons hm _ ih =>
    exact congrArg₂ List.cons (noShort_arrow hm (hs _ List.mem_cons_self))
      (ih fun q hq => hs _ (List.mem_cons_of_mem _ hq))

theorem rows_of_decorate (hdec : [I] ∈ D4.decorate L p x w [I.hist])
    (hopt : isOptPart L p x I) (hns : NoShort I) :
    ∃ front qb, Rows L p x w I front qb := by
  classical
  unfold D4.decorate at hdec
  obtain ⟨fs, hfs, hdec⟩ := List.mem_flatMap.mp hdec
  obtain ⟨F, hF, rfl⟩ : ∃ F ∈ D4.frames L p x w I.hist, fs = [F] := by
    simpa [D4.product] using hfs
  obtain ⟨wired, hwired, he⟩ := List.mem_filterMap.mp hdec
  obtain ⟨G, hG, rfl⟩ : ∃ G ∈ D4.wire x w _ _ F, wired = [G] := by
    simpa [D4.product] using hwired
  dsimp only at he
  split at he
  swap
  · cases he
  have hGI : D4.emit L x w (D4.matrix [G]) G = I := (List.cons.inj (Option.some.inj he)).1
  have hGr : D4.rows G.recd = D4.rows I.recd := by rw [← hGI]; rfl
  have hmat : D4.matrix [G] = [] := by
    unfold D4.matrix
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.filter_eq_nil_iff, beq_iff_eq]
    intro q hq hc
    have h₁ := hns q (hGr ▸ hq)
    simp [D4.short, hc] at h₁
  rw [hmat] at hGI
  obtain ⟨qs, hqs, hGeq⟩ := List.mem_map.mp hG
  have hqeq : qs = D4.rows I.recd := by rw [← hGr, ← hGeq]; exact rows_project_eq'.symm
  have hw := List.forall₂_map_right_iff.mp (mem_product_iff_forall₂'.mp hqs)
  have hqF := noShort_wire hw (fun q hq => hns q (hqeq ▸ hq))
  obtain ⟨s, _, hF⟩ := List.mem_flatMap.mp hF
  obtain ⟨front, hf, hF⟩ := List.mem_flatMap.mp hF
  obtain ⟨back, hb, hFeq⟩ := List.mem_map.mp hF
  have hqfb : qs = front ++ back := by rw [hqF, ← hFeq]; exact rows_project_eq'
  have hI : I = D4.emit L x w [] ⟨I.hist, D4.project (D4.skeleton p.R I.hist s) (front ++ back)⟩ := by
    rw [← hGI, ← hGeq, ← hFeq, hqfb]
    rfl
  have hr : I.recd = D4.project (D4.skeleton p.R I.hist s) (front ++ back) :=
    (congrArg Part.recd hI).trans (emit_nil_recd ..)
  have hslot : I.recd.base.tslot = s := by rw [hr]; rfl
  have hkind : D4.kind (D4.terminal I.hist) = .D := by
    have hk := hopt.1
    rw [hr] at hk
    exact hk
  obtain ⟨qb, hqb, rfl⟩ : ∃ qb ∈ D4.atSlot L x w I.recd.base.tmark I.recd.base.tmark none s,
      back = [qb] := by
    unfold D4.terminalRows at hb
    cases htm : D4.terminal I.hist with
    | ob => rw [htm] at hkind; cases hkind
    | wd u =>
      rw [htm] at hkind hb
      dsimp only at hb
      cases hst : u.st with
      | CD j =>
        rw [hst] at hb
        obtain ⟨qb, hm, rfl⟩ := List.mem_map.mp hb
        have htm' : I.recd.base.tmark = j := by
          rw [hr]; simp [D4.project, D4.skeleton, D4.mark, htm, hst, WSt.cdPiv]
        exact ⟨qb, htm'.symm ▸ hm, rfl⟩
      | _ => simp [D4.kind, kindOf, hst] at hkind
  have hrows := hqeq.symm.trans hqfb
  have hst : List.Forall₂ (fun q ij => q ∈ D4.stopped L x w ij) front (spans I) := by
    have hc := mem_product_iff_forall₂'.mp hf
    unfold D4.stopMenus at hc
    unfold spans
    rw [hr]
    exact List.forall₂_map_right_iff.mp hc
  have hlen : front.length = I.recd.base.strPiv.length := by
    rw [hst.length_eq, spans, List.length_zip]
    cases I.recd.base.strPiv <;> simp
  have hback : qb ∈ D4.rows I.recd := by rw [hrows]; simp
  refine ⟨front, qb, hrows, hlen, ?_, ?_, ?_⟩
  · have hsub : ∀ q ∈ front, q.1.term ≠ .z4 :=
      fun q hq => hopt.2.2.2 q (hrows.symm ▸ List.mem_append_left _ hq)
    clear * - hst hsub
    generalize spans I = zs at hst ⊢
    induction hst with
    | nil => exact .nil
    | cons hm _ ih =>
      exact .cons (stop_of_mem hm (hsub _ List.mem_cons_self))
        (ih fun _ hq => hsub _ (List.mem_cons_of_mem _ hq))
  · rw [hslot]
    exact back_of_mem hqb (hns _ hback) (hopt.2.2.2 _ hback)
  · rw [hslot]
    exact hI

variable {I₁ I₂ : Part d x.t} {front : List (D4.Inc d)} {qb : D4.Inc d}

theorem Rows.recd (h : Rows L p x w I front qb) :
    I.recd = D4.project (D4.skeleton p.R I.hist I.recd.base.tslot) (front ++ [qb]) :=
  (congrArg Part.recd h.emit).trans (emit_nil_recd ..)

theorem Rows.kind (h : Rows L p x w I front qb) :
    I.recd.base.tkind = D4.kind (D4.terminal I.hist) := by rw [h.recd]; rfl

theorem Rows.pivots (h : Rows L p x w I front qb) :
    I.recd.base.strPiv = (D4.stretch I.hist).map (fun u => u.st.cdPiv.getD 0) ∧
    I.recd.base.tmark = D4.mark (D4.terminal I.hist) := by
  rw [h.recd]
  exact ⟨rfl, rfl⟩

private theorem front_unique {us vs : List (D4.Inc d)} {ijs : List D4.Span}
    (h₁ : List.Forall₂ (Stop x w) us ijs) (h₂ : List.Forall₂ (Stop x w) vs ijs)
    (ht : us.map (fun u => u.1.term) = vs.map (fun v => v.1.term)) : us = vs := by
  induction h₁ generalizing vs with
  | nil => cases h₂; rfl
  | cons hq _ ih =>
    cases h₂ with
    | cons hr h₂ =>
      obtain ⟨hi, hq, _⟩ := hq
      obtain ⟨hi', hr, _⟩ := hr
      obtain ⟨he, he'⟩ := List.cons.inj ht
      refine congrArg₂ List.cons (hq.trans ?_) (ih h₂ he')
      dsimp only at he
      rw [he]
      exact hr.symm

/-- Full equality at fixed history, terminal slot and ordered term list. -/
theorem unique_of_hist_tslot_tags
    (hdec₁ : [I₁] ∈ D4.decorate L p x w [I₁.hist])
    (hdec₂ : [I₂] ∈ D4.decorate L p x w [I₂.hist])
    (hopt₁ : isOptPart L p x I₁) (hopt₂ : isOptPart L p x I₂)
    (hns₁ : NoShort I₁) (hns₂ : NoShort I₂)
    (hh : I₁.hist = I₂.hist)
    (hs : I₁.recd.base.tslot = I₂.recd.base.tslot)
    (ht : tags I₁ = tags I₂) : I₁ = I₂ := by
  obtain ⟨us, u, h₁⟩ := rows_of_decorate hdec₁ hopt₁ hns₁
  obtain ⟨vs, v, h₂⟩ := rows_of_decorate hdec₂ hopt₂ hns₂
  have hj : I₁.recd.base.tmark = I₂.recd.base.tmark := by
    rw [h₁.pivots.2, h₂.pivots.2, hh]
  have hz : spans I₁ = spans I₂ := by
    unfold spans
    rw [h₁.pivots.1, h₂.pivots.1, hh, hj]
  unfold tags at ht
  rw [h₁.rows, h₂.rows, List.map_append, List.map_append, List.map_singleton,
    List.map_singleton] at ht
  have hfr := front_unique h₁.stops (hz.symm ▸ h₂.stops) (List.append_inj_left' ht rfl)
  have hbk : u = v := by
    refine h₁.back.1.trans ?_
    rw [hj, hs, (List.cons.inj (List.append_inj_right' ht rfl)).1]
    exact h₂.back.1.symm
  refine h₁.emit.trans (Eq.trans ?_ h₂.emit.symm)
  rw [hh, hs, hfr, hbk]

/-- Every U4 correction lies on a front span. Its gap is exactly the successor
gap in the D5 lookup and its depth uses the corresponding issuing slot. -/
theorem Rows.u4E (h : Rows L p x w I front qb)
    (hpw : (I.recd.base.strPiv ++ [I.recd.base.tmark]).Pairwise (· < ·))
    {q : D4.Inc d} (hq : q ∈ D4.rows I.recd) {g r : ℕ} (ht : q.1.term = .u4E g r) :
    q ∈ front ∧ ∃ hi : q.1.pos < x.t,
      let s := slotL (letterAt w ⟨q.1.pos, hi⟩)
      (q.1.pos, q.1.pos + g) ∈ spans I ∧ 0 < g ∧ q.1.pos + g ≤ I.recd.base.tmark ∧
      D5.stopGap I.recd.base q.1.pos = g ∧ r < D4.depth x w q.1.pos s ∧
      q = D4.annotate q.1.pos none { D4.vacant q.1.pos s .stop with term := .u4E g r } := by
  rw [h.rows] at hq
  have hfr : q ∈ front := by
    rcases List.mem_append.mp hq with hq | hq
    · exact hq
    obtain rfl := List.mem_singleton.mp hq
    rcases h.back.2 with hc | ⟨_, _, hc⟩ | ⟨_, _, hc⟩ <;> rw [hc] at ht <;> cases ht
  refine ⟨hfr, ?_⟩
  obtain ⟨⟨i,j⟩, hij, hi, he, hterms⟩ := forall2_mem_left'' h.stops hfr
  have hp : q.1.pos = i := congrArg (fun z : D4.Inc d => z.1.pos) he
  rcases hterms with hs | ⟨k, hk, hterm⟩
  · rw [hs] at ht; cases ht
  have hkr : g = j - i ∧ r = k := CTerm.u4E.inj (ht.symm.trans hterm)
  obtain ⟨hgap, hlt, hle⟩ := stopGap_of_pairwise hpw hij
  have hg : i + g = j := by omega
  refine ⟨hp.symm ▸ hi, ?_⟩
  dsimp only
  simp only [hp, hg]
  refine ⟨hij, by omega, hle, hgap.trans hkr.1.symm, hkr.2.symm ▸ hk, ?_⟩
  rw [ht] at he
  exact he

end

section Isolated

theorem part_structure (hd : 2 ≤ d) (L : Plan d) (p : Par) (x : Instc d)
    (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g) (w : Word d x.t)
    {idx : P21.Path.Index d x.t} (hidx : idx ∈ P21.Path.indices L p x ∅)
    {I : Part d x.t} (hsp : [I] ∈ split L p x (P21.Path.replayAt L p x ∅ idx))
    (hdec : [I] ∈ D4.decorate L p x w [I.hist])
    (hopt : isOptPart L p x I) (hns : NoShort I) :
    FreeIso L p x idx I ∧ 0 < I.recd.base.tmark ∧ I.recd.base.tmark < x.t ∧
    (I.recd.base.strPiv ++ [I.recd.base.tmark]).Pairwise (· < ·) ∧
    (∀ i ∈ I.recd.base.strPiv, 0 < i ∧ i < I.recd.base.tmark) ∧
    ∃ front qb, Rows L p x w I front qb := by
  have hF : FreeIso L p x idx I := ⟨hidx, hsp, by rw [hopt.1]; decide⟩
  obtain ⟨front, qb, h⟩ := rows_of_decorate hdec hopt hns
  refine ⟨hF, ?_⟩
  obtain ⟨B, u, _, hb, ht, hh, htu, _⟩ := free_one_part hd hr hg hF
  have hk := h.kind.symm.trans hopt.1
  rw [htu] at hk
  obtain ⟨j, hj⟩ : ∃ j, u.st = .CD j := by
    cases hs : u.st <;> simp [D4.kind, kindOf, hs] at hk ⊢
  have hp := empty_single_cd_pivots hd L p x hr hg hidx hb ht hj
  dsimp only at hp
  have hj' : I.recd.base.tmark = j := by
    rw [h.pivots.2, hh]; exact hp.2.2.1
  rw [hj', h.pivots.1, hh]
  exact ⟨hp.1, hp.2.1, hp.2.2.2.1, hp.2.2.2.2, front, qb, h⟩

theorem unique_of_idx_tslot_tags (hd : 2 ≤ d) (L : Plan d) (p : Par) (x : Instc d)
    (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g) (w : Word d x.t)
    {idx : P21.Path.Index d x.t} (hidx : idx ∈ P21.Path.indices L p x ∅)
    {I₁ I₂ : Part d x.t}
    (hsp₁ : [I₁] ∈ split L p x (P21.Path.replayAt L p x ∅ idx))
    (hsp₂ : [I₂] ∈ split L p x (P21.Path.replayAt L p x ∅ idx))
    (hdec₁ : [I₁] ∈ D4.decorate L p x w [I₁.hist])
    (hdec₂ : [I₂] ∈ D4.decorate L p x w [I₂.hist])
    (hopt₁ : isOptPart L p x I₁) (hopt₂ : isOptPart L p x I₂)
    (hns₁ : NoShort I₁) (hns₂ : NoShort I₂)
    (hs : I₁.recd.base.tslot = I₂.recd.base.tslot)
    (ht : tags I₁ = tags I₂) : I₁ = I₂ := by
  have hF₁ : FreeIso L p x idx I₁ := ⟨hidx, hsp₁, by rw [hopt₁.1]; decide⟩
  have hF₂ : FreeIso L p x idx I₂ := ⟨hidx, hsp₂, by rw [hopt₂.1]; decide⟩
  obtain ⟨B₁, u₁, _, _, ht₁, hh₁, _, _, hw₁, _⟩ := free_one_part hd hr hg hF₁
  obtain ⟨B₂, u₂, _, _, ht₂, hh₂, _, _, hw₂, _⟩ := free_one_part hd hr hg hF₂
  have he := hw₁.symm.trans hw₂
  have heq : B₁ = B₂ := by
    cases B₁; cases B₂
    simp only [D4.Block.mk.injEq]
    exact ⟨List.append_inj_left' he rfl, ht₁.trans
      ((congrArg Item.wd (List.cons.inj (List.append_inj_right' he rfl)).1).trans ht₂.symm)⟩
  apply unique_of_hist_tslot_tags hdec₁ hdec₂ hopt₁ hopt₂ hns₁ hns₂ _ hs ht
  rw [hh₁, hh₂, heq]

end Isolated


section Geometry

variable {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t}
  {a : CA2.Replay d x.t} {I : Part d x.t}

private theorem pivot_inside (hinv : SC.Phi.Inv L.block.g a.work) {v : WWord d}
    (hv : Item.wd v ∈ a.work) : v.s ≤ P12.pivot v ∧ P12.pivot v ≤ v.e := by
  have he : v.s ≤ v.e := hinv.lohi _ hv
  have h := (hinv.pos v (SC.Phi.mem_words hv)).2
  unfold WWord.StPos at h
  unfold P12.pivot
  cases eq : v.st <;> simp [eq, WSt.cdPiv] at h ⊢ <;> first | exact h | exact he

theorem pivot_spacing (hsp : [I] ∈ split L p x a) (hnw : I.recd.base.tkind ≠ .wall)
    (hinv : SC.Phi.Inv L.block.g a.work) :
    (I.recd.base.strPiv ++ [I.recd.base.tmark]).Pairwise (fun i j => i + L.block.g < j) := by
  obtain ⟨u, _, hw, _, _, hps, ht⟩ := P12.split_marks hsp List.mem_cons_self hnw
  obtain ⟨_, l, r, hs⟩ := P21.split_segment hsp List.mem_cons_self hnw
  rw [hw] at hs
  have hp (v : WWord d) (hv : v ∈ D4.stretch I.hist ++ [u]) :=
    pivot_inside (L := L) (x := x) (a := a) hinv (v := v) (by
      rw [hs]
      exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem hv)))
  have hh := P3.separated hinv.gap hinv.lohi
  rw [hs] at hh
  have hb := (List.pairwise_append.mp (List.pairwise_append.mp hh).1).2.1
  rw [hps, ht, ← List.map_singleton, ← List.map_append]
  rw [List.pairwise_map] at hb ⊢
  refine hb.imp_of_mem ?_
  intro v z hv hz h
  change v.e + L.block.g < z.s at h
  exact lt_of_le_of_lt (Nat.add_le_add_right (hp v hv).2 _) (h.trans_le (hp z hz).1)

theorem span_spacing
    (hp : (I.recd.base.strPiv ++ [I.recd.base.tmark]).Pairwise (fun i j => i + L.block.g < j))
    {ij : D4.Span} (hij : ij ∈ spans I) : ij.1 + L.block.g < ij.2 := by
  unfold spans at hij
  generalize I.recd.base.strPiv = xs at hp hij
  induction xs with
  | nil => simp at hij
  | cons i xs ih =>
    obtain ⟨hi, hp'⟩ := List.pairwise_cons.mp hp
    cases xs with
    | nil =>
      simp only [List.tail_cons, List.nil_append, List.zip_cons_cons, List.zip_nil_right,
        List.mem_singleton] at hij
      subst ij
      exact hi _ List.mem_cons_self
    | cons j ys =>
      simp only [List.tail_cons, List.cons_append, List.zip_cons_cons] at hij
      rcases List.mem_cons.mp hij with rfl | hij
      · exact hi _ List.mem_cons_self
      · exact ih hp' hij

/-- The actual placement index need not be an isolated index. -/
theorem placed_history {idx : P21.Path.Index d x.t}
    (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    (hpl : (idx, [I]) ∈ P21.Occurrence.placed L p x w)
    (hnw : I.recd.base.tkind ≠ .wall) :
    let a := P21.Path.replayAt L p x (permanents x.P w) idx
    ∃ B : D4.Block d, ∃ u, I.hist = D4.restrictTo L.block.g p.R a B ∧
      B.terminal = .wd u ∧ SC.Phi.words a.work = B.stretch ++ [u] := by
  obtain ⟨⟨hi, hsp⟩, _⟩ := (P21.Occurrence.placed_mem L p x w).mp hpl
  let a := P21.Path.replayAt L p x (permanents x.P w) idx
  have ha : a ∈ P3.layer L p x w (rounds L p x (permanents x.P w)) := P21.Slice.final_mem hi
  have hinv := (P3.layer_valid p x L w hr hg ha).1
  obtain ⟨bs, hbs, hlo⟩ := P21.Occurrence.layout_of_split (P3.perm_bound x w) hi hsp
  have hlen := congrArg List.length hlo
  simp only [List.length_map, List.length_singleton] at hlen
  obtain ⟨B, rfl⟩ := List.length_eq_one_iff.mp hlen.symm
  have hh : I.hist = D4.restrictTo L.block.g p.R a B := (List.cons.inj hlo).1
  obtain ⟨u, ht, _⟩ := P12.split_marks hsp List.mem_cons_self hnw
  rw [hh, RiskD9.terminal_restrict] at ht
  have hwords := (P7K.S6.G.group_words L.block.g a a.work []
    (fun y hy => (hinv.lohi _ hy).trans (P21.Gap.bounded hr hg ha y hy))
    (by simp) [B] hbs).1
  refine ⟨B, u, hh, ht, ?_⟩
  simpa [P7K.S6.G.blockWords, ht] using hwords.symm

theorem placed_window {idx : P21.Path.Index d x.t}
    (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    (hpl : (idx, [I]) ∈ P21.Occurrence.placed L p x w)
    (hnw : I.recd.base.tkind ≠ .wall) :
    (∀ n ∈ I.recd.base.strPiv ++ [I.recd.base.tmark], 0 < n ∧ n + L.block.g < x.t) ∧
      (I.recd.base.strPiv ++ [I.recd.base.tmark]).Pairwise (fun i j => i + L.block.g < j) := by
  obtain ⟨⟨hi, hsp⟩, _⟩ := (P21.Occurrence.placed_mem L p x w).mp hpl
  let a := P21.Path.replayAt L p x (permanents x.P w) idx
  have ha : a ∈ P3.layer L p x w (rounds L p x (permanents x.P w)) := P21.Slice.final_mem hi
  have hinv := (P3.layer_valid p x L w hr hg ha).1
  refine ⟨?_, pivot_spacing hsp hnw hinv⟩
  obtain ⟨u, _, hw, _, _, hps, ht⟩ := P12.split_marks hsp List.mem_cons_self hnw
  obtain ⟨_, l, r, hs⟩ := P21.split_segment hsp List.mem_cons_self hnw
  rw [hw] at hs
  rw [hps, ht, ← List.map_singleton, ← List.map_append]
  intro n hn
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hn
  have hm : Item.wd v ∈ a.work := by
    rw [show a.work = _ from hs]
    exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem hv))
  have hinside := pivot_inside (L := L) (a := a) (x := x) hinv hm
  refine ⟨(hinv.pos v (SC.Phi.mem_words hm)).1.trans hinside.1, ?_⟩
  obtain ⟨lo, hi, att, he⟩ := hinv.last
  obtain ⟨xs, hlast⟩ := List.getLast?_eq_some_iff.mp he
  have hq : Item.ob lo hi att ∈ a.work := by rw [hlast]; simp
  have hb := (hinv.lohi _ hq).trans (P21.Gap.bounded hr hg ha _ hq)
  have hp := P3.separated hinv.gap hinv.lohi
  rw [hlast] at hm hp
  rcases List.mem_append.mp hm with hm | hm
  · have hlt := (List.pairwise_append.mp hp).2.2 _ hm _ List.mem_cons_self
    exact lt_of_le_of_lt (Nat.add_le_add_right hinside.2 _) (hlt.trans_le hb)
  · simp at hm

theorem unique_of_placed_tslot_tags {idx : P21.Path.Index d x.t}
    (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    {I₁ I₂ : Part d x.t}
    (hpl₁ : (idx, [I₁]) ∈ P21.Occurrence.placed L p x w)
    (hpl₂ : (idx, [I₂]) ∈ P21.Occurrence.placed L p x w)
    (hopt₁ : isOptPart L p x I₁) (hopt₂ : isOptPart L p x I₂)
    (hns₁ : NoShort I₁) (hns₂ : NoShort I₂)
    (hs : I₁.recd.base.tslot = I₂.recd.base.tslot)
    (ht : tags I₁ = tags I₂) : I₁ = I₂ := by
  obtain ⟨B₁, u₁, hh₁, ht₁, hw₁⟩ := placed_history hr hg hpl₁ (by rw [hopt₁.1]; decide)
  obtain ⟨B₂, u₂, hh₂, ht₂, hw₂⟩ := placed_history hr hg hpl₂ (by rw [hopt₂.1]; decide)
  have he := hw₁.symm.trans hw₂
  have heq : B₁ = B₂ := by
    cases B₁; cases B₂
    simp only [D4.Block.mk.injEq]
    exact ⟨List.append_inj_left' he rfl, ht₁.trans
      ((congrArg Item.wd (List.cons.inj (List.append_inj_right' he rfl)).1).trans ht₂.symm)⟩
  have hd₁ := (((P21.Occurrence.placed_mem L p x w).mp hpl₁).2.resolve_left (by simp)).1
  have hd₂ := (((P21.Occurrence.placed_mem L p x w).mp hpl₂).2.resolve_left (by simp)).1
  exact unique_of_hist_tslot_tags hd₁ hd₂ hopt₁ hopt₂ hns₁ hns₂
    (by rw [hh₁, hh₂, heq]) hs ht

end Geometry

section Components

variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d)
    (w : Word d x.t)
local notation "L₀" => (plan hd Q ε h)

theorem u4E_structure (hr : 1 ≤ p.R) {γ : CutOptComp hd Q ε h p x w}
    (hγ : γ ∈ u4EOptComps hd Q ε h p x w) :
    ∃ I front qb, γ.1.1.2 = [I] ∧ isOptPart L₀ p x I ∧ NoShort I ∧
      Rows L₀ p x w I front qb ∧
      (∀ n ∈ I.recd.base.strPiv ++ [I.recd.base.tmark], 0 < n ∧ n + (L₀).block.g < x.t) ∧
      (I.recd.base.strPiv ++ [I.recd.base.tmark]).Pairwise (fun i j => i + (L₀).block.g < j) ∧
      ∃ q ∈ front, ∃ g r, q.1.term = .u4E g r ∧ (L₀).block.g < g ∧
        ∃ hi : q.1.pos < x.t,
          let s := slotL (letterAt w ⟨q.1.pos, hi⟩)
          (q.1.pos, q.1.pos + g) ∈ spans I ∧ q.1.pos + g ≤ I.recd.base.tmark ∧
          D5.stopGap I.recd.base q.1.pos = g ∧ r < D4.depth x w q.1.pos s ∧
          q = D4.annotate q.1.pos none { D4.vacant q.1.pos s .stop with term := .u4E g r } := by
  classical
  obtain ⟨_, hlen, hu⟩ := mem_filter.mp hγ
  obtain ⟨I, hI⟩ := List.length_eq_one_iff.mp hlen
  obtain ⟨hopt, hdec, _⟩ := single_cutOptComp_decorate_valid hd Q ε h p x w γ hI
  obtain ⟨hns, q, hq, g, r, ht⟩ := hu I (hI ▸ List.mem_cons_self)
  obtain ⟨front, qb, hrows⟩ := rows_of_decorate hdec hopt hns
  have hg : 2 ≤ (L₀).block.g := le_trans (by decide : 2 ≤ 6) (le_max_left _ _)
  have hpl : (γ.1.1.1, [I]) ∈ P21.Occurrence.placed L₀ p x w := by rw [← hI]; exact γ.1.2
  obtain ⟨hwindow, hs⟩ := placed_window hr hg hpl (by rw [hopt.1]; decide)
  have hpw : (I.recd.base.strPiv ++ [I.recd.base.tmark]).Pairwise (· < ·) :=
    hs.imp fun {_ _} hij => lt_of_le_of_lt (Nat.le_add_right ..) hij
  obtain ⟨hf, hiq, hij, _, hm, hgap, hrange, he⟩ := hrows.u4E hpw hq ht
  have hsg := span_spacing (x := x) (L := L₀) (I := I) hs hij
  have hg' : (L₀).block.g < g := Nat.lt_of_add_lt_add_left hsg
  exact ⟨I, front, qb, hI, hopt, hns, hrows, hwindow, hs, q, hf, g, r, ht, hg', hiq,
    hij, hm, hgap, hrange, he⟩

theorem u4E_unique (hr : 1 ≤ p.R)
    {γ δ : CutOptComp hd Q ε h p x w} {I J : Part d x.t}
    (hγ : γ ∈ u4EOptComps hd Q ε h p x w) (hδ : δ ∈ u4EOptComps hd Q ε h p x w)
    (hI : γ.1.1.2 = [I]) (hJ : δ.1.1.2 = [J])
    (hi : γ.1.1.1 = δ.1.1.1) (hs : I.recd.base.tslot = J.recd.base.tslot)
    (ht : tags I = tags J) : γ = δ := by
  classical
  have hg : 2 ≤ (L₀).block.g := le_trans (by decide : 2 ≤ 6) (le_max_left _ _)
  have hpl : (δ.1.1.1, [I]) ∈ P21.Occurrence.placed L₀ p x w := by rw [← hi, ← hI]; exact γ.1.2
  have hpl' : (δ.1.1.1, [J]) ∈ P21.Occurrence.placed L₀ p x w := by rw [← hJ]; exact δ.1.2
  have he := unique_of_placed_tslot_tags hr hg hpl hpl'
    (γ.2.1 I (hI ▸ List.mem_cons_self)) (δ.2.1 J (hJ ▸ List.mem_cons_self))
    (((mem_filter.mp hγ).2.2 I (hI ▸ List.mem_cons_self)).1)
    (((mem_filter.mp hδ).2.2 J (hJ ▸ List.mem_cons_self)).1) hs ht
  exact Subtype.ext (Subtype.ext (Prod.ext hi (by rw [hI, hJ, he])))

end Components

end CritFPTAS.CA1V2J.P16.P16K3.LinkForm
end
