import CritFPTAS.CA1V2_P7K_S4_I

/-!
# CA-1 v2, P7K, Step 4 (piece 4a, shape). Demand rows of pre-placements

Every demand row of a valid pre-placement is, up to its term, B22 face and annotation, a
physical or auxiliary output of `D4.outputs` (CA1V2_D4.lean:283): its main leg is an arm of a
slot, its site is the last vertex of that arm, and an auxiliary row reads a dart incident to
the site. In particular every demand row has a tag (`demandTagged`).
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P7K.S4
open Finset AH ReadoutAsm CA2 SC.Phi SC.Words
open ConcreteC (vEnc vDec)

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

variable {d m : ℕ}

section Shape
variable (L : Plan d) (p : Par) (x : Instc d) (w : Word d x.t)

/-- The data of a short output row (CA1V2_D4.lean:283). -/
def OutShape (r : RowD) : Prop :=
  ∃ (i : ℕ) (s : Fin d), ∃ path ∈ D4.arms x w i s false,
    r.site = some (vEnc (path.getLast?.getD x.P.root)) ∧ r.legs = [path.map vEnc] ∧
    (r.ch = .aux → ∃ q ∈ SC.Cover.incTags x.P.GS (path.getLast?.getD x.P.root),
      r.phase = some (D4.dart q))

/-- Two rows with the same channel, site, phase and legs. -/
def Same (r r' : RowD) : Prop :=
  r.ch = r'.ch ∧ r.site = r'.site ∧ r.phase = r'.phase ∧ r.legs = r'.legs

theorem outShape_of_same {r r' : RowD} (h : Same r r') (hr : OutShape x w r') :
    OutShape x w r := by
  obtain ⟨hc, hs, hp, hl⟩ := h
  obtain ⟨i, s, path, hpath, h1, h2, h3⟩ := hr
  refine ⟨i, s, path, hpath, hs ▸ h1, hl ▸ h2, fun ha => ?_⟩
  obtain ⟨q, hq, hq'⟩ := h3 (hc ▸ ha)
  exact ⟨q, hq, hp ▸ hq'⟩

theorem outputs_shape {i : ℕ} {s : Fin d} {l : RowD} (hl : l ∈ D4.outputs x w i s)
    (hd : D4.demand l = true) : OutShape x w l := by
  unfold D4.outputs at hl
  obtain ⟨path, hpath, hl⟩ := List.mem_flatMap.mp hl
  rcases List.mem_cons.mp hl with rfl | hl
  · exact ⟨i, s, path, hpath, rfl, rfl, fun h => by simp [D4.vacant] at h⟩
  · obtain ⟨q, hq, hl⟩ := List.mem_flatMap.mp hl
    rcases List.mem_cons.mp hl with rfl | hl
    · exact ⟨i, s, path, hpath, rfl, rfl, fun _ => ⟨q, Finset.mem_toList.mp hq, rfl⟩⟩
    · obtain ⟨⟨e, test⟩, -, hl⟩ := List.mem_filterMap.mp hl
      simp only at hl
      split_ifs at hl with hqe
      obtain rfl := Option.some.inj hl
      simp [D4.demand] at hd

theorem terms_same {s : Fin d} {dir : Bool} {gap : ℕ} {raw t : RowD}
    (ht : t ∈ D4.terms L x w s dir gap raw) : Same t raw := by
  have key : ∀ t ∈ D4.terms L x w s dir gap raw,
      t.ch = raw.ch ∧ t.site = raw.site ∧ t.phase = raw.phase ∧ t.legs = raw.legs := by
    unfold D4.terms
    cases hc : raw.ch <;> cases dir <;> simp [hc] <;> aesop
  exact key t ht

theorem alternatives_same {N : ℕ} {dir : Bool} {r a : RowD} (ha : a ∈ D4.alternatives N dir r) :
    Same a r := by
  unfold D4.alternatives at ha
  rcases List.mem_cons.mp ha with rfl | ha
  · exact ⟨rfl, rfl, rfl, rfl⟩
  · split at ha
    · obtain ⟨h, -, ha⟩ := List.mem_flatMap.mp ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact ⟨rfl, rfl, rfl, rfl⟩
      · rcases List.mem_singleton.mp ha with rfl
        exact ⟨rfl, rfl, rfl, rfl⟩
    · simp at ha

theorem atSlot_shape {wd i : ℕ} {name : Option (TieName d)} {s : Fin d} {q : D4.Inc d}
    (hq : q ∈ D4.atSlot L x w wd i name s) (hd : D4.demand q.1 = true) : OutShape x w q.1 := by
  unfold D4.atSlot at hq
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hq
  obtain ⟨a, ha, ht⟩ := List.mem_flatMap.mp ht
  obtain ⟨l, hl, ha⟩ := List.mem_flatMap.mp ha
  have h1 := terms_same L x w ht
  have h2 := alternatives_same ha
  have hsame : Same t l :=
    ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, h1.2.2.1.trans h2.2.2.1, h1.2.2.2.trans h2.2.2.2⟩
  change D4.demand t = true at hd
  have hdl : D4.demand l = true := by
    unfold D4.demand at hd ⊢
    rw [← hsame.1]
    exact hd
  rcases List.mem_cons.mp hl with rfl | hl
  · simp [D4.demand, D4.vacant] at hdl
  · exact outShape_of_same x w hsame (outputs_shape x w hl hdl)

theorem sideMenu_shape {h : Replay d x.t} {u : WWord d} {role : Role} {a : Side d}
    {q : D4.Inc d} (hq : q ∈ D4.sideMenu L x w h u role a) (hd : D4.demand q.1 = true) :
    OutShape x w q.1 := by
  unfold D4.sideMenu at hq
  split at hq
  · obtain ⟨l, -, hq⟩ := List.mem_flatMap.mp hq
    exact atSlot_shape L x w hq hd
  · simp at hq

theorem terminalRows_shape {h : Replay d x.t} {s : Fin d} {back : List (D4.Inc d)}
    (hb : back ∈ D4.terminalRows L x w h s) {q : D4.Inc d} (hq : q ∈ back)
    (hd : D4.demand q.1 = true) : OutShape x w q.1 := by
  unfold D4.terminalRows at hb
  split at hb
  · simp only [List.mem_singleton] at hb
    subst hb
    simp at hq
  · split at hb
    · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hb
      rcases List.mem_singleton.mp hq with rfl
      exact atSlot_shape L x w hr hd
    · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hb
      rcases List.mem_singleton.mp hq with rfl
      exact sideMenu_shape L x w hr hd
    · obtain ⟨r, hr, hb⟩ := List.mem_flatMap.mp hb
      obtain ⟨q', hq', hb⟩ := List.mem_filterMap.mp hb
      split at hb
      · cases hb
        rcases List.mem_cons.mp hq with rfl | hq
        · exact sideMenu_shape L x w hr hd
        · rcases List.mem_singleton.mp hq with rfl
          exact sideMenu_shape L x w hq' hd
      · cases hb
    · simp at hb

theorem stopped_not_demand {ij : D4.Span} {q : D4.Inc d} (hq : q ∈ D4.stopped L x w ij) :
    D4.demand q.1 = false := by
  unfold D4.stopped at hq
  dsimp only at hq
  split at hq
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hq
    have h1 := terms_same L x w ht
    change D4.demand t = false
    unfold D4.demand
    rw [h1.1]
    simp [D4.vacant]
  · simp at hq

theorem mem_product {α : Type} : ∀ {ls : List (List α)} {xs : List α}, xs ∈ D4.product ls →
    ∀ a ∈ xs, ∃ l ∈ ls, a ∈ l
  | [], xs, hx, a, ha => by
    simp only [D4.product, List.mem_singleton] at hx
    subst hx
    simp at ha
  | l :: ls, xs, hx, a, ha => by
    simp only [D4.product] at hx
    obtain ⟨u, hu, hx⟩ := List.mem_flatMap.mp hx
    obtain ⟨ys, hys, rfl⟩ := List.mem_map.mp hx
    rcases List.mem_cons.mp ha with rfl | ha
    · exact ⟨l, List.mem_cons_self .., hu⟩
    · obtain ⟨l', hl', ha'⟩ := mem_product hys a ha
      exact ⟨l', List.mem_cons_of_mem _ hl', ha'⟩

theorem rows_project (I : IRec d) (rs : List (D4.Inc d)) :
    D4.rows (D4.project I rs) = rs := by
  unfold D4.rows D4.project
  simp only
  induction rs with
  | nil => rfl
  | cons a rs ih => simp [ih]

theorem frames_shape {h : Replay d x.t} {F : D4.Frame d x.t} (hF : F ∈ D4.frames L p x w h)
    {q : D4.Inc d} (hq : q ∈ D4.rows F.recd) (hd : D4.demand q.1 = true) : OutShape x w q.1 := by
  unfold D4.frames at hF
  obtain ⟨s, -, hF⟩ := List.mem_flatMap.mp hF
  obtain ⟨front, hfront, hF⟩ := List.mem_flatMap.mp hF
  obtain ⟨back, hback, rfl⟩ := List.mem_map.mp hF
  rw [rows_project] at hq
  rcases List.mem_append.mp hq with hq | hq
  · obtain ⟨l, hl, hql⟩ := mem_product hfront q hq
    unfold D4.stopMenus at hl
    obtain ⟨ij, -, rfl⟩ := List.mem_map.mp hl
    rw [stopped_not_demand L x w hql] at hd
    cases hd
  · exact terminalRows_shape L x w hback hq hd

theorem matchInput_ch {q0 y r : D4.Inc d} (h : D4.matchInput q0 y = some r) :
    r.1.ch = q0.1.ch := by
  simp only [D4.matchInput, bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at h
  obtain ⟨_, _, _, _, _, _, rfl⟩ := h
  rfl

theorem arrowsPre_demand {rs : List (D4.Inc d)} {q0 q : D4.Inc d} (hq : q ∈ arrowsPre rs q0)
    (hd : D4.demand q.1 = true) : q = q0 := by
  unfold arrowsPre at hq
  split at hq
  · rename_i hm
    obtain ⟨y, -, hy⟩ := List.mem_filterMap.mp hq
    have hc := matchInput_ch hy
    simp [D4.demand, hc, hm] at hd
  · exact List.mem_singleton.mp hq

theorem rows_emit (ms : List (D4.Inc d)) (F : D4.Frame d x.t) :
    D4.rows (D4.emit L x w ms F).recd = D4.rows F.recd := rfl

theorem decoratePre_shape {hs : List (Replay d x.t)} {e : List (Part d x.t)}
    (he : e ∈ decoratePre L p x w hs) {I : Part d x.t} (hI : I ∈ e) {q : D4.Inc d}
    (hq : q ∈ D4.rows I.recd) (hd : D4.demand q.1 = true) : OutShape x w q.1 := by
  classical
  unfold decoratePre at he
  obtain ⟨fs, hfs, he⟩ := List.mem_flatMap.mp he
  obtain ⟨wired, hwired, he⟩ := List.mem_filterMap.mp he
  dsimp only at he
  split at he
  · cases he
    obtain ⟨F', hF', rfl⟩ := List.mem_map.mp hI
    rw [rows_emit] at hq
    obtain ⟨l, hl, hF'l⟩ := mem_product hwired F' hF'
    obtain ⟨F, hF, rfl⟩ := List.mem_map.mp hl
    unfold wirePre at hF'l
    obtain ⟨qs, hqs, rfl⟩ := List.mem_map.mp hF'l
    rw [rows_project] at hq
    obtain ⟨l', hl', hql'⟩ := mem_product hqs q hq
    obtain ⟨q0, hq0, rfl⟩ := List.mem_map.mp hl'
    have := arrowsPre_demand hql' hd
    subst this
    obtain ⟨lF, hlF, hFl⟩ := mem_product hfs F hF
    obtain ⟨hh, -, rfl⟩ := List.mem_map.mp hlF
    exact frames_shape L p x w hFl hq0 hd
  · cases he

theorem pre_mem {hs : List (Replay d x.t)} {e : List (Part d x.t)} (he : e ∈ pre L p x w hs) :
    e ∈ decoratePre L p x w hs := by
  classical
  unfold pre at he
  exact (List.mem_filter.mp (List.mem_filter.mp (List.mem_dedup.mp he)).1).1

/-- **Shape of the demand rows of a pre-placement.** -/
theorem pre_shape {hs : List (Replay d x.t)} {e : List (Part d x.t)}
    (he : e ∈ pre L p x w hs) {I : Part d x.t} (hI : I ∈ e) {q : D4.Inc d}
    (hq : q ∈ D4.rows I.recd) (hd : D4.demand q.1 = true) : OutShape x w q.1 :=
  decoratePre_shape L p x w (pre_mem L p x w he) hI hq hd

theorem tagged_of_shape {r : RowD} (hd : D4.demand r = true) (hr : OutShape x w r) :
    (D4.tagOf x r).isSome := by
  obtain ⟨i, s, path, -, hsite, -, hph⟩ := hr
  unfold D4.demand at hd
  unfold D4.tagOf
  rcases of_decide_eq_true hd with hc | hc
  · rw [hc, hsite]
    rfl
  · obtain ⟨q, -, hq⟩ := hph hc
    rw [hc, hq]
    rfl

end Shape

section Piece
variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d)

/-- **4a (shape) proved.** -/
theorem demandTagged : DemandTagged hd Q ε h p x := by
  intro _ w _ e he I hI q hq hdq
  obtain ⟨r, -, bs, -, hpre⟩ := he
  exact tagged_of_shape x w hdq (pre_shape _ p x w hpre hI hq hdq)

end Piece

end CritFPTAS.CA1V2J.P7K.S4
end
