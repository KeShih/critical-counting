import CritFPTAS.CA1V2_P7K_S1_1b_Remote
import CritFPTAS.CA1V2_P7K_S3w_Struct

/-!
# CA-1 v2, P7K, Step 1, piece 1b: the shape of the rows of a placement (S-geo)

cover.md:56 ("The later nonempty prefix cannot start on its predecessor edge … This is immediate on
an ordinary side or a nonsuccessor"); the label menus of CA1V2_D4.lean:262–300.

* `LegShape`, `label_shape`, `atSlot_shape`: every leg of a row label is an arm of its slot (it
  starts at the pivot and continues to the slot root), a row with an input/output pair is a matrix
  row, and a remote test edge is off the stars of the heat-bath site.
* `leg_second_ne`: the second vertex of a leg is not the predecessor of the issuer.
* `natural_departure`, `successor_of_natural`: a leg with a natural step issues on the departure
  slot, so its row is on the successor slot; `sideSlot_ne`: a named row is on a side slot.
* `frame_row_shape`, `frame_tmark_le`: frame rows are legless stop rows or rows of `D4.atSlot`,
  and the terminal mark is at or before every terminal row (residual blocks, `S3w.BlockOK`).

Reused: `S1.mem_atSlot`, `S1.atSlot_row`, `S1.er_fields`, `S3w.frame_shape`, `S3w.front_facts`,
`S3w.back_facts`, `S3w.terms_form`, `S3w.restrict_terminal`, `SCStatic.Tr.bareRun_wpre_isSome`;
the proof of `slots_next` follows the private `CA1V2J.P15.next` (CA1V2_P15_Window.lean:440, not in
the root).
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P7K.S1.Geo
open Finset AH ReadoutAsm CA2 SC.Phi SC.Words

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

section Labels
variable {d : ℕ} (x : Instc d) (w : Word d x.t)

theorem routes_prefix (pin : Bool) : ∀ (n : ℕ) (pre : List x.V) (z : x.V) (path : List x.V),
    path ∈ D4.routes x pin n pre z → (pre ++ [z]) <+: path
  | 0, pre, z, path, h => by
      simp only [D4.routes, List.mem_singleton] at h; subst h; exact List.prefix_rfl
  | n + 1, pre, z, path, h => by
      simp only [D4.routes, List.mem_cons, List.mem_flatMap] at h
      rcases h with rfl | ⟨y, -, hy⟩
      · exact List.prefix_rfl
      · split_ifs at hy with h1 h2
        · rcases List.mem_singleton.mp hy with rfl; exact List.prefix_append _ _
        · simp at hy
        · exact (List.prefix_append _ _).trans (routes_prefix pin n _ y path hy)

theorem arms_shape {i : ℕ} {s : Fin d} {pin : Bool} {path : List x.V}
    (h : path ∈ D4.arms x w i s pin) :
    ∃ y, D4.slotRoot x w i s = some y ∧ ∃ rest, path = SCB25.bareVtx x.P w i :: y :: rest := by
  unfold D4.arms at h
  cases hr : D4.slotRoot x w i s with
  | none => rw [hr] at h; simp at h
  | some y =>
    rw [hr] at h
    obtain ⟨rest, rfl⟩ := routes_prefix x pin _ _ _ _ h
    exact ⟨y, rfl, rest, rfl⟩

/-- The leg data of a row label: every leg is an arm of the slot, a matrix row has its
input/output pair, and a remote test is off the stars of the heat-bath site. -/
structure LegShape (i : ℕ) (s : Fin d) (r : RowD) : Prop where
  legs : ∀ leg ∈ r.legs, ∃ pin, ∃ path ∈ D4.arms x w i s pin, leg = path.map ConcreteC.vEnc
  mat : r.matIO.isSome → r.ch = .mat
  remote : ∀ test, r.legs[1]? = some test → ∀ zs : x.V,
    (D4.mainLeg r).getLast? = some (ConcreteC.vEnc zs) →
      D4.undart x (r.matIO.getD (0, 0)).2 ∉ SC.Cover.incTags x.P.GS zs

theorem LegShape.of_eq {i : ℕ} {s : Fin d} {r r' : RowD} (h : LegShape x w i s r)
    (h1 : r'.legs = r.legs) (h2 : r'.matIO = r.matIO) (h3 : r'.ch = r.ch) :
    LegShape x w i s r' := by
  have hm : D4.mainLeg r' = D4.mainLeg r := by unfold D4.mainLeg; rw [h1]
  refine ⟨fun leg hl => h.legs leg (h1 ▸ hl), fun hs => h3.trans (h.mat (h2 ▸ hs)),
    fun test ht zs hz => ?_⟩
  rw [h2]
  exact h.remote test (h1 ▸ ht) zs (hm ▸ hz)

theorem vEnc_inj {a b : x.V} (h : ConcreteC.vEnc a = ConcreteC.vEnc b) : a = b := by
  have := congrArg (ConcreteC.vDec x.P) h
  rwa [ConcreteC.vDec_vEnc, ConcreteC.vDec_vEnc] at this

theorem undart_dart (e : D4.Dart x.V) : D4.undart x (D4.dart e) = e := by
  obtain ⟨a, b⟩ := e
  simp only [D4.undart, D4.dart, Nat.unpair_pair, ConcreteC.vDec_vEnc]

theorem label_shape {i : ℕ} {s : Fin d} {ℓ : RowD}
    (h : ℓ ∈ D4.vacant i s .fore :: D4.outputs x w i s) : LegShape x w i s ℓ := by
  rcases List.mem_cons.mp h with rfl | h
  · exact ⟨fun _ hl => by simp [D4.vacant] at hl, fun hs => by simp [D4.vacant] at hs,
      fun _ ht => by simp [D4.vacant] at ht⟩
  unfold D4.outputs at h
  obtain ⟨path, hpath, ha⟩ := List.mem_flatMap.mp h
  dsimp only at ha
  rcases List.mem_cons.mp ha with rfl | ha
  · refine ⟨fun leg hl => ?_, fun hs => by simp [D4.vacant] at hs, fun _ ht => by simp at ht⟩
    simp only [List.mem_singleton] at hl
    exact ⟨false, path, hpath, hl⟩
  obtain ⟨qq, -, hq⟩ := List.mem_flatMap.mp ha
  rcases List.mem_cons.mp hq with rfl | hq
  · refine ⟨fun leg hl => ?_, fun hs => by simp [D4.vacant] at hs, fun _ ht => by simp at ht⟩
    simp only [List.mem_singleton] at hl
    exact ⟨false, path, hpath, hl⟩
  obtain ⟨⟨e, test⟩, he, hm⟩ := List.mem_filterMap.mp hq
  dsimp only at hm
  split at hm
  · cases hm
  cases hm
  unfold D4.inputs at he
  rcases List.mem_append.mp he with he | he
  · obtain ⟨e', -, he'⟩ := List.mem_map.mp he
    cases he'
    refine ⟨fun leg hl => ?_, fun _ => rfl, fun _ ht => by simp at ht⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    exact ⟨false, path, hpath, hl⟩
  · obtain ⟨tp, htp, hte⟩ := List.mem_filterMap.mp he
    split at hte
    · rename_i v a rest hrev
      split at hte
      · cases hte
      · rename_i hnear
        cases hte
        refine ⟨fun leg hl => ?_, fun _ => rfl, fun test' ht zs hz => ?_⟩
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
          rcases hl with rfl | rfl
          · exact ⟨false, path, hpath, rfl⟩
          · exact ⟨true, tp, htp, rfl⟩
        · simp only [D4.mainLeg, List.head?_cons, Option.getD_some, List.getLast?_map] at hz
          have hz' : path.getLast?.getD x.P.root = zs := by
            cases hp : path.getLast? with
            | none => rw [hp] at hz; cases hz
            | some y =>
              rw [hp] at hz
              exact vEnc_inj x (Option.some.inj hz)
          simp only [Option.getD_some]
          rw [undart_dart, ← hz']
          exact hnear
    · cases hte

theorem atSlot_shape {L : Plan d} {wd i : ℕ} {name : Option (TieName d)} {s : Fin d}
    {u : D4.Inc d} (h : u ∈ D4.atSlot L x w wd i name s) :
    LegShape x w i s u.1 ∧ u.1.pos = i ∧ u.1.slot = some s.val ∧ u.2.nm = name := by
  obtain ⟨ℓ, hℓ, t, ht, rfl⟩ := mem_atSlot h
  have hrow := atSlot_row h
  obtain ⟨v, hv, htv⟩ := List.mem_flatMap.mp ht
  obtain ⟨a, rfl, -⟩ := mem_alternatives hv
  have he : er t = er ℓ := by rw [er_of_mem_terms htv]; exact er_alt ℓ a
  obtain ⟨-, hch, -, -, -, hmat, hlegs, -, -⟩ := er_fields he
  exact ⟨(label_shape x w hℓ).of_eq x w hlegs hmat hch, hrow.2.1, hrow.1, hrow.2.2.1⟩

end Labels

section Path
variable {d : ℕ} (x : Instc d) (w : Word d x.t)

/-- The departure slot of the live path maps the pivot to the next backbone vertex. -/
theorem slots_next (hw : (x.P.bareRun w).isSome) (j : ℕ) (hj : j < x.t) :
    x.P.slots (D6.vertex x w j) (D6.previous x w j)
      (AH.N.RD8S.slotL (letterAt w ⟨j, hj⟩)) = some (D6.vertex x w (j + 1)) := by
  have hp : (x.P.bareRun (SCB25.wordPref w (j+1) hj)).isSome :=
    SCStatic.Tr.bareRun_wpre_isSome x.P w hw (j+1) hj
  obtain ⟨bs,hb⟩ := Option.isSome_iff_exists.mp hp
  have he := hb
  rw [SCB25.wordPref_succ, x.P.bareRun_ext] at he
  obtain ⟨bs₀,hb₀,hs⟩ := Option.bind_eq_some_iff.mp he
  obtain ⟨v,hv,_,_,rfl⟩ := x.P.bdc_step hs
  have hpred : D6.previous x w j = bs₀.pred := by
    cases j with
    | zero =>
      rw [SCB25.wordPref_zero] at hb₀
      cases hb₀
      rfl
    | succ j =>
      rw [SCB25.wordPref_succ, x.P.bareRun_ext] at hb₀
      obtain ⟨bs₁,hb₁,hs₁⟩ := Option.bind_eq_some_iff.mp hb₀
      obtain ⟨_,_,_,_,rfl⟩ := x.P.bdc_step hs₁
      rw [D6.previous,if_neg (Nat.succ_ne_zero j)]
      change some (D6.vertex x w j) = some bs₁.cur
      rw [D6.vertex,SCB25.bareVtx,dif_pos (by omega),hb₁]
  rw [hpred]
  simp only [D6.vertex,SCB25.bareVtx,dif_pos hj.le,dif_pos (show j+1 ≤ x.t from hj),hb₀,hb]
  exact hv

end Path

section Legs
variable {d : ℕ} (x : Instc d) (w : Word d x.t)

theorem leg_shape {i : ℕ} {s : Fin d} {r : RowD} (hr : LegShape x w i s r) {leg : List ℕ}
    (hl : leg ∈ r.legs) : ∃ y, D4.slotRoot x w i s = some y ∧ ∃ rest : List x.V,
      leg = (SCB25.bareVtx x.P w i :: y :: rest).map ConcreteC.vEnc := by
  obtain ⟨pin, path, hp, rfl⟩ := hr.legs leg hl
  obtain ⟨y, hy, rest, rfl⟩ := arms_shape x w hp
  exact ⟨y, hy, rest, rfl⟩

theorem slotRoot_slots {i : ℕ} {s : Fin d} {y : x.V} (hy : D4.slotRoot x w i s = some y) :
    x.P.slots (SCB25.bareVtx x.P w i)
      (if i = 0 then none else some (SCB25.bareVtx x.P w (i - 1))) s = some y := by
  unfold D4.slotRoot at hy
  obtain ⟨z, hz, h⟩ := Option.bind_eq_some_iff.mp hy
  split at h
  · cases h; exact hz
  · cases h

/-- **The second vertex of a leg is never the predecessor of its issuer** (slot roots are not the
incoming pivot). -/
theorem leg_second_ne {i : ℕ} {s : Fin d} {r : RowD} (hr : LegShape x w i s r) {leg : List ℕ}
    (hl : leg ∈ r.legs) :
    leg[1]? ≠ some (ConcreteC.vEnc (SCB25.bareVtx x.P w (i - 1))) := by
  obtain ⟨y, hy, rest, rfl⟩ := leg_shape x w hr hl
  have hs := slotRoot_slots x w hy
  have hadj := x.P.slot_adj _ _ _ _ hs
  simp only [List.map_cons, List.getElem?_cons_succ, List.getElem?_cons_zero, ne_eq,
    Option.some.injEq]
  intro he
  have hyv := vEnc_inj x he
  by_cases hi : i = 0
  · subst hi
    simp only [Nat.zero_sub] at hyv
    exact x.P.G.loopless.irrefl _ (hyv ▸ hadj.1)
  · rw [if_neg hi] at hadj
    exact hadj.2 (by rw [hyv])

/-- **A leg with a natural step issues on the departure slot.** -/
theorem natural_departure (hw : x.P.live w) {i : ℕ} {s : Fin d} {r : RowD}
    (hr : LegShape x w i s r) {leg : List ℕ} (hl : leg ∈ r.legs) (hn : D4.natural x w i leg ≠ 0) :
    ∃ hi : i < x.t, s = AH.N.RD8S.slotL (letterAt w ⟨i, hi⟩) := by
  obtain ⟨y, hy, rest, rfl⟩ := leg_shape x w hr hl
  rw [CA1V2J.P7K.S1.Cut.natural_map_vEnc] at hn
  simp only [SC.Phi.Filter.natRun] at hn
  split_ifs at hn with hc
  · obtain ⟨hyv, hit⟩ := hc
    have hi : i < x.t := by omega
    refine ⟨hi, ?_⟩
    have hb := (SC.KID.bare_path_simple x.P w).1 hw
    have h1 := slotRoot_slots x w hy
    have h2 := slots_next x w hb i hi
    have hprev : D6.previous x w i = (if i = 0 then none else some (SCB25.bareVtx x.P w (i - 1))) := rfl
    rw [hprev] at h2
    rw [hyv] at h1
    exact x.P.slot_inj _ _ _ _ _ h1 h2
  · exact absurd rfl hn

/-- A row with a natural leg is on the successor slot. -/
theorem successor_of_natural (hw : x.P.live w) {s : Fin d} {r : RowD}
    (hr : LegShape x w r.pos s r) (hsl : r.slot = some s.val) {leg : List ℕ} (hl : leg ∈ r.legs)
    (hn : D4.natural x w r.pos leg ≠ 0) : D8.successor x w r = true := by
  obtain ⟨hi, hs⟩ := natural_departure x w hw hr hl hn
  unfold D8.successor
  rw [decide_eq_true_eq, hsl]
  unfold AH.slotChron
  rw [dif_pos hi, hs]
  rfl

theorem sideSlot_ne : ∀ {n : ℕ} (J : Fin n) (l : Fin (n - 1)), D2.sideSlot J l ≠ J
  | 0, J, _ => J.elim0
  | _ + 1, J, l => Fin.succAbove_ne J l

end Legs

section Frames
variable {d : ℕ} {L : Plan d} {p : Par} (x : Instc d) (w : Word d x.t)

/-- Every terminal row of a frame comes from `D4.atSlot`; a named row is on a side slot. -/
theorem back_shape {h : Replay d x.t} {s : Fin d} {back : List (D4.Inc d)}
    (hb : back ∈ D4.terminalRows L x w h s) :
    ∀ u ∈ back, ∃ wd name s', u ∈ D4.atSlot L x w wd u.1.pos name s' ∧
      (name.isSome → ∀ hi : u.1.pos < x.t, s' ≠ AH.N.RD8S.slotL (letterAt w ⟨u.1.pos, hi⟩)) := by
  have side : ∀ (u : WWord d) (role : Role) (a : Side d) (v : D4.Inc d),
      v ∈ D4.sideMenu L x w h u role a → ∃ wd name s', v ∈ D4.atSlot L x w wd v.1.pos name s' ∧
        (name.isSome → ∀ hi : v.1.pos < x.t,
          s' ≠ AH.N.RD8S.slotL (letterAt w ⟨v.1.pos, hi⟩)) := by
    intro u role a v hv
    unfold D4.sideMenu at hv
    split at hv
    · rename_i hi
      obtain ⟨l, -, hv⟩ := List.mem_flatMap.mp hv
      have hpos := (atSlot_row hv).2.1
      rw [hpos]
      refine ⟨_, _, _, hv, fun _ hi' => ?_⟩
      exact sideSlot_ne _ _
    · simp at hv
  unfold D4.terminalRows at hb
  split at hb
  · simp at hb; subst hb; simp
  · rename_i u _
    split at hb
    · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hb
      intro v hv
      rcases List.mem_singleton.mp hv with rfl
      have hpos := (atSlot_row hr).2.1
      rw [hpos]
      exact ⟨_, _, _, hr, fun h => by simp at h⟩
    · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hb
      intro v hv; rcases List.mem_singleton.mp hv with rfl; exact side _ _ _ _ hr
    · obtain ⟨r, hr, hb⟩ := List.mem_flatMap.mp hb
      obtain ⟨q, hq, hb⟩ := List.mem_filterMap.mp hb
      split at hb
      · cases hb
        intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl
        · exact side _ _ _ _ hr
        · exact side _ _ _ _ hq
      · simp at hb
    · simp at hb

theorem stopped_legs {ij : D2.Span} {q : D4.Inc d} (h : q ∈ D4.stopped L x w ij) :
    q.1.legs = [] ∧ q.1.matIO = none := by
  unfold D4.stopped at h
  dsimp only at h
  split at h
  · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp h
    obtain ⟨tm, rh, qr, rfl⟩ := CA1V2J.P7K.S3w.terms_form hr
    exact ⟨rfl, rfl⟩
  · simp at h

/-- **The shape of a frame row**: a stop row without legs, or a row of `D4.atSlot` (a named row on
a side slot). -/
theorem frame_row_shape {h : Replay d x.t} {F : D4.Frame d x.t} (hF : F ∈ D4.frames L p x w h)
    {q0 : D4.Inc d} (hq0 : q0 ∈ D4.rows F.recd) :
    (q0.1.ch = .stop ∧ q0.1.legs = [] ∧ q0.1.matIO = none ∧ q0.2.nm = none) ∨
    ∃ wd name s', q0 ∈ D4.atSlot L x w wd q0.1.pos name s' ∧
      (name.isSome → ∀ hi : q0.1.pos < x.t, s' ≠ AH.N.RD8S.slotL (letterAt w ⟨q0.1.pos, hi⟩)) := by
  obtain ⟨-, s, -, front, hfront, back, hback, he⟩ := CA1V2J.P7K.S3w.frame_shape hF
  rw [he, CA1V2J.P7K.S3w.rows_project] at hq0
  rcases List.mem_append.mp hq0 with hq | hq
  · left
    obtain ⟨i, -, hi⟩ := CA1V2J.P7K.S3w.forall₂_mem (CA1V2J.P7K.S3w.front_facts hfront) hq
    have hst : ∃ ij, q0 ∈ D4.stopped L x w ij := by
      unfold D4.stopMenus at hfront
      have h2 := CA1V2J.P7K.S3w.product_map_iff.mp hfront
      obtain ⟨ij, -, hij⟩ := CA1V2J.P7K.S3w.forall₂_mem h2 hq
      exact ⟨ij, hij⟩
    obtain ⟨ij, hij⟩ := hst
    obtain ⟨hl, hm⟩ := stopped_legs x w hij
    exact ⟨hi.2.2.2.1, hl, hm, hi.2.1⟩
  · right
    exact back_shape x w hback q0 hq

/-- The terminal mark is at or before every terminal row of a frame. -/
theorem back_tmark_le {h : Replay d x.t} {s : Fin d} {back : List (D4.Inc d)}
    (hb : back ∈ D4.terminalRows L x w h s) (hpos : ∀ u, D4.terminal h = .wd u → u.StPos) :
    ∀ q ∈ back, D4.mark (D4.terminal h) ≤ q.1.pos := by
  have hBF := CA1V2J.P7K.S3w.back_facts hb
  unfold D4.terminalRows at hb
  split at hb
  · simp at hb; subst hb; simp
  · rename_i u hu
    have hmk : D4.mark (D4.terminal h) = u.st.cdPiv.getD u.s := by rw [hu]; rfl
    have hP := hpos u hu
    intro q hq
    have hq' := hBF.pos u hu hP q hq
    rw [hmk]
    split at hb
    · rename_i i hst
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hb
      rcases List.mem_singleton.mp hq with rfl
      rw [hst]
      simp only [WSt.cdPiv, Option.getD_some]
      exact le_of_eq (atSlot_row hr).2.1.symm
    · rename_i a hst
      rw [hst]
      exact hq'.1
    · rename_i a b hst
      rw [hst]
      exact hq'.1
    · simp at hb

/-- **In a frame of a residual block the terminal mark is at or before every terminal row.** -/
theorem frame_tmark_le {r : Replay d x.t} {b : D4.Block d}
    (hb : CA1V2J.P7K.S3w.BlockOK L.block.g x.t b) {F : D4.Frame d x.t}
    (hF : F ∈ D4.frames L p x w (D4.restrictTo L.block.g p.R r b)) {q0 : D4.Inc d}
    (hq0 : q0 ∈ D4.rows F.recd) (hns : q0.1.ch ≠ .stop) : F.recd.base.tmark ≤ q0.1.pos := by
  obtain ⟨hh, s, -, front, hfront, back, hback, he⟩ := CA1V2J.P7K.S3w.frame_shape hF
  have hterm := CA1V2J.P7K.S3w.restrict_terminal L.block.g p.R r b
  have htm : F.recd.base.tmark = D4.mark (D4.terminal (D4.restrictTo L.block.g p.R r b)) := by
    rw [he]; rfl
  have hrows : D4.rows F.recd = front ++ back := by rw [he, CA1V2J.P7K.S3w.rows_project]
  rw [hrows] at hq0
  rcases List.mem_append.mp hq0 with hq | hq
  · obtain ⟨i, -, hi⟩ := CA1V2J.P7K.S3w.forall₂_mem (CA1V2J.P7K.S3w.front_facts hfront) hq
    exact absurd hi.2.2.2.1 hns
  · rw [htm]
    refine back_tmark_le x w hback (fun u hu => ?_) q0 hq
    rw [hterm] at hu
    have hmem : Item.wd u ∈ b.work := by
      unfold D4.Block.work
      rw [← hu]
      simp
    exact (hb.words u hmem).2

end Frames

end CritFPTAS.CA1V2J.P7K.S1.Geo
