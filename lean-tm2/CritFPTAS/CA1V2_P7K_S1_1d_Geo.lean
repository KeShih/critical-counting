import CritFPTAS.CA1V2_P7K_S1_1d_Succ
import CritFPTAS.CA1V2_P7K_S1_1b_Remote
import CritFPTAS.CA1V2_P7K_S1_1c_Rows

/-!
# CA-1 v2, P7K, Step 1, piece 1d: the geometry of a free-terminal arrow (S-geo)

The structural facts used by the unshifted branch of piece 1d (cover.md:56): a demand of a
placement of a residual grouping lands on the free terminal of another part; the parts' frames
have disjoint pads containing their rows (`S3w.residual_ctx`), so the two issuing positions differ
by more than the gap `g`, and the mark of the later part lies between them. The legs of every
terminal row are arms of `D4.arms` from its issuer through its slot root (`atSlot_legs`); a side
slot or a non-successor slot gives natural run zero (`natural_eq_zero`).

Reused: `S3w.residual_ctx`, `S3w.arrows_cases`, `S3w.arrows_same`, `S3w.Same.*`, `S3w.frame_shape`,
`S3w.front_facts`, `S3w.back_facts`, `S3w.residual_blocks`, `S3w.restrict_terminal`,
`C1c.back_rows`, `C1c.atSlot_demand`, `C1c.slot_of_root`, `C1c.sideSlot_ne`, `C1c.slotRoot_some`,
`Cut.natural_map_vEnc` (CA1V2_P7K_S1_1b_Cut), `S1.mem_decorate`, `S1.mem_atSlot`.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P7K.S1.D1
open Finset AH ReadoutAsm CA2 SC.Phi SC.Words

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

variable {d : ℕ}

/-! ## 1. Arms and natural runs -/

section Arms
variable (x : Instc d) (w : Word d x.t)

theorem routes_start : ∀ (pin : Bool) (n : ℕ) (pre : List x.V) (z : x.V),
    ∀ path ∈ D4.routes x pin n pre z, (pre ++ [z]) <+: path
  | _, 0, pre, z, path, hp => by
    simp only [D4.routes, List.mem_singleton] at hp
    subst hp; exact List.prefix_refl _
  | pin, n + 1, pre, z, path, hp => by
    simp only [D4.routes] at hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact List.prefix_refl _
    · obtain ⟨y, -, hy⟩ := List.mem_flatMap.mp hp
      split at hy
      · split at hy
        · rcases List.mem_singleton.mp hy with rfl
          exact List.prefix_append _ _
        · simp at hy
      · exact (List.prefix_append _ _).trans (routes_start pin n (pre ++ [z]) y path hy)

/-- Every arm (heat-bath or test) starts at the issuer and its slot root. -/
theorem arms_start {i : ℕ} {s : Fin d} {pin : Bool} {path : List x.V}
    (hp : path ∈ D4.arms x w i s pin) :
    ∃ y rest, D4.slotRoot x w i s = some y ∧ path = SCB25.bareVtx x.P w i :: y :: rest := by
  unfold D4.arms at hp
  cases hr : D4.slotRoot x w i s with
  | none => rw [hr] at hp; simp at hp
  | some y =>
    rw [hr] at hp
    obtain ⟨rest, rfl⟩ := routes_start x pin _ [SCB25.bareVtx x.P w i] y path hp
    exact ⟨y, rest, rfl, by simp⟩

theorem natRun_take_le {V : Type*} [DecidableEq V] (v : ℕ → V) (N : ℕ) :
    ∀ (j k : ℕ) (A : List V), SC.Phi.Filter.natRun v N j (A.take k) ≤ SC.Phi.Filter.natRun v N j A
  | j, k, a :: b :: rest => by
    match k with
    | 0 => simp [SC.Phi.Filter.natRun]
    | 1 => simp [SC.Phi.Filter.natRun]
    | k + 2 =>
      have ih := natRun_take_le v N (j + 1) (k + 1) (b :: rest)
      simp only [List.take_succ_cons] at ih ⊢
      unfold SC.Phi.Filter.natRun
      by_cases hc : b = v (j + 1) ∧ j + 1 ≤ N
      · rw [if_pos hc, if_pos hc]; omega
      · rw [if_neg hc, if_neg hc]
  | j, k, [] => by simp
  | j, k, [a] => by cases k <;> simp [SC.Phi.Filter.natRun]

theorem natural_take_le (j k : ℕ) (l : List ℕ) :
    D4.natural x w j (l.take k) ≤ D4.natural x w j l := by
  unfold D4.natural
  rw [List.map_take]
  exact natRun_take_le _ _ _ _ _

/-- A leg with a natural step starts on the successor slot. -/
theorem natural_pos_root {i : ℕ} {s : Fin d} {pin : Bool} {path : List x.V}
    (hp : path ∈ D4.arms x w i s pin) (hn : 1 ≤ D4.natural x w i (path.map ConcreteC.vEnc)) :
    D4.slotRoot x w i s = some (SCB25.bareVtx x.P w (i + 1)) ∧ i < x.t := by
  obtain ⟨y, rest, hr, rfl⟩ := arms_start x w hp
  rw [Cut.natural_map_vEnc] at hn
  simp only [SC.Phi.Filter.natRun] at hn
  split_ifs at hn with hc
  · refine ⟨hr.trans (by rw [hc.1]), by omega⟩
  · omega

theorem natural_single (j a : ℕ) : D4.natural x w j [a] = 0 := by
  simp [D4.natural, SC.Phi.Filter.natRun]

/-- The predecessor is never a slot root. -/
theorem slotRoot_ne_pred {i : ℕ} {s : Fin d} {y : x.V} (h : D4.slotRoot x w i s = some y)
    (hi : 1 ≤ i) : y ≠ SCB25.bareVtx x.P w (i - 1) := by
  have h1 := (C1c.slotRoot_some x w h).1
  have h2 := (x.P.slot_adj _ _ _ _ h1).2
  intro he
  apply h2
  rw [if_neg (by omega), he]

end Arms

/-! ## 2. The rows of `D4.atSlot` -/

section Rows
variable {L : Plan d} {x : Instc d} {w : Word d x.t}

theorem undart_dart (e : x.V × x.V) : D4.undart x (D4.dart e) = e := by
  unfold D4.undart D4.dart
  simp only [Nat.unpair_pair, ConcreteC.vDec_vEnc]

/-- The legs of an output label. -/
theorem outputs_legs {i : ℕ} {s : Fin d} {r : RowD} (h : r ∈ D4.outputs x w i s) :
    ∃ path ∈ D4.arms x w i s false, r.slot = some s.val ∧ r.pos = i ∧
      ((r.ch = .phys ∨ r.ch = .aux) ∧ r.legs = [path.map ConcreteC.vEnc] ∨
        r.ch = .mat ∧ (r.legs = [path.map ConcreteC.vEnc] ∨
          ∃ path' ∈ D4.arms x w i s true, r.legs = [path.map ConcreteC.vEnc, path'.map ConcreteC.vEnc] ∧
            D4.undart x (r.matIO.getD (0, 0)).2 ∉
              SC.Cover.incTags x.P.GS (path.getLast?.getD x.P.root))) := by
  obtain ⟨path, hp, ha⟩ := List.mem_flatMap.mp h
  refine ⟨path, hp, ?_⟩
  rcases List.mem_cons.mp ha with rfl | ha
  · exact ⟨rfl, rfl, Or.inl ⟨Or.inl rfl, rfl⟩⟩
  obtain ⟨q, -, hu⟩ := List.mem_flatMap.mp ha
  rcases List.mem_cons.mp hu with rfl | hu
  · exact ⟨rfl, rfl, Or.inl ⟨Or.inr rfl, rfl⟩⟩
  obtain ⟨⟨e, test⟩, he, hr⟩ := List.mem_filterMap.mp hu
  dsimp only at hr
  split at hr
  · cases hr
  cases hr
  refine ⟨rfl, rfl, Or.inr ⟨rfl, ?_⟩⟩
  unfold D4.inputs at he
  rcases List.mem_append.mp he with he | he
  · obtain ⟨e', -, he'⟩ := List.mem_map.mp he
    cases he'
    exact Or.inl rfl
  · obtain ⟨path', hp', he'⟩ := List.mem_filterMap.mp he
    right
    refine ⟨path', hp', ?_⟩
    split at he'
    · rename_i v a rest hrev
      split at he'
      · cases he'
      · rename_i hnear
        cases he'
        refine ⟨rfl, ?_⟩
        simp only [Option.getD_some]
        rw [undart_dart]
        exact hnear
    · cases he'

/-- The legs of a row of `D4.atSlot`: a forecast has none; a short row has its heat-bath arm,
and a remote matrix input its test arm. -/
theorem atSlot_legs {wd i : ℕ} {name : Option (TieName d)} {s : Fin d} {q : D4.Inc d}
    (h : q ∈ D4.atSlot L x w wd i name s) :
    q.1.slot = some s.val ∧ q.1.pos = i ∧ q.2.nm = name ∧
      (q.1.ch = .fore ∧ q.1.legs = [] ∨
       ∃ path ∈ D4.arms x w i s false,
        ((q.1.ch = .phys ∨ q.1.ch = .aux) ∧ q.1.legs = [path.map ConcreteC.vEnc] ∨
          q.1.ch = .mat ∧ (q.1.legs = [path.map ConcreteC.vEnc] ∨
            ∃ path' ∈ D4.arms x w i s true,
              q.1.legs = [path.map ConcreteC.vEnc, path'.map ConcreteC.vEnc] ∧
              D4.undart x (q.1.matIO.getD (0, 0)).2 ∉
                SC.Cover.incTags x.P.GS (path.getLast?.getD x.P.root)))) := by
  obtain ⟨ℓ, hℓ, t, ht, rfl⟩ := mem_atSlot h
  obtain ⟨v, hv, hu⟩ := List.mem_flatMap.mp ht
  obtain ⟨a, rfl, -⟩ := mem_alternatives hv
  obtain ⟨hpos, hch, hsl, -, -, hmio, hlegs, -⟩ := er_fields (er_of_mem_terms hu)
  have e1 : (D4.annotate wd name t).1 = t := rfl
  have e2 : (D4.annotate wd name t).2.nm = name := rfl
  rw [e1, e2, hpos, hch, hsl, hmio, hlegs]
  dsimp only
  rcases List.mem_cons.mp hℓ with rfl | hℓ
  · exact ⟨rfl, rfl, rfl, Or.inl ⟨rfl, rfl⟩⟩
  · obtain ⟨path, hp, hs1, hp1, hk⟩ := outputs_legs hℓ
    exact ⟨hs1, hp1, rfl, Or.inr ⟨path, hp, hk⟩⟩

end Rows

/-! ## 3. Marks of a placement -/

theorem marks_sub_marksOf {x : Instc d} (w : Word d x.t) {c : List (Part d x.t)} {P : Part d x.t}
    (hP : P ∈ c) : P.recd.base.marks ⊆ marksOf x w c := by
  unfold marksOf
  refine Finset.subset_union_left.trans' ?_
  induction c with
  | nil => cases hP
  | cons P' c ih =>
    simp only [List.map_cons, List.foldr_cons]
    rcases List.mem_cons.mp hP with rfl | hP
    · exact Finset.subset_union_left
    · exact (ih hP).trans Finset.subset_union_right


/-! ## 4. The shape of a terminal row -/

/-- **The shape of a terminal row**: its slot (a side slot for a named row), and its legs, arms
of `D4.arms` from its issuer through its slot root. -/
def RowShape (x : Instc d) (w : Word d x.t) (q : D4.Inc d) : Prop :=
  q.1.pos ≤ x.t ∧ ∃ s : Fin d, q.1.slot = some s.val ∧
    (q.2.nm.isSome → ∃ (hi : q.1.pos < x.t) (l : Fin (d - 1)),
      s = D2.sideSlot (AH.N.RD8S.slotL (letterAt w ⟨q.1.pos, hi⟩)) l) ∧
    (q.1.ch = .fore ∧ q.1.legs = [] ∨
     ∃ path ∈ D4.arms x w q.1.pos s false,
      ((q.1.ch = .phys ∨ q.1.ch = .aux) ∧ q.1.legs = [path.map ConcreteC.vEnc] ∨
        q.1.ch = .mat ∧ (q.1.legs = [path.map ConcreteC.vEnc] ∨
          ∃ path' ∈ D4.arms x w q.1.pos s true,
            q.1.legs = [path.map ConcreteC.vEnc, path'.map ConcreteC.vEnc] ∧
            D4.undart x (q.1.matIO.getD (0, 0)).2 ∉
              SC.Cover.incTags x.P.GS (path.getLast?.getD x.P.root))))

theorem RowShape.of_same {x : Instc d} {w : Word d x.t} {q0 q : D4.Inc d} (h : S3w.Same q0 q)
    (hs : RowShape x w q0) : RowShape x w q := by
  unfold RowShape at hs ⊢
  rw [S3w.Same.pos h, S3w.Same.slot h, S3w.Same.nm h, S3w.Same.ch h, S3w.Same.legs h,
    S3w.Same.matIO h]
  exact hs

theorem rowFaces_same {L : Plan d} {x : Instc d} {w : Word d x.t} {q0 q : D4.Inc d}
    (h : S3w.Same q0 q) : D4.rowFaces L x w q = D4.rowFaces L x w q0 := by
  simp only [D4.rowFaces, D4.tagOf, S3w.Same.pos h, S3w.Same.ch h, S3w.Same.legs h,
    S3w.Same.matIO h, S3w.Same.site h, S3w.Same.phase h, S3w.Same.rid h]

section Frame
variable {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t}

/-- A non-stop row of a residual frame: a terminal row inside the terminal word, after its mark. -/
theorem frame_row_shape {r : Replay d x.t} {b : D4.Block d} (hb : S3w.BlockOK L.block.g x.t b)
    {F : D4.Frame d x.t} (hF : F ∈ D4.frames L p x w (D4.restrictTo L.block.g p.R r b))
    {q0 : D4.Inc d} (hq0 : q0 ∈ D4.rows F.recd) (hst : q0.1.ch ≠ .stop) :
    F.recd.base.tmark ≤ q0.1.pos ∧ RowShape x w q0 := by
  obtain ⟨-, s, -, front, hfront, back, hback, he⟩ := S3w.frame_shape hF
  rw [he, S3w.rows_project] at hq0
  have hqb : q0 ∈ back := by
    rcases List.mem_append.mp hq0 with h1 | h1
    · obtain ⟨i, -, hi⟩ := S3w.forall₂_mem (S3w.front_facts hfront) h1
      exact absurd hi.2.2.2.1 hst
    · exact h1
  have htm : F.recd.base.tmark = D4.mark (D4.terminal (D4.restrictTo L.block.g p.R r b)) := by
    rw [he]; rfl
  have hterm := S3w.restrict_terminal L.block.g p.R r b
  cases ht : b.terminal with
  | ob lo hi att =>
    have hk : D4.kind (D4.terminal (D4.restrictTo L.block.g p.R r b)) = .wall := by
      rw [hterm, ht]; rfl
    rw [(S3w.back_facts hback).wall hk] at hqb
    cases hqb
  | wd u =>
    have hmem : (SC.Phi.Item.wd u : SC.Phi.Item d) ∈ b.work := by
      unfold D4.Block.work; rw [ht]; simp
    obtain ⟨-, hu⟩ := hb.words u hmem
    have hue : u.e ≤ x.t := hb.hiT _ hmem
    have ht' : D4.terminal (D4.restrictTo L.block.g p.R r b) = .wd u := by rw [hterm, ht]
    obtain ⟨hmk, hpe, wd, name, s', hat, hside⟩ := C1c.back_rows hback ht' hu hqb
    refine ⟨htm ▸ hmk, by omega, ?_⟩
    obtain ⟨hsl, -, hnm, hlegs⟩ := atSlot_legs hat
    refine ⟨s', hsl, fun hn => hside (hnm ▸ hn), hlegs⟩

end Frame

/-! ## 5. A free-terminal arrow of a placement -/

section Arrow
variable {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t}

/-- Positions of two parts with disjoint pads: the later one is at least `g` after the earlier
one, and the mark of the later part lies between them. -/
theorem sep_of_pads {g f₁ l₁ f₂ l₂ a b m : ℕ} (hg : 1 ≤ g)
    (hd : Disjoint (padIv g f₁ l₁) (padIv g f₂ l₂)) (ha : f₁ ≤ a ∧ a ≤ l₁)
    (hb : f₂ ≤ b ∧ b ≤ l₂) (hm : f₂ ≤ m ∧ m ≤ b) (hab : a < b) :
    a + g ≤ b ∧ a < m := by
  have h0 : ell0 = 1 := rfl
  constructor
  · by_contra hc
    exact Finset.disjoint_left.mp hd
      (Finset.mem_Icc.mpr ⟨by rw [h0]; omega, by rw [h0]; omega⟩ : b ∈ padIv g f₁ l₁)
      (Finset.mem_Icc.mpr ⟨by rw [h0]; omega, by rw [h0]; omega⟩ : b ∈ padIv g f₂ l₂)
  · by_contra hc
    exact Finset.disjoint_left.mp hd
      (Finset.mem_Icc.mpr ⟨by rw [h0]; omega, by rw [h0]; omega⟩ : a ∈ padIv g f₁ l₁)
      (Finset.mem_Icc.mpr ⟨by rw [h0]; omega, by rw [h0]; omega⟩ : a ∈ padIv g f₂ l₂)

theorem not_eq_of_pads {g f₁ l₁ f₂ l₂ a : ℕ} (hg : 1 ≤ g)
    (hd : Disjoint (padIv g f₁ l₁) (padIv g f₂ l₂)) (ha : f₁ ≤ a ∧ a ≤ l₁)
    (hb : f₂ ≤ a ∧ a ≤ l₂) : False := by
  have h0 : ell0 = 1 := rfl
  exact Finset.disjoint_left.mp hd
    (Finset.mem_Icc.mpr ⟨by rw [h0]; omega, by rw [h0]; omega⟩ : a ∈ padIv g f₁ l₁)
    (Finset.mem_Icc.mpr ⟨by rw [h0]; omega, by rw [h0]; omega⟩ : a ∈ padIv g f₂ l₂)

/-- The two sides of a free-terminal arrow are `g` apart, with a mark of the later part between. -/
def Sep (g : ℕ) (x : Instc d) (w : Word d x.t) (c : List (Part d x.t)) (q q' : D4.Inc d) : Prop :=
  (q.1.pos + g ≤ q'.1.pos ∧ ∃ m ∈ marksOf x w c, q.1.pos < m ∧ m ≤ q'.1.pos ∧ m ≤ x.t) ∨
  (q'.1.pos + g ≤ q.1.pos ∧ ∃ m ∈ marksOf x w c, q'.1.pos < m ∧ m ≤ q.1.pos ∧ m ≤ x.t)

/-- **The geometry of a free-terminal arrow** of a placement of a residual grouping. -/
theorem arrow_geom (hd : 2 ≤ d) (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    {r : Replay d x.t} (hres : r ∈ P7.residual L p x w)
    {bs : List (D4.Block d)} (hbs : bs ∈ D4.group L.block.g r r.work [])
    {c : List (Part d x.t)} (hc : c ∈ D4.decorate L p x w (bs.map (D4.restrictTo L.block.g p.R r)))
    (i j : Fin c.length) {q : D4.Inc d} (hq : q ∈ D4.rows (D4.placed c i))
    (htg : q.1.tgt = some (D4.placed c j).base.tmark) {o : ℕ} (hout : q.2.out = .dset o)
    {f : D4.Face x.V} (hf : f ∈ D4.terminalFaces L x w (D4.placed c j)) (hfs : f.shifted = false) :
    D4.demand q.1 = true ∧ RowShape x w q ∧
      ∃ q' ∈ D4.rows (D4.placed c j), f ∈ D4.rowFaces L x w q' ∧ RowShape x w q' ∧
        Sep L.block.g x w c q q' := by
  obtain ⟨fs, wired, hF, hW, -, rfl⟩ := mem_decorate.mp hc
  have hctx : S3w.Ctx L x fs := by
    refine S3w.residual_ctx hd hr hg hres hbs ?_
    exact S3w.product_map_iff.mpr hF
  have hlenF : (bs.map (D4.restrictTo L.block.g p.R r)).length = fs.length := hF.length_eq
  have hlenW : fs.length = wired.length := hW.length_eq
  obtain ⟨hblk, -⟩ := S3w.residual_blocks hd hr hg hres hbs
  -- the data of part `k`
  have part : ∀ k : Fin (wired.map (D4.emit L x w (D4.matrix wired))).length,
      ∃ (hk : k.val < fs.length) (b : D4.Block d), b ∈ bs ∧
        fs[k.val] ∈ D4.frames L p x w (D4.restrictTo L.block.g p.R r b) ∧
        (D4.placed _ k).base.tmark = fs[k.val].recd.base.tmark ∧
        (D4.placed _ k).base.first = fs[k.val].recd.base.first ∧
        (D4.placed _ k).base.last = fs[k.val].recd.base.last ∧
        ∀ y ∈ D4.rows (D4.placed _ k), ∃ y0 ∈ D4.rows fs[k.val].recd,
          y ∈ D4.arrows x w (S3w.dsOf L x w fs) (S3w.rsOf fs) y0 := by
    intro k
    have hkw : k.val < wired.length := by simpa using k.isLt
    have hkf : k.val < fs.length := by omega
    have hkh : k.val < (bs.map (D4.restrictTo L.block.g p.R r)).length := by omega
    have hWk := forall₂_getElem hW hkf
    obtain ⟨qs, hqs, hWk'⟩ := mem_wire.mp hWk
    have hFk := forall₂_getElem hF hkh
    rw [List.getElem_map] at hFk
    have hpl : D4.placed (wired.map (D4.emit L x w (D4.matrix wired))) k =
        D4.signed (D4.matrix wired) (D4.project fs[k.val].recd.base qs) := by
      unfold D4.placed
      rw [List.get_eq_getElem, List.getElem_map]
      change (D4.signed _ wired[k.val].recd) = _
      rw [hWk']
    refine ⟨hkf, bs[k.val]'(by simpa using hkh), List.getElem_mem _, hFk, ?_, ?_, ?_, ?_⟩
    · rw [hpl]; rfl
    · rw [hpl]; rfl
    · rw [hpl]; rfl
    · intro y hy
      rw [hpl, rows_signed, rows_project] at hy
      obtain ⟨y0, hy0, hyy⟩ := S3w.forall₂_mem (S3w.product_map_iff.mp hqs) hy
      exact ⟨y0, hy0, hyy⟩
  obtain ⟨hi, bi, hbi, hFi, htmi, hfi, hli, hrowi⟩ := part i
  obtain ⟨hj, bj, hbj, hFj, htmj, hfj, hlj, hrowj⟩ := part j
  have hFi' : fs[i.val] ∈ fs := List.getElem_mem _
  have hFj' : fs[j.val] ∈ fs := List.getElem_mem _
  -- the issuing row and its landing
  obtain ⟨q0, hq0, harr⟩ := hrowi q hq
  have hsame := S3w.arrows_same harr
  rcases S3w.arrows_cases harr with ⟨_, _, _, _, _, _, _, _, _, rfl⟩ |
      ⟨hdem, a, D, f', n', -, hD, hguard, -, rfl⟩ | ⟨-, -, rfl⟩
  · simp at hout
  swap
  · have := ((hctx.gen _ hFi').row _ hq0).out
    rw [this] at hout
    cases hout
  -- the landing case
  have hwall : D.wall = false := by
    cases hw : D.wall
    · rfl
    · simp [S3w.landInc, hw] at hout
  have hstr : D.str = false := by
    cases hs : D.str
    · rfl
    · simp [S3w.landInc, hwall, hs] at hout
  have hown : q0.2.wd ≠ D.owner := by
    rcases hguard with h | h
    · exact h
    · rw [hstr] at h; cases h
  have htg' : D.owner = (D4.placed _ j).base.tmark := by
    simp only [S3w.landInc] at htg
    exact Option.some.inj htg
  have hst0 : q0.1.ch ≠ .stop := by
    intro h0; simp [D4.demand, h0] at hdem
  have hwd0 : q0.2.wd = fs[i.val].recd.base.tmark := (hctx.gen _ hFi').termWd q0 hq0 hst0
  have hij : i ≠ j := by
    intro he
    subst he
    exact hown (hwd0.trans (htmi.symm.trans htg'.symm))
  obtain ⟨hmk0, hsh0⟩ := frame_row_shape (hblk bi hbi) hFi hq0 hst0
  have hdemq : D4.demand (S3w.landInc x w q0 a D f' n').1 = true := hdem
  refine ⟨hdemq, RowShape.of_same hsame hsh0, ?_⟩
  -- the receiving row
  have hfrow : f ∈ (D4.rows (D4.placed _ j)).flatMap (D4.rowFaces L x w) := by
    unfold D4.terminalFaces at hf
    dsimp only at hf
    rcases List.mem_append.mp hf with h1 | h1
    · exact h1
    · exfalso
      split at h1
      · obtain ⟨k, -, rfl⟩ := List.mem_map.mp h1
        cases hfs
      · obtain ⟨k, -, rfl⟩ := List.mem_map.mp h1
        cases hfs
      · simp at h1
  obtain ⟨q', hq', hfq'⟩ := List.mem_flatMap.mp hfrow
  obtain ⟨q0', hq0', harr'⟩ := hrowj q' hq'
  have hsame' := S3w.arrows_same harr'
  have hst0' : q0'.1.ch ≠ .stop := by
    intro h0
    rw [rowFaces_same hsame'] at hfq'
    unfold D4.rowFaces at hfq'
    simp [h0] at hfq'
  obtain ⟨hmk0', hsh0'⟩ := frame_row_shape (hblk bj hbj) hFj hq0' hst0'
  refine ⟨q', hq', hfq', RowShape.of_same hsame' hsh0', ?_⟩
  -- separation
  have hpos0 := (hctx.pos _ hFi').pos q0 hq0
  have hpos0' := (hctx.pos _ hFj').pos q0' hq0'
  have htmI := (hctx.pos _ hFi').tmark
  have htmJ := (hctx.pos _ hFj').tmark
  have hlastI := (hctx.pos _ hFi').lastT
  have hlastJ := (hctx.pos _ hFj').lastT
  have hij' : (⟨i.val, hi⟩ : Fin fs.length) ≠ ⟨j.val, hj⟩ := fun h => hij (Fin.ext (by
    simpa using congrArg Fin.val h))
  have hdisj := hctx.disj _ _ hij'
  simp only [List.get_eq_getElem] at hdisj
  unfold IRec.pad at hdisj
  have hg1 : 1 ≤ L.block.toV1.g := by change 1 ≤ L.block.g; omega
  have ep : (S3w.landInc x w q0 a D f' n').1.pos = q0.1.pos := rfl
  unfold Sep
  rw [ep, S3w.Same.pos hsame']
  have hmJ : (D4.placed _ j).base.tmark ∈ marksOf x w (wired.map (D4.emit L x w (D4.matrix wired))) :=
    marks_sub_marksOf w (List.get_mem _ _) (Finset.mem_insert_self _ _)
  have hmI : (D4.placed _ i).base.tmark ∈ marksOf x w (wired.map (D4.emit L x w (D4.matrix wired))) :=
    marks_sub_marksOf w (List.get_mem _ _) (Finset.mem_insert_self _ _)
  rcases Nat.lt_trichotomy q0.1.pos q0'.1.pos with hlt | heq | hgt
  · left
    obtain ⟨h1, h2⟩ := sep_of_pads hg1 hdisj hpos0 hpos0' ⟨htmJ.1, hmk0'⟩ hlt
    refine ⟨h1, _, hmJ, ?_, ?_, ?_⟩
    · rw [htmj]; exact h2
    · rw [htmj]; exact hmk0'
    · rw [htmj]; omega
  · exfalso
    exact not_eq_of_pads hg1 hdisj hpos0 (heq ▸ hpos0')
  · right
    obtain ⟨h1, h2⟩ := sep_of_pads hg1 hdisj.symm hpos0' hpos0 ⟨htmI.1, hmk0⟩ hgt
    refine ⟨h1, _, hmI, ?_, ?_, ?_⟩
    · rw [htmi]; exact h2
    · rw [htmi]; exact hmk0
    · rw [htmi]; omega

end Arrow

end CritFPTAS.CA1V2J.P7K.S1.D1
end
