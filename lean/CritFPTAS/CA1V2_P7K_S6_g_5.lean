import CritFPTAS.CA1V2_P7K_S6_g_5d

/-!
# CA-1 v2, P7K, Step 6, piece 6g5 `Protection` (proved)

`protection_proof : Protection hd Q ε h p x` (frozen in CA1V2_P7K_S6_g_I.lean). Every admissible
choice excluded by `pairOKc` or by a matrix match inside one word has a zero factor
(`choiceSumP_eq_of_vanish`). Such configurations only involve the two sides of a `CO` word
(`words_sep`, `sideIncs_same`); an option row whose leg is the arm of no node of its slot tree has
value zero (`optVal_unreal`); for two realized rows the nodes of the two side trees are distinct,
nonadjacent and have disjoint dart sets (agy `O_nodes_disjointNonAdj`), which gives `pairOK`
(clause 1 from the joint slot map, `slot_iff`) and kills a matrix entry whose input is an output
dart of the other side (`output_mat_zero`, `leaf_parent`).
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P7K.S6.G
open Finset MeasureTheory AH ReadoutAsm CA2 SC.Phi SC.Words
open ConcreteC (vEnc vDec)
open AH.N.RD8S (slotL)

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

variable {d m : ℕ}

section Piece
variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d)
local notation "L₀" => (plan hd Q ε h)
local notation "K₀" => (D6.Grid (plan hd Q ε h) p x)

theorem side_ext {a b : Side d} (hp : a.piv = b.piv) (hl : a.lab = b.lab) : a = b := by
  cases a; cases b; simp_all

/-- A row is realized at an index when its leg is the arm of a node of its slot tree. -/
def Real (w : Word d x.t) (i : D6.Index d x.t) (q : D4.Inc d) : Prop :=
  ∃ n sdef, ∃ z ∈ SC.Proj.nodes (D8.layout x K₀ (D8.slot x w i n) sdef),
    D8.arm x (D8.slot x w i n) z = some (D4.mainLeg q.1)

/-- An option row of a side incidence vanishes when its outputs vanish at all realizing nodes. -/
theorem optVal_zero {w : Word d x.t} {r : Replay d x.t}
    (σ : Finset x.V) (u φ : D8.Dart x → ℝ) (k : Fin (sideIncs (words r.work)).length)
    (q : D4.Inc d) (hch : q.1.ch ≠ .fore ∧ q.1.ch ≠ .stop)
    (hnm : q.2.nm.isSome = true)
    (hout : ∀ i, D6.index x (recOf x (P7.slot0 hd) r (.inl k)) q = some i → ∀ n sdef,
      ∀ z ∈ SC.Proj.nodes (D8.layout x K₀ (D8.slot x w i n) sdef),
        D8.arm x (D8.slot x w i n) z = some (D4.mainLeg q.1) →
        ∀ (η : Ω L₀ p x) pm R, D8.output L₀ p x η (changeInc L₀ p x w η i q).1 (D8.slot x w i n)
          (D8.terminals x K₀ (D8.slot x w i n) sdef) z pm R = 0) :
    optVal L₀ p x w (P7.slot0 hd) σ r u φ (.inl k) q = 0 := by
  unfold optVal
  have hnb : ¬ b22Row q := by
    intro hb
    have := hb.1
    rw [Option.isNone_iff_eq_none] at this
    rw [this] at hnm
    exact Bool.false_ne_true hnm
  have hz : ∀ pm, z4V L₀ p x w (D0 x w r) (gapOf x r (.inl k)) (etaOf L₀ p x σ pm u φ)
      (recOf x (P7.slot0 hd) r (.inl k), q) = 0 := by
    intro pm
    exact z4V_zero L₀ p x w _ _ _ _ q hch hnb fun i hi sdef z hz harm pm' R =>
      hout i hi _ sdef z hz harm _ pm' R
  simp only [hz, mul_zero, SCCube.statusAvg, Finset.sum_const_zero]

/-- An unrealized option row of a side incidence vanishes. -/
theorem optVal_unreal {w : Word d x.t} {r : Replay d x.t}
    (σ : Finset x.V) (u φ : D8.Dart x → ℝ) (k : Fin (sideIncs (words r.work)).length)
    (q : D4.Inc d) (hch : q.1.ch ≠ .fore ∧ q.1.ch ≠ .stop) (hnm : q.2.nm.isSome = true)
    (hnr : ∀ i, D6.index x (recOf x (P7.slot0 hd) r (.inl k)) q = some i → ¬ Real hd Q ε h p x w i q) :
    optVal L₀ p x w (P7.slot0 hd) σ r u φ (.inl k) q = 0 :=
  optVal_zero hd Q ε h p x σ u φ k q hch hnm fun i hi n sdef z hz harm =>
    absurd ⟨n, sdef, z, hz, harm⟩ (hnr i hi)

/-- The two sides of an `O` word: their realized nodes are separated (agy
`O_nodes_disjointNonAdj`). -/
theorem pair_sep (hx : OK (L₀).K ε p x) {w : Word d x.t} (hw : x.P.live w)
    {r : Replay d x.t} (hr : r ∈ P7.residual L₀ p x w) {js : List (Option ℕ)}
    (hjs : js ∈ P7.images x w r.src (words r.work))
    (k : Fin (sideIncs (words r.work)).length) (hk1 : k.val + 1 < (sideIncs (words r.work)).length)
    (hA : ((sideIncs (words r.work)).get k).2.1 = .oA)
    {q₁ q₂ : D4.Inc d} (hq₁ : q₁ ∈ optList x w r js (.inl k))
    (hq₂ : q₂ ∈ optList x w r js (.inl ⟨k.val + 1, hk1⟩))
    {i₁ i₂ : D6.Index d x.t}
    (hi₁ : D6.index x (recOf x (P7.slot0 hd) r (.inl k)) q₁ = some i₁)
    (hi₂ : D6.index x (recOf x (P7.slot0 hd) r (.inl ⟨k.val + 1, hk1⟩)) q₂ = some i₂)
    {n₁ n₂ : ℕ} (sdef₁ sdef₂ : D8.Deform d) {z₁ z₂ : SC.Proj.Pos (d - 1)}
    (hz₁ : z₁ ∈ SC.Proj.nodes (D8.layout x K₀ (D8.slot x w i₁ n₁) sdef₁))
    (hz₂ : z₂ ∈ SC.Proj.nodes (D8.layout x K₀ (D8.slot x w i₂ n₂) sdef₂)) :
    D8.zVD (D8.slot x w i₁ n₁) z₁ ≠ D8.zVD (D8.slot x w i₂ n₂) z₂ ∧
      ¬ x.P.GS.Adj (D8.zVD (D8.slot x w i₁ n₁) z₁) (D8.zVD (D8.slot x w i₂ n₂) z₂) ∧
      Disjoint (SC.Cover.incTags x.P.GS (D8.zVD (D8.slot x w i₁ n₁) z₁))
        (SC.Cover.incTags x.P.GS (D8.zVD (D8.slot x w i₂ n₂) z₂)) := by
  obtain ⟨b, hst, hkb⟩ := sideIncs_pair (words r.work) k.val k.isLt hk1 hA
  obtain ⟨s₁, win₁, hpiv₁, het₁, hlab₁, _, hs₁, hix₁, hst₁, hlen₁, hph₁⟩ :=
    side_data hd Q ε h p x hx hw hr k hq₁
  obtain ⟨s₂, win₂, hpiv₂, _, hlab₂, _, hs₂, hix₂, hst₂, hlen₂, hph₂⟩ :=
    side_data hd Q ε h p x hx hw hr ⟨k.val + 1, hk1⟩ hq₂
  have hi₁' : i₁ = .inl win₁ := Option.some.inj (hi₁.symm.trans hix₁)
  have hi₂' : i₂ = .inl win₂ := Option.some.inj (hi₂.symm.trans hix₂)
  subst hi₁' hi₂'
  have hget : (sideIncs (words r.work)).get ⟨k.val + 1, hk1⟩ =
      (((sideIncs (words r.work)).get k).1, .oB, b) := hkb
  -- the slots of the two rows are their joint images
  have hsl₁ : q₁.1.slot = js.getD k none := by
    have := hq₁; simp only [optList, List.mem_filter, decide_eq_true_eq] at this
    exact this.2
  have hsl₂ : q₂.1.slot = js.getD (k.val + 1) none := by
    have := hq₂; simp only [optList, List.mem_filter, decide_eq_true_eq] at this
    exact this.2
  rw [hget] at hpiv₂ hs₂ hst₂ hlen₂ hph₂ hlab₂
  set v := ((sideIncs (words r.work)).get k).1 with hv
  set a := ((sideIncs (words r.work)).get k).2.2 with ha
  have hR : 1 ≤ p.R := hx.1
  have hg : 2 ≤ (L₀).block.g := le_trans (by decide : 2 ≤ 6) (le_max_left _ _)
  have hfin : r ∈ finals L₀ p x (permanents x.P w) := (List.mem_filter.mp hr).1
  have hne : (a.piv, s₁) ≠ (b.piv, s₂) := by
    intro he
    simp only [Prod.mk.injEq] at he
    obtain ⟨hp, hs⟩ := he
    have hvw : v ∈ words r.work := by
      obtain ⟨v', hv', hzv, _⟩ := mem_sideIncs (List.get_mem _ k)
      rw [hv, hzv]; exact hv'
    have hpos : 1 ≤ v.s ∧ v.StPos := by
      have hfin' := hfin
      change r ∈ P3.layer L₀ p x w (rounds L₀ p x (permanents x.P w)) at hfin'
      exact (P3.layer_valid p x L₀ w hR hg hfin').1.pos v hvw
    have hst' : v.st = .CO a b := hst
    have hab : a ≠ b := by
      have := hpos.2
      unfold WWord.StPos at this
      rw [hst'] at this
      exact this.1
    have hlab : a.lab ≠ b.lab := fun hl => hab (side_ext hp hl)
    obtain ⟨β, _, hβ⟩ := Finset.mem_image.mp hjs
    have hf : ∀ u ∈ words r.work, u.st.unfinished = false := by
      have hu := D3.finished L₀ p x _ r hfin
      intro u hu'
      have hu'' : Item.wd u ∈ r.work := by
        unfold words at hu'
        obtain ⟨it, hit, he⟩ := List.mem_filterMap.mp hu'
        cases it with
        | wd v' => simp only [Option.some.injEq] at he; subst he; exact hit
        | ob => simp at he
      have := List.any_eq_false.mp hu _ hu''
      simpa [Item.isUnf] using this
    have hjs' : js = (sideIncs (words r.work)).map (fun z => D8.imageSlot x w r.src β z.2.2) := by
      rw [← hβ, P7.joint, leaves_eq _ hf, List.map_map]
      rfl
    have hgk : js.getD k none = D8.imageSlot x w r.src β a := by
      rw [hjs', List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_eq_getElem k.isLt]
      rfl
    have hgk1 : js.getD (k.val + 1) none = D8.imageSlot x w r.src β b := by
      rw [hjs', List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hk1]
      simp only [Option.map_some, Option.getD_some]
      have := congrArg (fun z => z.2.2) hget
      simp only [List.get_eq_getElem] at this
      rw [this]
    have h1 := (labelsAt_props x w hlab₁).2
    have h2 := (labelsAt_props x w hlab₂).2
    have hpt : a.piv < x.t := by have := mem_Icc.mp hpiv₁; omega
    apply hlab
    refine (slot_iff x w r.src β hp hpt).mp ?_
    rw [← hgk, ← hgk1, ← hsl₁, ← hsl₂, h1, h2, hs]
  have hsep := P7.altAgy.O_nodes_disjointNonAdj x w hd K₀ rfl rfl hst₁ hlen₁ hst₂ hlen₂ hpiv₁ hpiv₂
    (by have := mem_Icc.mp hpiv₁; omega) hs₁ hs₂ hne hph₁ hph₂ sdef₁ sdef₂ hz₁ hz₂
  exact ⟨hsep.1, hsep.2.1, hsep.2.2.1⟩

/-- Facts on the words of a residual history. -/
theorem word_facts (hx : OK (L₀).K ε p x) {w : Word d x.t} {r : Replay d x.t}
    (hr : r ∈ P7.residual L₀ p x w) {v : WWord d} (hv : v ∈ words r.work) :
    v.s ≤ v.e ∧ v.StPos := by
  have hR : 1 ≤ p.R := hx.1
  have hg : 2 ≤ (L₀).block.g := le_trans (by decide : 2 ≤ 6) (le_max_left _ _)
  have hfin : r ∈ finals L₀ p x (permanents x.P w) := (List.mem_filter.mp hr).1
  change r ∈ P3.layer L₀ p x w (rounds L₀ p x (permanents x.P w)) at hfin
  have hinv := (P3.layer_valid p x L₀ w hR hg hfin).1
  have hvw : Item.wd v ∈ r.work := by
    unfold words at hv
    obtain ⟨it, hit, he⟩ := List.mem_filterMap.mp hv
    cases it with
    | wd v' => simp only [Option.some.injEq] at he; subst he; exact hit
    | ob => simp at he
  exact ⟨hinv.lohi _ hvw, (hinv.pos v hv).2⟩

/-- Distinct incidences with one word code are the two sides of a `CO` word. -/
theorem sameWd_pair (hx : OK (L₀).K ε p x) {w : Word d x.t} {r : Replay d x.t}
    (hr : r ∈ P7.residual L₀ p x w) {k k' : Inc r} (hs : sameWd x r k k') :
    ∃ (kA : Fin (sideIncs (words r.work)).length) (hk1 : kA.val + 1 < (sideIncs (words r.work)).length),
      ((sideIncs (words r.work)).get kA).2.1 = .oA ∧
        ((k = .inl kA ∧ k' = .inl ⟨kA.val + 1, hk1⟩) ∨ (k = .inl ⟨kA.val + 1, hk1⟩ ∧ k' = .inl kA)) := by
  have hR : 1 ≤ p.R := hx.1
  have hg : 2 ≤ (L₀).block.g := le_trans (by decide : 2 ≤ 6) (le_max_left _ _)
  have hfin : r ∈ finals L₀ p x (permanents x.P w) := (List.mem_filter.mp hr).1
  have hnd := words_nodup L₀ p x w hR hg hfin
  obtain ⟨hne, hwd⟩ := hs
  -- membership of the words of incidences
  have hmemS : ∀ j : Fin (sideIncs (words r.work)).length,
      ((sideIncs (words r.work)).get j).1 ∈ words r.work ∧
        ((sideIncs (words r.work)).get j).1.st.cdPiv = none := by
    intro j
    obtain ⟨v', hv', hzv, hc⟩ := mem_sideIncs (List.get_mem _ j)
    rw [hzv]
    refine ⟨hv', ?_⟩
    rcases hc with ⟨a, b, hst, _⟩ | ⟨a, hst, _⟩ <;> simp [hst, WSt.cdPiv]
  have hmemD : ∀ j : Fin (dirIncs (words r.work)).length,
      (dirIncs (words r.work)).get j ∈ words r.work ∧
        ((dirIncs (words r.work)).get j).st.cdPiv.isSome = true := by
    intro j
    have hm : (dirIncs (words r.work)).get j ∈ dirIncs (words r.work) := List.get_mem _ j
    unfold dirIncs at hm
    exact List.mem_filter.mp hm
  have hpivD : ∀ v ∈ words r.work, v.st.cdPiv.isSome = true → v.s ≤ pivOf v ∧ pivOf v ≤ v.e := by
    intro v hv hc
    have hst := (word_facts hd Q ε h p x hx hr hv).2
    unfold WWord.StPos at hst
    unfold pivOf
    cases hv' : v.st <;> simp [hv', WSt.cdPiv] at hc hst ⊢
    exact hst
  cases k with
  | inl k₁ =>
    cases k' with
    | inl k₂ =>
      have hv₁ := (hmemS k₁).1
      have hv₂ := (hmemS k₂).1
      have hsame : ((sideIncs (words r.work)).get k₁).1 = ((sideIncs (words r.work)).get k₂).1 := by
        by_contra hdiff
        have h1 := word_facts hd Q ε h p x hx hr hv₁
        have h2 := word_facts hd Q ε h p x hx hr hv₂
        rcases words_sep L₀ p x w hR hg hfin hv₁ hv₂ hdiff with hlt | hlt
        · simp only [wdOf] at hwd; omega
        · simp only [wdOf] at hwd; omega
      have hk : k₁ ≠ k₂ := fun he => hne (by rw [he])
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hk) with hlt | hlt
      · obtain ⟨he, hA⟩ := sideIncs_same (words r.work) hnd k₁.val k₂.val k₁.isLt k₂.isLt hlt hsame
        refine ⟨k₁, by rw [← he]; exact k₂.isLt, hA, Or.inl ⟨rfl, ?_⟩⟩
        congr 1; exact Fin.ext he
      · obtain ⟨he, hA⟩ := sideIncs_same (words r.work) hnd k₂.val k₁.val k₂.isLt k₁.isLt hlt
          hsame.symm
        refine ⟨k₂, by rw [← he]; exact k₁.isLt, hA, Or.inr ⟨?_, rfl⟩⟩
        congr 1; exact Fin.ext he
    | inr k₂ =>
      exfalso
      have hv₁ := (hmemS k₁).1
      have hv₂ := (hmemD k₂).1
      have hdiff : ((sideIncs (words r.work)).get k₁).1 ≠ (dirIncs (words r.work)).get k₂ := by
        intro he
        have := (hmemS k₁).2
        rw [he] at this
        have h2 := (hmemD k₂).2
        rw [this] at h2
        exact Bool.false_ne_true h2
      have h1 := word_facts hd Q ε h p x hx hr hv₁
      have hp := hpivD _ hv₂ (hmemD k₂).2
      simp only [wdOf] at hwd
      rcases words_sep L₀ p x w hR hg hfin hv₁ hv₂ hdiff with hlt | hlt <;> omega
  | inr k₁ =>
    cases k' with
    | inl k₂ =>
      exfalso
      have hv₁ := (hmemD k₁).1
      have hv₂ := (hmemS k₂).1
      have hdiff : (dirIncs (words r.work)).get k₁ ≠ ((sideIncs (words r.work)).get k₂).1 := by
        intro he
        have := (hmemS k₂).2
        rw [← he] at this
        have h2 := (hmemD k₁).2
        rw [this] at h2
        exact Bool.false_ne_true h2
      have h2 := word_facts hd Q ε h p x hx hr hv₂
      have hp := hpivD _ hv₁ (hmemD k₁).2
      simp only [wdOf] at hwd
      rcases words_sep L₀ p x w hR hg hfin hv₁ hv₂ hdiff with hlt | hlt <;> omega
    | inr k₂ =>
      exfalso
      have hv₁ := (hmemD k₁).1
      have hv₂ := (hmemD k₂).1
      have hp₁ := hpivD _ hv₁ (hmemD k₁).2
      have hp₂ := hpivD _ hv₂ (hmemD k₂).2
      simp only [wdOf] at hwd
      by_cases hsame : (dirIncs (words r.work)).get k₁ = (dirIncs (words r.work)).get k₂
      · have hdnd : (dirIncs (words r.work)).Nodup := hnd.filter _
        have := (List.Nodup.get_inj_iff hdnd).mp hsame
        exact hne (by rw [this])
      · rcases words_sep L₀ p x w hR hg hfin hv₁ hv₂ hsame with hlt | hlt <;> omega

theorem outputs_ch {w : Word d x.t} {j : ℕ} {s : Fin d} {lab : RowD}
    (hlab : lab ∈ D4.outputs x w j s) : lab.ch ≠ .fore ∧ lab.ch ≠ .stop := by
  unfold D4.outputs at hlab
  obtain ⟨path, _, hl⟩ := List.mem_flatMap.mp hlab
  rcases List.mem_cons.mp hl with rfl | hl
  · simp [D4.vacant]
  · obtain ⟨q, _, hl⟩ := List.mem_flatMap.mp hl
    rcases List.mem_cons.mp hl with rfl | hl
    · simp
    · obtain ⟨⟨e, test⟩, _, hl⟩ := List.mem_filterMap.mp hl
      by_cases hqe : q = e
      · simp [hqe] at hl
      · simp only [hqe, ↓reduceIte, Option.some.injEq] at hl
        subst hl
        simp

/-- The slots of the side options are the joint images of `js`. -/
theorem slot_joint (_hx : OK (L₀).K ε p x) {w : Word d x.t} {r : Replay d x.t}
    (hr : r ∈ P7.residual L₀ p x w) {js : List (Option ℕ)}
    (hjs : js ∈ P7.images x w r.src (words r.work)) :
    ∃ β : D3.Beta d x.t, ∀ (k : Fin (sideIncs (words r.work)).length) (q : D4.Inc d),
      q ∈ optList x w r js (.inl k) →
        q.1.slot = D8.imageSlot x w r.src β ((sideIncs (words r.work)).get k).2.2 := by
  have hfin : r ∈ finals L₀ p x (permanents x.P w) := (List.mem_filter.mp hr).1
  obtain ⟨β, _, hβ⟩ := Finset.mem_image.mp hjs
  have hf : ∀ u ∈ words r.work, u.st.unfinished = false := by
    have hu := D3.finished L₀ p x _ r hfin
    intro u hu'
    have hu'' : Item.wd u ∈ r.work := by
      unfold words at hu'
      obtain ⟨it, hit, he⟩ := List.mem_filterMap.mp hu'
      cases it with
      | wd v' => simp only [Option.some.injEq] at he; subst he; exact hit
      | ob => simp at he
    have := List.any_eq_false.mp hu _ hu''
    simpa [Item.isUnf] using this
  have hjs' : js = (sideIncs (words r.work)).map (fun z => D8.imageSlot x w r.src β z.2.2) := by
    rw [← hβ, P7.joint, leaves_eq _ hf, List.map_map]
    rfl
  refine ⟨β, fun k q hq => ?_⟩
  have hsl : q.1.slot = js.getD k none := by
    simp only [optList, List.mem_filter, decide_eq_true_eq] at hq
    exact hq.2
  rw [hsl, hjs', List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem k.isLt]
  rfl

/-- A matrix row of one side vanishes when its input is a dart at a node of the other side. -/
theorem entry_zero {w : Word d x.t} {i : D6.Index d x.t} {q : D4.Inc d} (hm : q.1.ch = .mat)
    {y : x.V} (hy : inRow x q ∈ SC.Cover.incTags x.P.GS y)
    (hsep : ∀ n sdef, ∀ z ∈ SC.Proj.nodes (D8.layout x K₀ (D8.slot x w i n) sdef),
      D8.zVD (D8.slot x w i n) z ≠ y ∧ ¬ x.P.GS.Adj (D8.zVD (D8.slot x w i n) z) y ∧
        Disjoint (SC.Cover.incTags x.P.GS (D8.zVD (D8.slot x w i n) z))
          (SC.Cover.incTags x.P.GS y)) :
    ∀ n sdef, ∀ z ∈ SC.Proj.nodes (D8.layout x K₀ (D8.slot x w i n) sdef),
      D8.arm x (D8.slot x w i n) z = some (D4.mainLeg q.1) →
      ∀ (η : Ω L₀ p x) pm R, D8.output L₀ p x η (changeInc L₀ p x w η i q).1 (D8.slot x w i n)
        (D8.terminals x K₀ (D8.slot x w i n) sdef) z pm R = 0 := by
  intro n sdef z hz _ η pm R
  set D := D8.slot x w i n
  refine output_mat_zero L₀ p x η _ D _ z pm R hm ?_ ?_
  · intro hQ
    exact Finset.disjoint_left.mp (hsep n sdef z hz).2.2 hQ hy
  · intro γ hγ heq
    have hγL : γ ∈ SC.Proj.leaves (D8.layout x K₀ D sdef) := (Finset.mem_filter.mp hγ).1
    have hγ_ne : γ ≠ [] := by
      intro hnil; subst hnil
      cases hlay : D8.layout x K₀ D sdef with
      | leaf => rw [hlay] at hz; simp [SC.Proj.nodes] at hz
      | node c => rw [hlay] at hγL; simp [SC.Proj.leaves] at hγL
    have hpar := leaf_parent _ γ hγL hγ_ne
    have hsp := hsep n sdef _ hpar
    have hocc : D8.occEdgeD D γ = (D8.zVD D γ, D8.zVD D γ.dropLast) := by
      simp [D8.occEdgeD, hγ_ne]
    change D8.occEdgeD D γ = inRow x q at heq
    rw [hocc] at heq
    rw [← heq] at hy
    have hy' := (Finset.mem_filter.mp hy).2
    rcases hy'.2 with h1 | h2
    · exact hsp.2.1 (h1 ▸ hy'.1.symm)
    · exact hsp.1 h2

/-- The common data of the two rows of an `O` pair. -/
theorem pair_rows (hx : OK (L₀).K ε p x) {w : Word d x.t} (hw : x.P.live w)
    {r : Replay d x.t} (hr : r ∈ P7.residual L₀ p x w) {js : List (Option ℕ)}
    (k : Fin (sideIncs (words r.work)).length) {q : D4.Inc d}
    (hq : q ∈ optList x w r js (.inl k)) (hf : q.1.ch ≠ .fore) :
    ∃ win : D6.Window d x.t, ∃ j s, q.1 ∈ D4.outputs x w j s ∧ q.2.nm.isSome = true ∧
      D6.index x (recOf x (P7.slot0 hd) r (.inl k)) q = some (.inl win) := by
  obtain ⟨s₁, win₁, _, _, hlab₁, hann₁, _, hix₁, _, _, _⟩ := side_data hd Q ε h p x hx hw hr k hq
  refine ⟨win₁, ((sideIncs (words r.work)).get k).2.2.piv, s₁, ?_, by rw [hann₁]; rfl, hix₁⟩
  unfold labelsAt at hlab₁
  rcases List.mem_cons.mp hlab₁ with h1 | h1
  · rw [h1] at hf; simp [D4.vacant] at hf
  · exact h1

theorem pair_case (hx : OK (L₀).K ε p x) {w : Word d x.t} (hw : x.P.live w)
    {r : Replay d x.t} (hr : r ∈ P7.residual L₀ p x w) {js : List (Option ℕ)}
    (hjs : js ∈ P7.images x w r.src (words r.work)) (σ : Finset x.V) (u φ : D8.Dart x → ℝ)
    (k : Fin (sideIncs (words r.work)).length) (hk1 : k.val + 1 < (sideIncs (words r.work)).length)
    (hA : ((sideIncs (words r.work)).get k).2.1 = .oA)
    {q₁ q₂ : D4.Inc d} (hq₁ : q₁ ∈ optList x w r js (.inl k))
    (hq₂ : q₂ ∈ optList x w r js (.inl ⟨k.val + 1, hk1⟩))
    (hnp : ¬ D4.pairOK x ((sideIncs (words r.work)).get k).2.2
      ((sideIncs (words r.work)).get ⟨k.val + 1, hk1⟩).2.2 q₁.1 q₂.1) :
    optVal L₀ p x w (P7.slot0 hd) σ r u φ (.inl k) q₁ = 0 ∨
      optVal L₀ p x w (P7.slot0 hd) σ r u φ (.inl ⟨k.val + 1, hk1⟩) q₂ = 0 := by
  obtain ⟨s₁, _, hpiv₁, _, hlab₁, _, _, _, _, _, _⟩ := side_data hd Q ε h p x hx hw hr k hq₁
  obtain ⟨s₂, _, _, _, hlab₂, _, _, _, _, _, _⟩ :=
    side_data hd Q ε h p x hx hw hr ⟨k.val + 1, hk1⟩ hq₂
  obtain ⟨β, hβ⟩ := slot_joint hd Q ε h p x hx hr hjs
  have hsl₁ := hβ k q₁ hq₁
  have hsl₂ := hβ ⟨k.val + 1, hk1⟩ q₂ hq₂
  have hc1 : ((sideIncs (words r.work)).get k).2.2.piv =
      ((sideIncs (words r.work)).get ⟨k.val + 1, hk1⟩).2.2.piv →
      (((sideIncs (words r.work)).get k).2.2.lab =
        ((sideIncs (words r.work)).get ⟨k.val + 1, hk1⟩).2.2.lab ↔ q₁.1.slot = q₂.1.slot) := by
    intro hp
    rw [hsl₁, hsl₂]
    exact (slot_iff x w r.src β hp (by have := mem_Icc.mp hpiv₁; omega)).symm
  have hfore : ∀ {i : ℕ} {s : Fin d} {lab : RowD}, lab ∈ labelsAt x w i s → lab.ch = .fore →
      lab.site = none ∧ D4.demand lab = false := by
    intro i s lab hl hc
    unfold labelsAt at hl
    rcases List.mem_cons.mp hl with rfl | hl
    · simp [D4.vacant, D4.demand]
    · exact absurd hc (outputs_ch x hl).1
  by_cases hf₁ : q₁.1.ch = .fore
  · exfalso; apply hnp
    obtain ⟨hs, hd'⟩ := hfore hlab₁ hf₁
    refine ⟨hc1, fun h1 _ => by rw [hd'] at h1; exact absurd h1 (by simp), fun i hi => ?_⟩
    rw [hs] at hi; simp at hi
  by_cases hf₂ : q₂.1.ch = .fore
  · exfalso; apply hnp
    obtain ⟨hs, hd'⟩ := hfore hlab₂ hf₂
    refine ⟨hc1, fun _ h2 => by rw [hd'] at h2; exact absurd h2 (by simp), fun i _ j hj => ?_⟩
    rw [hs] at hj; simp at hj
  obtain ⟨win₁, j₁, t₁, hout₁, hnm₁, hix₁⟩ := pair_rows hd Q ε h p x hx hw hr k hq₁ hf₁
  obtain ⟨win₂, j₂, t₂, hout₂, hnm₂, hix₂⟩ := pair_rows hd Q ε h p x hx hw hr _ hq₂ hf₂
  have hch₁ := outputs_ch x hout₁
  have hch₂ := outputs_ch x hout₂
  by_cases R₁ : Real hd Q ε h p x w (.inl win₁) q₁
  swap
  · left
    refine optVal_unreal hd Q ε h p x σ u φ k q₁ hch₁ hnm₁ fun i hi => ?_
    rw [Option.some.inj (hi.symm.trans hix₁)]
    exact R₁
  by_cases R₂ : Real hd Q ε h p x w (.inl win₂) q₂
  swap
  · right
    refine optVal_unreal hd Q ε h p x σ u φ _ q₂ hch₂ hnm₂ fun i hi => ?_
    rw [Option.some.inj (hi.symm.trans hix₂)]
    exact R₂
  obtain ⟨n₁, sdef₁, z₁, hz₁, harm₁⟩ := R₁
  obtain ⟨n₂, sdef₂, z₂, hz₂, harm₂⟩ := R₂
  have hsep := pair_sep hd Q ε h p x hx hw hr hjs k hk1 hA hq₁ hq₂ hix₁ hix₂ sdef₁ sdef₂ hz₁ hz₂
  obtain ⟨hsite₁, hph₁, hax₁, _, _, _⟩ := realized_site x w hout₁ harm₁
  obtain ⟨hsite₂, hph₂, hax₂, _, _, _⟩ := realized_site x w hout₂ harm₂
  exfalso; apply hnp
  refine ⟨hc1, ?_, ?_⟩
  · intro hd₁ hd₂ htag
    simp only [D4.demand, decide_eq_true_eq] at hd₁ hd₂
    rcases hd₁ with hc₁ | hc₁ <;> rcases hd₂ with hc₂ | hc₂
    · rw [hph₁ hc₁, hph₂ hc₂] at htag
      simp only [Option.some.injEq, Nat.pair_eq_pair] at htag
      exact hsep.1 (vEnc_inj' x htag.2)
    · obtain ⟨q', _, ht'⟩ := hax₂ hc₂
      rw [hph₁ hc₁, ht'] at htag
      simp [Nat.pair_eq_pair] at htag
    · obtain ⟨q', _, ht'⟩ := hax₁ hc₁
      rw [ht', hph₂ hc₂] at htag
      simp [Nat.pair_eq_pair] at htag
    · obtain ⟨q₁', hq₁', ht₁⟩ := hax₁ hc₁
      obtain ⟨q₂', hq₂', ht₂⟩ := hax₂ hc₂
      rw [ht₁, ht₂] at htag
      simp only [Option.some.injEq, Nat.pair_eq_pair, true_and] at htag
      have := dart_inj' x htag
      subst this
      exact Finset.disjoint_left.mp hsep.2.2 hq₁' hq₂'
  · intro i hi j hj
    rw [hsite₁] at hi
    rw [hsite₂] at hj
    simp only [Option.mem_def, Option.some.injEq] at hi hj
    subst hi hj
    refine ⟨fun he => hsep.1 (vEnc_inj' x he), ?_⟩
    rw [ConcreteC.vDec_vEnc, ConcreteC.vDec_vEnc]
    exact hsep.2.1

theorem match_case (hx : OK (L₀).K ε p x) {w : Word d x.t} (hw : x.P.live w)
    {r : Replay d x.t} (hr : r ∈ P7.residual L₀ p x w) {js : List (Option ℕ)}
    (hjs : js ∈ P7.images x w r.src (words r.work)) (σ : Finset x.V) (u φ : D8.Dart x → ℝ)
    (k : Fin (sideIncs (words r.work)).length) (hk1 : k.val + 1 < (sideIncs (words r.work)).length)
    (hA : ((sideIncs (words r.work)).get k).2.1 = .oA)
    {q₁ q₂ : D4.Inc d} (hq₁ : q₁ ∈ optList x w r js (.inl k))
    (hq₂ : q₂ ∈ optList x w r js (.inl ⟨k.val + 1, hk1⟩))
    (hm₁ : q₁.1.ch = .mat) (hm₂ : q₂.1.ch = .mat)
    (hio : inRow x q₁ = outRow x q₂ ∨ inRow x q₂ = outRow x q₁) :
    optVal L₀ p x w (P7.slot0 hd) σ r u φ (.inl k) q₁ = 0 ∨
      optVal L₀ p x w (P7.slot0 hd) σ r u φ (.inl ⟨k.val + 1, hk1⟩) q₂ = 0 := by
  have hf₁ : q₁.1.ch ≠ .fore := by rw [hm₁]; simp
  have hf₂ : q₂.1.ch ≠ .fore := by rw [hm₂]; simp
  obtain ⟨win₁, j₁, t₁, hout₁, hnm₁, hix₁⟩ := pair_rows hd Q ε h p x hx hw hr k hq₁ hf₁
  obtain ⟨win₂, j₂, t₂, hout₂, hnm₂, hix₂⟩ := pair_rows hd Q ε h p x hx hw hr _ hq₂ hf₂
  have hch₁ := outputs_ch x hout₁
  have hch₂ := outputs_ch x hout₂
  by_cases R₁ : Real hd Q ε h p x w (.inl win₁) q₁
  swap
  · left
    refine optVal_unreal hd Q ε h p x σ u φ k q₁ hch₁ hnm₁ fun i hi => ?_
    rw [Option.some.inj (hi.symm.trans hix₁)]
    exact R₁
  by_cases R₂ : Real hd Q ε h p x w (.inl win₂) q₂
  swap
  · right
    refine optVal_unreal hd Q ε h p x σ u φ _ q₂ hch₂ hnm₂ fun i hi => ?_
    rw [Option.some.inj (hi.symm.trans hix₂)]
    exact R₂
  obtain ⟨n₁, sdef₁, z₁, hz₁, harm₁⟩ := R₁
  obtain ⟨n₂, sdef₂, z₂, hz₂, harm₂⟩ := R₂
  obtain ⟨_, _, _, hmat₁, _, _⟩ := realized_site x w hout₁ harm₁
  obtain ⟨_, _, _, hmat₂, _, _⟩ := realized_site x w hout₂ harm₂
  obtain ⟨o₁, ho₁, hd₁, _⟩ := hmat₁ hm₁
  obtain ⟨o₂, ho₂, hd₂, _⟩ := hmat₂ hm₂
  have hout₁' : outRow x q₁ = o₁ := by unfold outRow; rw [hd₁, undart_dart']
  have hout₂' : outRow x q₂ = o₂ := by unfold outRow; rw [hd₂, undart_dart']
  rcases hio with hio | hio
  · left
    refine optVal_zero hd Q ε h p x σ u φ k q₁ hch₁ hnm₁ fun i hi => ?_
    rw [Option.some.inj (hi.symm.trans hix₁)]
    refine entry_zero hd Q ε h p x hm₁ (y := D8.zVD (D8.slot x w (.inl win₂) n₂) z₂)
      (by rw [hio, hout₂']; exact ho₂) fun n sdef z hz => ?_
    exact pair_sep hd Q ε h p x hx hw hr hjs k hk1 hA hq₁ hq₂ hix₁ hix₂ sdef sdef₂ hz hz₂
  · right
    refine optVal_zero hd Q ε h p x σ u φ _ q₂ hch₂ hnm₂ fun i hi => ?_
    rw [Option.some.inj (hi.symm.trans hix₂)]
    refine entry_zero hd Q ε h p x hm₂ (y := D8.zVD (D8.slot x w (.inl win₁) n₁) z₁)
      (by rw [hio, hout₁']; exact ho₁) fun n sdef z hz => ?_
    have := pair_sep hd Q ε h p x hx hw hr hjs k hk1 hA hq₁ hq₂ hix₁ hix₂ sdef₁ sdef hz₁ hz
    exact ⟨fun he => this.1 he.symm, fun ha => this.2.1 ha.symm, this.2.2.symm⟩

/-- **6g5 `Protection` holds.** -/
theorem protection_proof : Protection hd Q ε h p x := by
  classical
  intro hx w hw r hr σ _ js hjs u _ φ
  unfold ChoiceSumF ChoiceSum ChoiceSumP
  refine choiceSumP_eq_of_vanish _ _ _ _ _ _ _ fun J π c hA hnot => ?_
  suffices hz : ∃ k, optVal L₀ p x w (P7.slot0 hd) σ r u φ k
      ((optList x w r js k).get (c k)) = 0 by
    obtain ⟨k, hk⟩ := hz
    exact Finset.prod_eq_zero (Finset.mem_univ k) hk
  by_cases hP : pairOKc x w c
  · have hex : ∃ k, ∃ hk : k ∈ J, sameWd x r k (π ⟨k, hk⟩).1 := by
      by_contra hno
      push Not at hno
      exact hnot ⟨hP, fun k hk => hno k hk⟩
    obtain ⟨k, hk, hsw⟩ := hex
    have hio := hA.2.2 k hk
    have hmk := (hA.1 k).mp hk
    have hmk' := (hA.1 (π ⟨k, hk⟩).1).mp (π ⟨k, hk⟩).2
    generalize (π ⟨k, hk⟩).1 = k' at hio hmk' hsw
    obtain ⟨kA, hk1, hAo, hcase⟩ := sameWd_pair hd Q ε h p x hx hr hsw
    have hmat : ∀ {k₀ : Inc r} (o : Fin (optList x w r js k₀).length),
        isMatRow ((optList x w r js k₀).get o) = true →
          ((optList x w r js k₀).get o).1.ch = .mat := fun o h => of_decide_eq_true h
    rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rcases match_case hd Q ε h p x hx hw hr hjs σ u φ kA hk1 hAo (List.get_mem _ _)
        (List.get_mem _ _) (hmat _ hmk) (hmat _ hmk') (Or.inl hio) with h0 | h0
      · exact ⟨_, h0⟩
      · exact ⟨_, h0⟩
    · rcases match_case hd Q ε h p x hx hw hr hjs σ u φ kA hk1 hAo (List.get_mem _ _)
        (List.get_mem _ _) (hmat _ hmk') (hmat _ hmk) (Or.inr hio) with h0 | h0
      · exact ⟨_, h0⟩
      · exact ⟨_, h0⟩
  · unfold pairOKc at hP
    push Not at hP
    obtain ⟨kA, hk1, hAo, hnp⟩ := hP
    rcases pair_case hd Q ε h p x hx hw hr hjs σ u φ kA hk1 hAo (List.get_mem _ _)
      (List.get_mem _ _) hnp with h0 | h0
    · exact ⟨_, h0⟩
    · exact ⟨_, h0⟩

end Piece

end CritFPTAS.CA1V2J.P7K.S6.G
end
