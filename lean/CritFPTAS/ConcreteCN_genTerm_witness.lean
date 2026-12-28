import CritFPTAS.ConcreteCDefs

/-!
# ConcreteC node `genTerm_witness` (proof, sorry-free)

Non-vacuity, nontrivial side (`CONCRETEC-design.md` §6; `ConcreteCNodes.lean:154`): `K0` (`d6phi2N_ok_satisfiable.lean:33`),
a 1-slot path of length `633` (pattern of `d6phi4Defs.lean:212`), two `U2` original words reduced via `rowC0`/`sM`
(pattern of `SCWordsNV.lean:55`), and one record with a nonempty stretch and one physical `D` row whose leg lies in
both `main` and `succSlot` (self-hit pattern of `d6phi2N_selfhit_instance.lean:53`).
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.ConcreteC.N

open Finset
open CritFPTAS.SC.Phi
open CritFPTAS.SC.Phi.Filter (FGeom IsWalk)

namespace GenTermWitness

/-! ## 1. Path problem of degree 1 (`d = 1`, `N = 633`) -/

private def pathG (N : ℕ) : SimpleGraph (Fin (N + 1)) where
  Adj a b := a.val + 1 = b.val ∨ b.val + 1 = a.val
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun a h => by rcases h with h | h <;> omega⟩

private instance pathG_dec (N : ℕ) : DecidableRel (pathG N).Adj := fun a b =>
  inferInstanceAs (Decidable (a.val + 1 = b.val ∨ b.val + 1 = a.val))

private def fwd (N : ℕ) (v : Fin (N + 1)) : Option (Fin (N + 1)) :=
  if h : v.val + 1 < N + 1 then some ⟨v.val + 1, h⟩ else none

private def bwd (N : ℕ) (v : Fin (N + 1)) : Option (Fin (N + 1)) :=
  if h : 1 ≤ v.val then some ⟨v.val - 1, by omega⟩ else none

private def nxt (N : ℕ) (v : Fin (N + 1)) : Option (Fin (N + 1)) → Option (Fin (N + 1))
  | none => if v.val = 0 then fwd N v else none
  | some x => if x.val + 1 = v.val then fwd N v else if v.val + 1 = x.val then bwd N v else none

private theorem nxt_adj {N : ℕ} {v u : Fin (N + 1)} {p : Option (Fin (N + 1))}
    (h : nxt N v p = some u) : (pathG N).Adj v u ∧ p ≠ some u := by
  rcases p with _ | x
  · simp only [nxt, fwd] at h
    split_ifs at h with h1 h2
    · cases h; exact ⟨Or.inl rfl, by simp⟩
  · simp only [nxt, fwd, bwd] at h
    split_ifs at h with h1 h2 h3 h4
    · cases h
      refine ⟨Or.inl rfl, fun he => ?_⟩
      have := congrArg (Option.map Fin.val) he
      simp at this; omega
    · cases h
      refine ⟨Or.inr (by simp; omega), fun he => ?_⟩
      have := congrArg (Option.map Fin.val) he
      simp at this; omega

/-- Directed path problem on `0 → 1 → ⋯ → N` with `d = 1` slot (`d6phi4Defs.lean:212`). -/
private def pathP1 (N : ℕ) : DirectedProblem (Fin (N + 1)) 1 where
  G := pathG N
  decAdj := pathG_dec N
  S := univ
  root := 0
  root_mem := mem_univ _
  slots := fun v p _ => nxt N v p
  slot_adj := fun _ _ _ _ h => nxt_adj h
  slot_inj := fun _ _ j k _ _ _ => Subsingleton.elim j k
  slot_cover := by
    intro v p u _ hadj hpu hroot hpred
    refine ⟨⟨0, Nat.zero_lt_one⟩, ?_⟩
    rcases p with _ | x
    · have hv : v = 0 := hroot rfl
      subst hv
      have hu : u.val = 1 := by
        rcases hadj with h | h
        · simpa using h.symm
        · simp at h
      simp only [nxt, fwd]
      rw [if_pos (by simp), dif_pos (by have := u.isLt; simp; omega)]
      congr 1; exact Fin.ext (by simp [hu])
    · have hx := hpred x rfl
      have hne : x.val ≠ u.val := fun h => hpu (by rw [Fin.ext h])
      simp only [nxt, fwd, bwd]
      rcases hx with hx | hx <;> rcases hadj with hu | hu
      · omega
      · rw [if_neg (by omega), if_pos (by omega), dif_pos (by omega)]
        congr 1; exact Fin.ext (by simp; omega)
      · rw [if_pos (by omega), dif_pos (by have := u.isLt; omega)]
        congr 1; exact Fin.ext (by simp; omega)
      · omega

private def wC1 (t : ℕ) : Word 1 t := fun _ => (1, ⟨0, Nat.zero_lt_one⟩)

private theorem bareRun_wC1 (N : ℕ) :
    ∀ s (hs : s ≤ N), (pathP1 N).bareRun (wC1 s) =
      some ⟨Finset.Iic ⟨s, by omega⟩, ⟨s, by omega⟩,
        if h : s = 0 then none else some ⟨s - 1, by omega⟩⟩
  | 0, _ => by
      have hIic0 : Finset.Iic (⟨0, Nat.succ_pos N⟩ : Fin (N + 1)) = {0} := by
        ext x
        simp only [mem_Iic, mem_singleton, Fin.le_iff_val_le_val, Fin.ext_iff]
        change x.val ≤ 0 ↔ x.val = 0
        omega
      simp only [DirectedProblem.bareRun, pathP1, ↓reduceDIte, hIic0]
      rfl
  | s + 1, hs => by
      have ih := bareRun_wC1 N s (by omega)
      change ((pathP1 N).bareRun (wC1 s)).bind
        (fun bs => (pathP1 N).bareStep bs (1, ⟨0, Nat.zero_lt_one⟩)) = _
      rw [ih, Option.bind_some]
      have hnxt : nxt N ⟨s, by omega⟩ (if h : s = 0 then none else some ⟨s - 1, by omega⟩) =
          some ⟨s + 1, by omega⟩ := by
        by_cases h0 : s = 0
        · subst h0
          simp only [↓reduceDIte, nxt, fwd, ↓reduceIte]
          rw [dif_pos (by omega)]
        · rw [dif_neg h0]
          simp only [nxt, fwd, Nat.sub_add_cancel (Nat.pos_of_ne_zero h0), ↓reduceIte]
          rw [dif_pos (by omega)]
      have hnv : (⟨s + 1, by omega⟩ : Fin (N + 1)) ∉ Finset.Iic (⟨s, by omega⟩ : Fin (N + 1)) := by
        simp only [mem_Iic, Fin.le_iff_val_le_val]
        omega
      have hIicS : insert (⟨s + 1, by omega⟩ : Fin (N + 1))
          (Finset.Iic (⟨s, by omega⟩ : Fin (N + 1))) =
          Finset.Iic (⟨s + 1, by omega⟩ : Fin (N + 1)) := by
        ext x
        simp only [mem_insert, mem_Iic, Fin.ext_iff, Fin.le_iff_val_le_val]
        omega
      simp only [DirectedProblem.bareStep, pathP1, Equiv.Perm.one_apply, hnxt, mem_univ, hnv,
        not_false_eq_true, and_self, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        ↓reduceDIte, Nat.add_sub_cancel, hIicS]

private theorem bareRun_wC1_isSome (N : ℕ) : ((pathP1 N).bareRun (wC1 N)).isSome = true := by
  rw [bareRun_wC1 N N le_rfl]; rfl

private theorem bareVtx_wC1 {N s : ℕ} (hs : s ≤ N) :
    SCB25.bareVtx (pathP1 N) (wC1 N) s = ⟨s, by omega⟩ := by
  unfold SCB25.bareVtx
  rw [dif_pos hs]
  have hwp : SCB25.wordPref (wC1 N) s hs = wC1 s := rfl
  rw [hwp, bareRun_wC1 N s hs]

private theorem missBare_wC1 (N : ℕ) : SCB25.missBare (pathP1 N) (wC1 N) = ∅ := by
  ext i
  simp only [SCB25.missBare, mem_filter, mem_Icc, notMem_empty, iff_false, not_and, not_exists]
  intro hi j
  have hiN : i ≤ N := by omega
  have hi1N : i - 1 ≤ N := by omega
  rw [bareVtx_wC1 hiN, bareVtx_wC1 hi1N]
  have hnxt : nxt N ⟨i, by omega⟩ (some ⟨i - 1, by omega⟩) = some ⟨i + 1, by omega⟩ := by
    simp only [nxt, fwd, Nat.sub_add_cancel hi.1, ↓reduceIte]
    rw [dif_pos (by omega)]
  simp [pathP1, hnxt]

private theorem not_identP_wC1 (N : ℕ) {i j : ℕ} (hi : i ≤ N) (hj : j ≤ N) :
    ¬ identP (pathP1 N).GS (SCB25.bareVtx (pathP1 N) (wC1 N)) i j := by
  rintro ⟨hne, (⟨hlag, hadj⟩ | ⟨x, hix, hjx, hmid⟩)⟩
  · rw [bareVtx_wC1 hi, bareVtx_wC1 hj] at hadj
    rcases hadj.1 with h | h <;> dsimp at h <;> omega
  · rw [bareVtx_wC1 hi] at hix
    rw [bareVtx_wC1 hj] at hjx
    rcases hix.1 with h1 | h1 <;> rcases hjx.1 with h2 | h2 <;> dsimp at h1 h2
    · exact hne (by omega)
    · apply hmid; left
      refine ⟨by omega, ?_⟩
      rw [bareVtx_wC1 (s := i + 1) (by omega)]
      exact Fin.ext (by dsimp; omega)
    · apply hmid; right
      refine ⟨by omega, ?_⟩
      rw [bareVtx_wC1 (s := j + 1) (by omega)]
      exact Fin.ext (by dsimp; omega)
    · exact hne (by omega)

private theorem permBare_wC1 (N : ℕ) : SCB25.permBare (pathP1 N) (wC1 N) = {0, N} := by
  unfold SCB25.permBare PermOf
  rw [missBare_wC1, union_empty]
  have hf : (range (N + 1)).filter (fun i =>
      ((range (N + 1)).filter (identP (pathP1 N).GS (SCB25.bareVtx (pathP1 N) (wC1 N)) i)).Nonempty)
      = ∅ := by
    rw [filter_eq_empty_iff]
    intro i hi hne
    obtain ⟨j, hj⟩ := hne
    rw [mem_filter] at hj
    exact not_identP_wC1 N (Nat.lt_succ_iff.mp (mem_range.mp hi))
      (Nat.lt_succ_iff.mp (mem_range.mp hj.1)) hj.2
  rw [hf, union_empty]

/-! ## 2. D6a initial and final configurations (`g = 105`, `c₁ = 1`, `d = 1`) -/

private def u1 : WWord 1 := ⟨⟨211, 211, 1, 1, 1, 0, 0, 0, 0, 0, [], []⟩, .U2 211 .F, false⟩
private def u2 : WWord 1 := ⟨⟨422, 422, 1, 1, 1, 0, 0, 0, 0, 0, [], []⟩, .U2 422 .F, false⟩
private def w1W : WWord 1 := ⟨⟨211, 211, 1, 1, 1, 0, 0, 0, 1, 0, [.rowC0, .sM], []⟩, .CD 211, false⟩
private def w2W : WWord 1 := ⟨⟨422, 422, 1, 1, 1, 0, 0, 0, 1, 0, [.rowC0, .sM], []⟩, .CD 422, false⟩

private def src0 : List (Item 1) := [.ob 0 0 [], .wd u1, .wd u2, .ob 633 633 []]
private def mid0 : List (Item 1) := [.ob 0 0 [], .wd u1, .wd w2W, .ob 633 633 []]
private def f0 : List (Item 1) := [.ob 0 0 [], .wd w1W, .wd w2W, .ob 633 633 []]

private theorem src0_init : InitOK N2.K0.g N2.K0.c1WL src0 := by
  refine ⟨⟨0, 0, rfl⟩, ⟨633, 633, rfl⟩, ?_, ?_⟩
  · show GapRule 105 [.ob 0 0 [], .wd u1, .wd u2, .ob 633 633 []]
    simp only [GapRule]
    decide
  · intro it hit
    simp only [src0, List.mem_cons, List.not_mem_nil, or_false] at hit
    rcases hit with rfl | rfl | rfl | rfl
    · exact ⟨le_rfl, rfl⟩
    · exact ⟨rfl, by decide, rfl, by decide, by decide, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Or.inr rfl⟩
    · exact ⟨rfl, by decide, rfl, by decide, by decide, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Or.inr rfl⟩
    · exact ⟨le_rfl, rfl⟩

private theorem mid0_mem_step : some mid0 ∈ step 105 src0 := by
  have hunf : unfinishedAny src0 = true := rfl
  have hfoc : focus src0 = some ([.ob 0 0 []], .wd u1, u2, .ob 633 633 [], []) := rfl
  unfold step
  rw [if_pos hunf, hfoc]
  simp only [stageAt, doChain, u2, w2W, mid0, List.append_assoc, List.cons_append, List.nil_append,
    List.map_cons, Option.map_some, List.mem_cons, true_or]

private theorem f0_mem_step : some f0 ∈ step 105 mid0 := by
  have hunf : unfinishedAny mid0 = true := rfl
  have hfoc : focus mid0 = some ([], .ob 0 0 [], u1, .wd w2W, [.ob 633 633 []]) := rfl
  unfold step
  rw [if_pos hunf, hfoc]
  simp only [stageAt, doChain, u1, w1W, f0, List.append_assoc, List.cons_append, List.nil_append,
    List.map_cons, Option.map_some, List.mem_cons, true_or]

private theorem f0_mem_finals : some f0 ∈ finals N2.K0.g src0 := by
  have hpot : pot src0 = 4 := rfl
  show some f0 ∈ finals 105 src0
  unfold finals
  rw [hpot]
  show some f0 ∈ exec 105 (3 + 1) src0
  simp only [exec, if_pos (by rfl : unfinishedAny src0 = true)]
  refine List.mem_flatMap.mpr ⟨some mid0, mid0_mem_step, ?_⟩
  show some f0 ∈ exec 105 (2 + 1) mid0
  simp only [exec, if_pos (by rfl : unfinishedAny mid0 = true)]
  refine List.mem_flatMap.mpr ⟨some f0, f0_mem_step, ?_⟩
  show some f0 ∈ exec 105 (1 + 1) f0
  simp only [exec, if_neg (by decide : ¬ unfinishedAny f0 = true)]
  exact List.mem_singleton_self _

/-! ## 3. The concrete interval record and generator -/

private abbrev P0 : DirectedProblem (Fin (633 + 1)) 1 := pathP1 633
private abbrev w0 : Word 1 633 := wC1 633

private def v422 : Fin (633 + 1) := ⟨422, by omega⟩
private def v423 : Fin (633 + 1) := ⟨423, by omega⟩
private def v424 : Fin (633 + 1) := ⟨424, by omega⟩
private def A0 : List (Fin (633 + 1)) := [v422, v423, v424]

private def r0 : RowD :=
  { pos := 422, ch := .phys, term := .static, alt := none, traj := 2, rho := 0, qry := 0,
    tgt := some 422, legs := [A0.map vEnc] }

private def rx0 : RowX 1 := ⟨0, 422, false, .dstr 422, some 0, none, none, []⟩

private def base0 : IRec 1 :=
  ⟨[w1W.toRec], [211], w2W.toRec, .D, 422, ⟨0, Nat.zero_lt_one⟩, [r0], 0, (2, 0, 0), 0, false⟩

private def I0 : IRec2 1 := ⟨base0, [rx0]⟩

private def Gn0 : UnivGen 1 := ⟨{src0}, fun _ => {I0}⟩

private abbrev R0 : Finset (IRec2 1) := {I0}

private theorem vEnc_inj : Function.Injective (vEnc (V := Fin (633 + 1))) := fun a b h =>
  (Fintype.equivFin (Fin (633 + 1))).injective (Fin.ext h)

private theorem legsEdgeCount_r0 : legsEdgeCount r0 = 2 := by
  unfold legsEdgeCount
  simp only [r0, A0, List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, legEdges, List.tail_cons, List.zip_cons_cons, List.zip_nil_right,
    List.toFinset_cons, List.toFinset_nil]
  apply Finset.card_pair
  intro h
  rw [Sym2.eq_iff] at h
  rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
  · exact absurd (vEnc_inj h1) (by decide)
  · exact absurd (vEnc_inj h1) (by decide)

private theorem fromFinal_I0 : I0.base.FromFinal f0 := by
  refine ⟨rfl, [.ob 0 0 []], [.ob 633 633 []], [w1W], ?_, rfl, rfl, Or.inl ?_⟩
  · intro x hx
    simp only [List.mem_singleton] at hx
    subst hx
    exact ⟨211, rfl⟩
  · exact ⟨w2W, rfl, rfl, rfl, rfl, rfl⟩

private theorem pad_base0 : base0.pad N2.K0.toV1 = Icc 210 526 := by
  unfold IRec.pad padIv ell0
  rfl

private theorem wins_base0 : base0.wins = ∅ := by
  simp [IRec.wins, base0, r0, RowD.suppWin]

private theorem forb_base0 : base0.forb = ∅ := by
  simp [IRec.forb, base0, r0, RowD.forbWin]

private theorem tgts_base0 : base0.tgts = {422} := by
  simp [IRec.tgts, base0, r0]

private theorem implicit_base0 : base0.implicitShape = false := by
  simp [IRec.implicitShape, base0, r0, RowD.isStatic]

private theorem rowWord_r0 : base0.rowWord r0 = 422 := by
  simp [IRec.rowWord, base0, r0, w1W]

private theorem wf2_I0 : WF2 N2.K0 633 I0 := by
  refine ⟨rfl, by decide, by decide, ?_, Nat.zero_le _, ?_, ?_, ?_, ?_, ?_⟩
  · intro r hr
    simp only [I0, base0, List.mem_singleton] at hr
    subst hr
    exact legsEdgeCount_r0.symm
  · intro p hp hrd
    simp only [I0, base0, List.zip_cons_cons, List.zip_nil_right, List.mem_singleton] at hp
    subst hp
    simp [rx0] at hrd
  · intro h
    exact absurd h (by simp [I0, implicit_base0])
  · intro x hx
    simp only [I0, IRec.supp, pad_base0, wins_base0, tgts_base0, union_empty, mem_union, mem_Icc,
      mem_singleton] at hx
    rw [mem_range]
    omega
  · intro q hq
    simp only [I0, base0, List.zip_cons_cons, List.zip_nil_right, List.mem_singleton] at hq
    subst hq
    refine ⟨by simp [rx0, r0], by simp [rx0, r0], by simp [rx0, r0], by simp [rx0], ?_,
      by simp [rx0], ?_⟩
    · intro w hw
      simp only [rx0, OutK.dstr.injEq] at hw
      subst hw; rfl
    · exact rowWord_r0.symm
  · intro x hx y hy
    simp only [I0, List.mem_singleton] at hx hy
    subst hx hy; rfl

private theorem I0_mem_univ2 : I0 ∈ univ2 N2.K0 Gn0 633 := by
  classical
  unfold univ2
  rw [mem_filter]
  refine ⟨?_, ⟨src0, mem_singleton_self _, f0, f0_mem_finals, fromFinal_I0⟩, wf2_I0⟩
  refine mem_biUnion.mpr ⟨src0, mem_singleton_self _, mem_biUnion.mpr ⟨f0, ?_, mem_singleton_self _⟩⟩
  exact List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨some f0, f0_mem_finals, rfl⟩)

/-! ## 4. Validity v3 on `{I0}` -/

private theorem out_rx0 (r : ℕ) :
    (arrowView [rx0]).out (.inl r) = if r = 0 then .demand (.stretch 422) (.inl 0) else .none := by
  by_cases h0 : r = 0
  · subst h0; rfl
  · simp [arrowView, lookupR, rx0, Ne.symm h0, h0]

private theorem conv_rx0 : ConvRows [rx0] := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro (r | r) s r' h
    · rw [out_rx0] at h; split_ifs at h; simp at h
    · simp [arrowView] at h
  · rintro (r | r) s r' h
    · rw [out_rx0] at h; split_ifs at h; simp at h
    · simp [arrowView] at h
  · rintro (r | r) w r' h
    · rw [out_rx0] at h
      split_ifs at h with h0
      · simp only [Probe2A2.Out.demand.injEq, Probe2A2.Tgt.stretch.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        rfl
    · simp [arrowView] at h
  · rintro (r | r) r' h
    · rw [out_rx0] at h; split_ifs at h
    · simp [arrowView] at h
  · rintro (a | a) b h
    · rcases h with ⟨tg, h⟩ | h
      · rw [out_rx0] at h
        split_ifs at h with h0
        · subst h0
          simp only [Probe2A2.Out.demand.injEq] at h
          obtain ⟨-, rfl⟩ := h
          rfl
      · rw [out_rx0] at h; split_ifs at h
    · rcases h with ⟨tg, h⟩ | h <;> simp [arrowView] at h

private theorem valid3_R0 : ValidR3 N2.K0 id (fun _ _ => True) (SCB25.permBare P0 w0) R0 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro i hi j hj hij
    rw [mem_singleton] at hi hj
    exact absurd (hi.trans hj.symm) hij
  · intro i hi j hj
    rw [mem_singleton] at hi hj
    subst hi hj
    simp [I0, forb_base0]
  · intro i hi r hr _
    rw [mem_singleton] at hi; subst hi
    simp only [id, I0, base0, List.mem_singleton] at hr; subst hr
    rfl
  · intro i hi a ha
    rw [mem_singleton] at hi; subst hi
    simp only [id, I0, tgts_base0, mem_singleton] at ha
    exact ⟨I0, mem_singleton_self _, by simp [I0, base0, ha]⟩
  · intro i hi h
    rw [mem_singleton] at hi; subst hi
    exact absurd h (by simp [I0, implicit_base0])
  · intro _ _ _ _ _; trivial
  · intro i hi
    rw [mem_singleton] at hi; subst hi
    decide
  · intro i hi j hj hij
    rw [mem_singleton] at hi hj
    exact absurd (hi.trans hj.symm) hij
  · intro i hi j hj hij
    rw [mem_singleton] at hi hj
    exact absurd (hi.trans hj.symm) hij
  · intro i hi j hj _
    rw [mem_singleton] at hi hj
    exact hi.trans hj.symm
  · intro i hi q hq r' hr'
    rw [mem_singleton] at hi; subst hi
    simp only [id, I0, base0, List.zip_cons_cons, List.zip_nil_right, List.mem_singleton] at hq
    subst hq
    simp only [rx0, Option.some.injEq] at hr'; subst hr'
    exact ⟨I0, mem_singleton_self _, by decide, rfl⟩
  · intro i hi q hq j hj _
    rw [mem_singleton] at hi hj; subst hi hj
    simp only [id, I0, base0, List.zip_cons_cons, List.zip_nil_right, List.mem_singleton] at hq
    subst hq
    simp [rx0, I0, base0]
  · have hrows : rowsOf (id : IRec2 1 → IRec2 1) R0 = [rx0] := by
      unfold rowsOf R0
      rw [Finset.toList_singleton]
      rfl
    rw [hrows]
    exact conv_rx0
  · intro i hi q hq _
    rw [mem_singleton] at hi; subst hi
    simp only [id, I0, base0, List.zip_cons_cons, List.zip_nil_right, List.mem_singleton] at hq
    subst hq
    exact ⟨rfl, by simp [I0, base0]⟩
  · intro i hi
    rw [mem_singleton] at hi; subst hi
    refine ⟨fun _ => ⟨?_, ?_⟩, fun hw => absurd hw (by simp [I0, base0])⟩
    · rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [id, I0, pad_base0, mem_Icc] at hx1
      rw [permBare_wC1] at hx2
      simp only [obsOf, padIv, ell0, N2.K0, mem_biUnion, mem_insert, mem_singleton, mem_Icc] at hx2
      rcases hx2 with ⟨o, rfl | rfl, ho1, ho2⟩ <;> omega
    · simp [I0, forb_base0]

/-! ## 5. Filter geometry and `DecorX` on `{I0}` -/

private def row0 : RowT R0 := ⟨(I0, 0), mem_singleton_self _, by simp [I0, base0]⟩

private theorem rowT_eq (r : RowT R0) : r = row0 := by
  rcases r with ⟨⟨J, j⟩, hJ, hj⟩
  have hJI : J = I0 := mem_singleton.mp hJ
  subst hJI
  have hj0 : j = 0 := by
    have : j < 1 := hj
    omega
  subst hj0
  rfl

private theorem rowOf_row0 : rowOf row0 = r0 := rfl

private theorem ownIdx_I0 : ownIdx I0 422 = 1 := by
  unfold ownIdx I0 base0 w1W
  decide

private theorem owner_row0 : (fgeom P0 w0 R0).owner row0 =
    ⟨(I0, 1), mem_singleton_self _, by simp [I0, base0]⟩ := by
  apply Subtype.ext
  change (I0, ownIdx I0 422) = (I0, 1)
  rw [ownIdx_I0]

private theorem A0_dec : (A0.map vEnc).map (vDec P0) = A0 := by
  rw [List.map_map]
  simp [Function.comp_def, vDec_vEnc]

private theorem legs_row0 : (fgeom P0 w0 R0).legs row0 = {A0} := by
  ext A
  simp only [fgeom, fgeom0, Set.mem_ofPred_eq, rowOf_row0, r0, List.map_cons, List.map_nil,
    A0_dec, List.mem_singleton, Set.mem_singleton_iff]

private theorem stopCand_row0 : stopCand (fgeom0 P0 w0 R0) row0 = {633} := by
  ext j
  simp only [stopCand, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro (⟨r', hr', hlt, rfl⟩ | ⟨Ω, hnd, hlt, hj⟩ | ⟨Ω, hlt, hle, rfl⟩ | ⟨hobs, hlt⟩)
    · rw [rowT_eq r'] at hr'; exact absurd rfl hr'
    · exfalso
      rcases Ω with ⟨⟨J, k⟩, hJ, hk⟩
      have hJI : J = I0 := mem_singleton.mp hJ
      subst hJI
      have hk1 : k ≤ 1 := hk
      have hk_cases : k = 0 ∨ k = 1 := by omega
      rcases hk_cases with rfl | rfl <;> simp [fgeom0, ownKind, I0, base0] at hnd
    · exfalso
      rcases Ω with ⟨⟨J, k⟩, hJ, hk⟩
      have hJI : J = I0 := mem_singleton.mp hJ
      subst hJI
      have hk1 : k ≤ 1 := hk
      have hk_cases : k = 0 ∨ k = 1 := by omega
      rcases hk_cases with rfl | rfl <;>
        simp [fgeom0, i1Of, ownMark, rowOf_row0, r0, I0, base0] at hlt hle
    · simp only [fgeom0, Set.mem_union, Finset.mem_coe, permBare_wC1, mem_insert, mem_singleton,
        Set.mem_ofPred_eq, rowOf_row0, r0] at hobs hlt
      rcases hobs with (rfl | rfl) | ⟨J, hJ, hw, _⟩
      · omega
      · rfl
      · subst hJ
        simp [I0, base0] at hw
  · rintro rfl
    refine Or.inr (Or.inr (Or.inr ⟨?_, ?_⟩))
    · left
      simp only [Finset.mem_coe, permBare_wC1, mem_insert, mem_singleton, or_true]
    · change 422 < 633; omega

private theorem stop_row0 : (fgeom P0 w0 R0).stop row0 = 633 := by
  change nextStop (fgeom0 P0 w0 R0) row0 = 633
  unfold nextStop
  rw [stopCand_row0, csInf_singleton]

private theorem natRun_three {V : Type*} [DecidableEq V] (v : ℕ → V) (N i : ℕ) (a b c : V)
    (hb : b = v (i + 1)) (hc : c = v (i + 2)) (h2 : i + 2 ≤ N) :
    SC.Phi.Filter.natRun v N i [a, b, c] = 2 := by
  simp only [SC.Phi.Filter.natRun]
  rw [if_pos ⟨hb, by omega⟩, if_pos ⟨by simpa [Nat.add_assoc] using hc, h2⟩]

private theorem decorX_R0 : DecorX N2.K0 (fgeom P0 w0 R0) := by
  have hpos : (fgeom P0 w0 R0).pos row0 = 422 := rfl
  have hN : (fgeom P0 w0 R0).N = 633 := rfl
  have hv : ∀ s (hs : s ≤ 633), (fgeom P0 w0 R0).v s = ⟨s, by omega⟩ := fun s hs => by
    change SCB25.bareVtx P0 w0 s = ⟨s, by omega⟩
    exact bareVtx_wC1 (N := 633) (s := s) hs
  have hv421 : (fgeom P0 w0 R0).v 421 = ⟨421, by omega⟩ := hv 421 (by omega)
  have hv422 : (fgeom P0 w0 R0).v 422 = v422 := hv 422 (by omega)
  have hv423 : (fgeom P0 w0 R0).v 423 = v423 := hv 423 (by omega)
  have hv424 : (fgeom P0 w0 R0).v 424 = v424 := hv 424 (by omega)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r
    rw [rowT_eq r, owner_row0, hpos]
    change (ownRec I0 1).s ≤ 422 ∧ 422 ≤ (ownRec I0 1).e
    exact ⟨le_rfl, le_rfl⟩
  · intro r
    rw [rowT_eq r, owner_row0]
    change ownKind I0 1 ≠ OKind.wall
    decide
  · intro r _
    rw [rowT_eq r, owner_row0, hpos]
    change (422 : ℕ) = ownMark I0 1
    rfl
  · intro Ω W r hW hown
    rw [rowT_eq r, owner_row0] at hown
    have hlt : W.1.2 < Ω.1.1.base.str.length := hW.2.1
    rw [← hW.1, ← hown] at hlt
    exact absurd hlt (by decide)
  · intro r A hA
    rw [rowT_eq r, legs_row0] at hA
    rw [Set.mem_singleton_iff.mp hA, rowT_eq r, hpos, hv422]
    rfl
  · intro r A hA _
    rw [rowT_eq r, legs_row0] at hA
    rw [Set.mem_singleton_iff.mp hA, rowT_eq r, hpos, show (422 - 1 : ℕ) = 421 from rfl, hv421]
    change some v423 ≠ some ⟨421, by omega⟩
    intro h
    have hval := congrArg (Option.map Fin.val) h
    simp [v423] at hval
  · intro r A hA
    rw [rowT_eq r] at hA ⊢
    have hA' : A = A0 := by
      have hm := hA.2
      simp only [rowOf_row0, r0, List.head?_cons, Option.map_some, A0_dec, Option.some.injEq] at hm
      exact hm.symm
    rw [hA', hpos, hv422]
    change some v424 ≠ some v422
    intro h
    have hval := congrArg (Option.map Fin.val) h
    simp [v424, v422] at hval
  · intro r A hA
    rw [rowT_eq r, legs_row0] at hA
    rw [Set.mem_singleton_iff.mp hA]
    refine ⟨?_, by simp [A0], ?_⟩
    · simp only [A0, List.nodup_cons, List.nodup_nil, List.mem_cons, List.not_mem_nil, or_false,
        not_or, and_true, Fin.ext_iff, v422, v423, v424]
      decide
    · simp only [A0, List.isChain_cons_cons, List.isChain_singleton, and_true]
      exact ⟨⟨Or.inl rfl, mem_univ _, mem_univ _⟩, ⟨Or.inl rfl, mem_univ _, mem_univ _⟩⟩
  · intro r A _ hnd
    rw [rowT_eq r] at hnd
    exfalso; apply hnd
    change ownKind I0 (ownIdx I0 422) = OKind.D
    rw [ownIdx_I0]; rfl
  · intro r A hA
    rw [rowT_eq r] at hA ⊢
    have hA' : A = A0 := by
      have hl : A ∈ (fgeom P0 w0 R0).legs row0 := hA.1
      rw [legs_row0] at hl
      exact hl
    rw [hA', stop_row0]
    have hrun : (fgeom P0 w0 R0).nrun row0 A0 = 2 := by
      unfold FGeom.nrun
      rw [hpos, hN]
      exact natRun_three (fgeom P0 w0 R0).v 633 422 v422 v423 v424 hv423.symm hv424.symm (by omega)
    rw [hpos, hrun]
    refine ⟨?_, ?_⟩
    · simp only [Probe2Layout.lamK, N2.K0]
      norm_num
    · have hB : N2.K0.Blast = 12 := rfl
      omega

private theorem A0_mem_succSlot : A0 ∈ (fgeom P0 w0 R0).succSlot row0 := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [rowOf_row0, r0, List.map_cons, List.map_nil, A0_dec, List.mem_singleton]
  · change ownKind I0 (ownIdx I0 422) = OKind.D
    rw [ownIdx_I0]; rfl
  · have hp : (rowOf row0).pos + 1 = 423 := rfl
    show A0[1]? = some (SCB25.bareVtx P0 w0 ((rowOf row0).pos + 1))
    rw [hp, bareVtx_wC1 (N := 633) (s := 423) (by omega)]
    rfl

private theorem A0_mem_main : A0 ∈ (fgeom P0 w0 R0).main row0 := by
  refine ⟨Or.inl rfl, ?_⟩
  simp only [rowOf_row0, r0, List.head?_cons, Option.map_some, A0_dec]

end GenTermWitness

open GenTermWitness in
/-- Proof of the node `genTerm_witness` (`ConcreteCNodes.lean:154`). -/
theorem genTerm_witness_proof :
    ∃ (K : PhiConst2) (d t n : ℕ) (Gn : UnivGen d) (P : DirectedProblem (Fin n) d)
      (w : Word d t) (filt : IRec2 d → IRec2 d → Prop) (R : Finset (IRec2 d)),
      K.Ok ∧ (∀ src ∈ Gn.orig, InitOK K.g K.c1WL src) ∧ GenTerm K Gn P w filt R ∧
        (∃ I ∈ R, I.base.str ≠ []) ∧
        (∃ (r : RowT R) (A : List (Fin n)), A ∈ (fgeom P w R).succSlot r) ∧
        (∃ (r : RowT R) (A : List (Fin n)), A ∈ (fgeom P w R).main r ∧
          (rowOf r).ch = RowCh.phys) :=
  ⟨N2.K0, 1, 633, 633 + 1, Gn0, P0, w0, fun _ _ => True, R0,
    N2.K0_ok,
    fun s hs => by rw [mem_singleton.mp hs]; exact src0_init,
    ⟨bareRun_wC1_isSome 633,
      fun J hJ => by rw [mem_singleton.mp hJ]; exact I0_mem_univ2,
      valid3_R0,
      decorX_R0⟩,
    ⟨I0, mem_singleton_self _, by simp [I0, base0]⟩,
    ⟨row0, A0, A0_mem_succSlot⟩,
    ⟨row0, A0, A0_mem_main, rfl⟩⟩

end CritFPTAS.ConcreteC.N
