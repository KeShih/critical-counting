import CritFPTAS.CA1V2_P7_alt_agy_Geom
import CritFPTAS.SCB25XN_bareVtx_eq_pivAt

/-!
# CA-1 v2, P7 (altAgy). Replay spin locality (`cd_free_const`, `stars_cover_onSpan`, `frozen_spans_cover`)
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P7.altAgy

open Finset AH ReadoutAsm CA2 SC.Phi SC.Words SC.Phi.N.lemmaB_inj_aux D4 D8

open private P4.Has P4.region P4.loc P4.at_ob P4.cover_spans P4.accounts
  P4.Account P4.Account.inside P4.contains_of_cover P4.sep_work P4.has_loc
  P4.Apart P4.grouped_slices P4.Slices P4.Slices.sep
  from CritFPTAS.CA1V2_P4
open private P5.in_product P5.group_proper P5.Before P5.Proper P5.shape_of_frame
  P5.Shape P5.Shape.first P5.Shape.last P5.Shape.mark P5.terminal_local P5.wall_bounds
  from CritFPTAS.CA1V2_P5
open private row_project arrows_keep group_terminal
  from CritFPTAS.CA1V2_P7_Address

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-! ## Section 1. Constant `.CD` multipliers and `l.frozen` span locality -/

section ReplayLocality
variable {d m : ℕ} (Q : Quadrature d m) (L : Plan d) (p : Par) (x : Instc d) (w : Word d x.t)

private theorem nw_cd_implies_fin {g : ℕ} {Lb Rb : Item d} {v u : WWord d} {es : List (Ev d)} {i : ℕ}
    (hnw : nw g Lb v Rb es = some (.wd u)) (hst : u.st = .CD i) :
    ∃ wi mk, brOf v es = some (.fin es wi (.CD i) mk) ∧
      ((∃ a : Side d, a.piv = i ∧ v.st = .U1 a ∧ es = [.rowB0, .sM]) ∨
       (v.st = .U2 i .M ∧ es = [.rowC0]) ∨
       (v.st = .U2 i .F ∧ es = [.rowC0, .sM])) := by
  unfold nw at hnw
  obtain ⟨B, hB, hbr⟩ := Option.bind_eq_some_iff.mp hnw
  have hstOf_ne : ∀ (μ : Bool) (s : ℕ) (ord : List (Side d)) (cdj : Option ℕ) (st' : WSt d),
      stOf μ s ord cdj = some st' → st' ≠ .CD i := by
    intro μ s ord cdj st' h
    unfold stOf at h
    split_ifs at h
    · obtain ⟨a, _, rfl⟩ := Option.map_eq_some_iff.mp h; simp
    · rcases ord with _ | ⟨a, _ | ⟨b, _⟩⟩ <;> simp at h; subst h; simp
    · rcases ord with _ | ⟨a, _⟩ <;> rcases cdj with _ | j <;> simp at h <;> (subst h; simp)
    · obtain ⟨j, _, rfl⟩ := Option.map_eq_some_iff.mp h; simp
  have hclNew_ne : ∀ r' mk' sides' jL jR, clNew Lb r' mk' sides' jL jR Rb = some (.wd u) → False := by
    intro r' mk' sides' jL jR hcl
    unfold clNew at hcl
    by_cases hdead : (jw jL Lb).any (fun x => !x.st.unfinished) || (jw jR Rb).any (fun x => x.st.unfinished)
    · simp [hdead] at hcl
    · simp only [hdead, Bool.false_eq_true, ↓reduceIte] at hcl
      by_cases hjo : jo jL Lb || jo jR Rb
      · simp only [hjo, ↓reduceIte] at hcl
        unfold attNew at hcl
        rcases jL with _ | _ <;> rcases Lb with ⟨_, _, _⟩ | _ <;>
          rcases jR with _ | _ <;> rcases Rb with ⟨_, _, _⟩ | _ <;> simp at hcl
      · simp only [hjo, Bool.false_eq_true, ↓reduceIte] at hcl
        obtain ⟨st', hst', heq⟩ := Option.map_eq_some_iff.mp hcl
        cases heq; exact hstOf_ne _ _ _ _ st' hst' hst
  cases B with
  | fin ev wi st mk =>
    simp only [nwBr, Option.some.injEq, Item.wd.injEq] at hbr
    have hst' : st = .CD i := by rw [← hbr] at hst; exact hst
    subst hst'
    have hes : es = ev := by
      have := (brOf_spec hB).1; simpa [brEvs] using this
    subst hes
    refine ⟨wi, mk, hB, ?_⟩
    cases hm : v.mrk with
    | true =>
      cases hvs : v.st with
      | U1 _ =>
        rcases es with _ | ⟨e1, _ | ⟨e2, _⟩⟩ <;> simp [brOf, hm, hvs] at hB
        cases e1 <;> simp [brOf, hm, hvs] at hB
      | U2 _ fm =>
        cases fm <;> rcases es with _ | ⟨e1, _ | ⟨e2, _⟩⟩ <;> simp [brOf, hm, hvs] at hB <;>
          (cases e1 <;> simp [brOf, hm, hvs] at hB)
      | U3 _ _ =>
        rcases es with _ | ⟨e1, _ | ⟨e2, _⟩⟩ <;> simp [brOf, hm, hvs] at hB
        cases e1 <;> simp [brOf, hm, hvs] at hB
      | _ => simp [brOf, hm, hvs] at hB
    | false =>
      cases hvs : v.st with
      | U1 a =>
        rcases es with _ | ⟨e1, rest⟩
        · simp [brOf, hm, hvs] at hB
        · cases e1 <;> simp [brOf, hm, hvs] at hB
          · rcases rest with _ | ⟨e2, rest'⟩
            · simp [chBr] at hB
            · cases rest' with
              | nil =>
                cases e2 with
                | sM =>
                  simp only [chBr, Option.some.injEq, Br.fin.injEq, WSt.CD.injEq] at hB
                  left; exact ⟨a, hB.2.2.1, rfl, rfl⟩
                | sD sl bk fw =>
                  rcases sl with _ | ⟨_, _ | _⟩ <;> simp [chBr] at hB
                | _ => simp [chBr] at hB
              | cons _ _ =>
                cases e2 with
                | sD sl bk fw =>
                  rcases sl with _ | ⟨_, _ | _⟩ <;> simp [chBr] at hB
                | _ => simp [chBr] at hB
          · cases rest <;> simp at hB
      | U2 pos fm =>
        cases fm with
        | F =>
          rcases es with _ | ⟨e1, rest⟩
          · simp [brOf, hm, hvs] at hB
          · cases e1 <;> simp [brOf, hm, hvs] at hB
            rcases rest with _ | ⟨e2, rest'⟩
            · simp [chBr] at hB
            · cases rest' with
              | nil =>
                cases e2 with
                | sM =>
                  simp only [chBr, Option.some.injEq, Br.fin.injEq, WSt.CD.injEq] at hB
                  rw [hB.2.2.1]; right; right; exact ⟨rfl, rfl⟩
                | sD sl bk fw => rcases sl with _ | ⟨_, _ | _⟩ <;> simp [chBr] at hB
                | _ => simp [chBr] at hB
              | cons _ _ =>
                cases e2 with
                | sD sl bk fw => rcases sl with _ | ⟨_, _ | _⟩ <;> simp [chBr] at hB
                | _ => simp [chBr] at hB
        | M =>
          rcases es with _ | ⟨e1, rest⟩
          · simp [brOf, hm, hvs] at hB
          · cases e1 with
            | rowC0 =>
              cases rest with
              | nil =>
                simp only [brOf, hm, hvs, Option.some.injEq, Br.fin.injEq, WSt.CD.injEq] at hB
                rw [hB.2.2.1]; right; left; exact ⟨rfl, rfl⟩
              | cons _ _ => simp [brOf, hm, hvs] at hB
            | rowC1 _ _ _ => cases rest <;> simp [brOf, hm, hvs] at hB
            | _ => simp [brOf, hm, hvs] at hB
      | U3 _ _ =>
        rcases es with _ | ⟨e1, rest⟩
        · simp [brOf, hm, hvs] at hB
        · cases e1 <;> simp [brOf, hm, hvs] at hB
          cases rest <;> simp at hB
      | _ => simp [brOf, hm, hvs] at hB
  | pair ev wi sides rl rr tail =>
    exfalso; simp only [nwBr] at hbr
    unfold nwPair at hbr
    rcases rl with _ | ⟨p0, i0⟩ <;> rcases rr with _ | ⟨q0, j0⟩ <;>
      rcases tail with _ | ⟨e1, _ | ⟨e2, _ | _⟩⟩ <;> simp at hbr
    · exact hclNew_ne _ _ _ _ _ hbr
    · obtain ⟨o, _, hbr⟩ := Option.bind_eq_some_iff.mp hbr; exact hclNew_ne _ _ _ _ _ hbr
    · obtain ⟨o, _, hbr⟩ := Option.bind_eq_some_iff.mp hbr; exact hclNew_ne _ _ _ _ _ hbr
    · obtain ⟨o1, _, hbr⟩ := Option.bind_eq_some_iff.mp hbr
      obtain ⟨o2, _, hbr⟩ := Option.bind_eq_some_iff.mp hbr; exact hclNew_ne _ _ _ _ _ hbr
  | tp ev =>
    exfalso; simp only [nwBr] at hbr; split at hbr
    · cases Rb with
      | ob _ _ _ => simp [tpNew] at hbr
      | wd r' => cases hrst : r'.st <;> simp [tpNew, hrst] at hbr <;> (cases hbr; simp at hst)
    · simp at hbr
  | tm ev p0 =>
    exfalso; simp only [nwBr] at hbr; split at hbr
    · cases Lb with
      | ob _ _ _ => simp [tmNew] at hbr
      | wd l' => simp only [tmNew] at hbr; split at hbr <;> simp at hbr; cases hbr; simp at hst
    · simp at hbr

/-- Every `.CD i` word in `D3.replay` has `l.free v` constant in `θ`. -/
theorem cd_free_const (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g) (ρ : Fin x.t → Fin m) :
    ∀ n a, a ∈ P3.layer L p x w n → ∀ l,
      D3.replay Q L.block.g p.R (permanents x.P w) (D3.draw w ρ) a = some l →
      ∀ v, Item.wd v ∈ l.work → ∀ i, v.st = .CD i →
        ∀ θ₁ θ₂ : D3.Spins d, l.free v θ₁ = l.free v θ₂ := by
  intro n
  induction n with
  | zero =>
    intro a ha l hl v hv i hst
    obtain ⟨s, _, rfl⟩ := List.mem_map.mp ha
    change some (D3.initial Q (D3.draw w ρ) (start L p x (permanents x.P w) s)) = some l at hl
    obtain rfl := Option.some.inj hl
    obtain ⟨z, _, hz⟩ := List.mem_map.mp hv
    unfold D2.item at hz; split at hz
    · cases hz; simp only [D2.freeWord, D2.lastState] at hst
      split at hst
      · split at hst <;> cases hst
      · cases hst
    · cases hz
  | succ n ih =>
    intro a ha l hl v hv i hst
    rw [P3.layer_succ] at ha
    obtain ⟨a', ha', hstep⟩ := List.mem_flatMap.mp ha
    obtain ⟨l', hl', hw'⟩ := P3.layer_replay Q L p x w ρ n ha'
    unfold reduce at hstep; split at hstep
    · obtain ⟨⟨b, idx⟩, hidx, rfl⟩ := List.mem_map.mp hstep
      have hbi := List.mem_zipIdx_iff_getElem?.mp hidx
      have hbm : b ∈ D3.moves L.block.g l'.work := hw'.symm ▸ List.mem_of_getElem? hbi
      obtain rfl := Option.some.inj ((D3.advance_ok Q b idx hl' hw' hbi).symm.trans hl)
      have hlw : (l'.applyMove b).work = b.work := by unfold D3.Layer.applyMove; cases b.result <;> rfl
      rw [hlw] at hv
      have hold : ∀ u, Item.wd u ∈ b.work → Item.wd u ≠ b.result → Item.wd u ∈ l'.work := by
        intro u hu hne
        rw [(focus_spec (P3.Coordinates.move_focus hbm).1).1]
        unfold D3.Move.work wrap at hu
        split_ifs at hu <;> simp at hu ⊢ <;> tauto
      unfold D3.Layer.applyMove
      cases hres : b.result with
      | ob _ _ _ =>
        exact ih a' ha' l' hl' v (hold v hv (by simp [hres])) i hst
      | wd u =>
        dsimp only
        change ∀ θ₁ θ₂ : D3.Spins d, Function.update l'.free u ((l'.product b).multiplier u.st) v θ₁ =
          Function.update l'.free u ((l'.product b).multiplier u.st) v θ₂
        by_cases hvu : v = u
        · subst v; rw [Function.update_self]
          have hnw := (P3.Coordinates.move_focus hbm).2.2
          rw [hres] at hnw
          obtain ⟨wi, mk, hbr, hcases⟩ := nw_cd_implies_fin hnw hst
          have hjL : jLE b.events = false := by
            rcases hcases with ⟨_, _, _, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> simp [h, jLE, isJL]
          have hjR : jRE b.events = false := by
            rcases hcases with ⟨_, _, _, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> simp [h, jRE, isJR]
          have hruns : b.runs = [] := by unfold D3.Move.runs; rw [hbr]
          have hprod : l'.product b = D3.primary b.word (l'.free b.word) b.events := by
            unfold D3.Layer.product D3.Layer.neighbor D3.runProduct D3.Factor.times
            rw [hjL, hjR, hruns]
            cases hpr : D3.primary b.word (l'.free b.word) b.events
            simp
          rw [hprod, hst]
          rcases hcases with ⟨sx, hsxp, hvs, hes⟩ | ⟨hvs, hes⟩ | ⟨hvs, hes⟩
          · intro θ₁ θ₂
            simp [D3.primary, hvs, hes, hsxp, D3.chain, D3.Factor.multiplier, D3.Factor.eval, D3.keptSides, D3.keptForward]
          · intro θ₁ θ₂
            simp [D3.primary, hvs, hes, D3.Factor.multiplier, D3.Factor.eval, D3.keptSides, D3.keptForward]
          · intro θ₁ θ₂
            simp [D3.primary, hvs, hes, D3.chain, D3.Factor.multiplier, D3.Factor.eval, D3.keptSides, D3.keptForward]
        · rw [Function.update_of_ne hvu]
          exact ih a' ha' l' hl' v (hold v hv (by simp [hres, hvu])) i hst
    · rw [List.mem_singleton] at hstep; subst a
      obtain rfl := Option.some.inj (hl'.symm.trans hl)
      exact ih a' ha' l' hl' v hv i hst

/-- Any `OnSpan z F` table (`z.1 ≤ z.2 ≤ x.t`) depends on `σ ⊆ x.P.S` only through vertices
within `x.P.GS`-distance `≤ 1` of `{D6.vertex x w k | k ∈ Icc z.1 z.2}`. -/
theorem stars_cover_onSpan (hw : x.P.live w) {s : Source d x.t} {β : D3.Beta d x.t}
    {z : D2.Span} (hord : z.1 ≤ z.2) (hle : z.2 ≤ x.t) {F : D3.Table d}
    (hF : P3.Coordinates.OnSpan z F) {σ₁ σ₂ : Finset x.V}
    (hσ₁ : σ₁ ⊆ x.P.S) (hσ₂ : σ₂ ⊆ x.P.S)
    (hagree : ∀ k ∈ Icc z.1 z.2, ∀ y ∈ SC.Cover.declBalls x.P.GS 1 [D6.vertex x w k],
      y ∈ σ₁ ↔ y ∈ σ₂) :
    F (D3.physical x w s β σ₁) = F (D3.physical x w s β σ₂) := by
  have hbp := SCB25.bare_path_props x.P w ((SC.KID.bare_path_simple x.P w).1 hw)
  have hmem_ball : ∀ k (y : x.V), k ∈ Icc z.1 z.2 → x.P.GS.edist (D6.vertex x w k) y ≤ 1 →
      y ∈ SC.Cover.declBalls x.P.GS 1 [D6.vertex x w k] := by
    intro k y _ hd1
    unfold SC.Cover.declBalls SCArms.N.geo_cnt_ball
    exact mem_biUnion.mpr ⟨D6.vertex x w k, by simp, mem_filter.mpr ⟨mem_univ _, hd1⟩⟩
  have hspin_eq : ∀ k (y : x.V), k ∈ Icc z.1 z.2 → x.P.GS.edist (D6.vertex x w k) y ≤ 1 →
      spinV σ₁ y = spinV σ₂ y := fun k y hk hd1 => by
    unfold spinV; simp [hagree k hk y (hmem_ball k y hk hd1)]
  apply hF
  · intro i hi1 hi2 _
    by_cases hit : i < x.t
    · simp only [D3.physical, hit, ↓reduceDIte]
      have hpiv : AH.pivAt x.P w ⟨i, hit⟩ = D6.vertex x w i :=
        (SCB25.bareVtx_eq_pivAt_proof x.P w i hit).symm
      rw [hpiv]
      by_cases hin : z.1 ≤ i ∧ i ≤ z.2
      · exact hspin_eq i _ (mem_Icc.mpr hin) (by simp)
      · by_cases hlt : i < z.1
        · have hi_eq : i + 1 = z.1 := by omega
          have hadj : x.P.GS.Adj (D6.vertex x w i) (D6.vertex x w (i + 1)) := hbp.2.1 i hit
          rw [hi_eq] at hadj
          exact hspin_eq z.1 _ (mem_Icc.mpr ⟨le_rfl, hord⟩)
            (SimpleGraph.edist_le (SimpleGraph.Walk.cons hadj.symm .nil))
        · have hi_eq : z.2 + 1 = i := by omega
          have hadj : x.P.GS.Adj (D6.vertex x w z.2) (D6.vertex x w (z.2 + 1)) := hbp.2.1 z.2 (by omega)
          rw [hi_eq] at hadj
          exact hspin_eq z.2 _ (mem_Icc.mpr ⟨hord, le_rfl⟩)
            (SimpleGraph.edist_le (SimpleGraph.Walk.cons hadj .nil))
    · simp [D3.physical, hit]
  · intro i j hi1 hi2 _ _
    by_cases hit : i < x.t
    · simp only [D3.physical, hit, ↓reduceDIte]
      set s_slot := D2.sideSlot (AH.N.RD8S.slotL (letterAt w ⟨i, hit⟩))
        (if (⟨i, hit⟩ : Fin x.t) ∈ s.centered then j else β ⟨i, hit⟩ j)
      cases hs_eq : AH.slotAt x.P w ⟨i, hit⟩ s_slot with
      | none => simp [spinO, hs_eq]
      | some u =>
        simp only [spinO, hs_eq]
        by_cases huS : u ∈ x.P.S
        · cases hba : AH.bareAt x.P w ⟨i, hit⟩ with
          | none => simp [AH.slotAt, hba] at hs_eq
          | some bs =>
            simp only [AH.slotAt, hba] at hs_eq
            have hcur : bs.cur = D6.vertex x w i := by
              have hp := (SCB25.bareVtx_eq_pivAt_proof x.P w i hit).symm
              simp only [AH.pivAt, hba] at hp; exact hp
            have hadj : x.P.GS.Adj (D6.vertex x w i) u :=
              ⟨hcur ▸ (x.P.slot_adj bs.cur bs.pred s_slot u hs_eq).1, hbp.1 i hit.le, huS⟩
            exact hspin_eq i u (mem_Icc.mpr ⟨hi1, hi2⟩)
              (SimpleGraph.edist_le (SimpleGraph.Walk.cons hadj .nil))
        · have h1 : u ∉ σ₁ := fun h => huS (hσ₁ h)
          have h2 : u ∉ σ₂ := fun h => huS (hσ₂ h)
          simp [spinV, h1, h2]
    · simp [D3.physical, hit]

/-- On a clean issuing word `v`, `l.free v` omits `D3.keptSides v.st` and only reads pivots in
`[v.s - 1, v.e + 1]` and non-kept side slots in `[v.s, v.e]`. If a site `z₀` is excluded from
`D6.protect` and from all counterpart side roots (as given by `cut_S_comparisons_zero`),
then toggling `σ` at `z₀` leaves `l.free v (D3.physical x w s β σ)` unchanged for every `β`
consistent with the word's resolved side slots. -/
theorem onWord_toggle_eq (hw : x.P.live w) {s : Source d x.t} {β : D3.Beta d x.t}
    {v : WWord d} (hs1 : 1 ≤ v.s) (hord : v.s ≤ v.e) (he1 : v.e + 1 ≤ x.t)
    (hclean : SCB25.cleanBare x.P w v.s v.e)
    {F : D3.Table d} (hF : P3.Coordinates.OnWord v F)
    {z₀ : x.V} {i₀ : ℕ} {s₀ : Fin d} {idx : D6.Index d x.t}
    (hst : idx.st = v.s) (hfin : idx.st + idx.len = v.e + 1)
    (hprot : z₀ ∉ D6.protect x w idx)
    (hcp : ∀ c ∈ D6.counterparts x w idx (i₀, s₀), ∀ u, D4.slotRoot x w c.1 c.2 = some u → z₀ ≠ u)
    (hkept_at : ∀ hit : i₀ < x.t, ∀ l' : Fin (d - 1),
      D2.sideSlot (AH.N.RD8S.slotL (letterAt w ⟨i₀, hit⟩))
        (if (⟨i₀, hit⟩ : Fin x.t) ∈ s.centered then l' else β ⟨i₀, hit⟩ l') = s₀ →
      ⟨i₀, l'⟩ ∈ D3.keptSides v.st)
    (J : Finset x.V) :
    F (D3.physical x w s β (insert z₀ J)) = F (D3.physical x w s β (J.erase z₀)) := by
  have hspin_ne : ∀ y : x.V, y ≠ z₀ → spinV (insert z₀ J) y = spinV (J.erase z₀) y := fun y hne => by
    unfold spinV; simp [mem_insert, mem_erase, hne]
  have hside_ne : ∀ (J0 : Fin d) (l0 : Fin (d - 1)), D2.sideSlot J0 l0 ≠ J0 := by
    cases d with
    | zero => intro J0; exact Fin.elim0 J0
    | succ d' => intro J0 l0; exact Fin.succAbove_ne J0 l0
  apply hF
  · intro i hi1 hi2 _
    by_cases hit : i < x.t
    · simp only [D3.physical, hit, ↓reduceDIte]
      rw [(SCB25.bareVtx_eq_pivAt_proof x.P w i hit).symm]
      refine hspin_ne _ fun heq => hprot ?_
      rw [← heq]; unfold D6.protect
      exact mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩, rfl⟩
    · simp [D3.physical, hit]
  · intro i j hi1 hi2 _ hnotkept
    by_cases hit : i < x.t
    · simp only [D3.physical, hit, ↓reduceDIte]
      set J_i := AH.N.RD8S.slotL (letterAt w ⟨i, hit⟩)
      set l := if (⟨i, hit⟩ : Fin x.t) ∈ s.centered then j else β ⟨i, hit⟩ j
      set sc := D2.sideSlot J_i l
      have hfull := clean_slot_full x w hw hs1 he1 hclean (mem_Icc.mpr ⟨hi1, hi2⟩)
      obtain ⟨u, hsr, hs_eq, _⟩ := hfull.1 sc
      simp only [spinO, hs_eq]
      refine hspin_ne u fun heq => ?_
      have hne_pair : (i, sc) ≠ (i₀, s₀) := by
        intro hpeq
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpeq
        exact hnotkept (hkept_at hit j rfl)
      have hside : sc ∈ D6.sides x w i := hfull.2.2 sc (hside_ne J_i l)
      have hcm : (i, sc) ∈ D6.counterparts x w idx (i₀, s₀) := by
        unfold D6.counterparts
        exact mem_erase.mpr ⟨hne_pair, mem_filter.mpr ⟨mem_product.mpr ⟨mem_Ico.mpr ⟨by omega, by omega⟩, mem_univ _⟩, hside⟩⟩
      exact hcp (i, sc) hcm u hsr heq.symm
    · simp [D3.physical, hit]

/-- Every `(z, F) ∈ l.frozen` in `D3.replay` is either constant in `θ`, or comes from an active
`r.fixed` span (`OnSpan z F`), or comes from an attachment `a ∈ att` of some obstacle in `l.work`
(`OnSpan (a.s, a.e) F`, with `z.1 ≤ a.s ∧ a.e ≤ z.2`). -/
theorem frozen_spans_cover (hd : 2 ≤ d) (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g) (ρ : Fin x.t → Fin m) :
    ∀ n a, a ∈ P3.layer L p x w n → ∀ l,
      D3.replay Q L.block.g p.R (permanents x.P w) (D3.draw w ρ) a = some l →
      ∀ zF ∈ l.frozen,
        (∀ θ₁ θ₂ : D3.Spins d, zF.2 θ₁ = zF.2 θ₂) ∨
        (zF.1 ∈ a.fixed ∧ P3.Coordinates.OnSpan zF.1 zF.2 ∧
          ¬ Disjoint (D2.support p.R a.src) (Icc zF.1.1 zF.1.2)) ∨
        (∃ lo hi att, Item.ob lo hi att ∈ l.work ∧ ∃ r_att ∈ att,
          P3.Coordinates.OnSpan (r_att.s, r_att.e) zF.2 ∧
          r_att.s ≤ r_att.e ∧ lo ≤ zF.1.1 ∧ zF.1.2 ≤ hi ∧ zF.1.1 ≤ r_att.s ∧ r_att.e ≤ zF.1.2) := by
  intro n
  induction n with
  | zero =>
    intro a ha l hl zF hzF
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ha
    change some (D3.initial Q (D3.draw w ρ) (start L p x (permanents x.P w) s)) = some l at hl
    obtain rfl := Option.some.inj hl
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hzF
    by_cases hdisj : Disjoint (D2.support p.R s) (Icc z.1 z.2)
    · left
      intro θ₁ θ₂
      have hnot : ∀ k ∈ Icc z.1 z.2, k ∉ D2.support p.R s := fun k hk =>
        Finset.disjoint_right.mp hdisj hk
      have hinit : z.1 = 0 → s.initial = false := fun hz0 => by
        by_contra h
        have htrue : s.initial = true := by cases hi : s.initial <;> simp_all
        have h0in : 0 ∈ D2.support p.R s := by
          unfold D2.support D2.optional; simp [htrue]
        exact hnot 0 (mem_Icc.mpr ⟨by omega, by omega⟩) h0in
      have htrans : ∀ k : Fin x.t, k.val ∈ Icc z.1 z.2 → s.transition k = none := fun k hk => by
        cases htk : s.transition k with
        | none => rfl
        | some j =>
          exfalso; apply hnot k.val hk
          unfold D2.support
          refine mem_union_left _ (mem_union_right _ (mem_biUnion.mpr ⟨k, mem_univ _, ?_⟩))
          rw [htk]
          cases j with
          | zero => simp [D2.armSites]
          | succ j' =>
            cases j' with
            | zero => simp [D2.armSites]
            | succ r0 =>
              have hlt := P3.long_valid hs k htk
              simp [D2.armSites, mem_Icc]; omega
      have hrow : ∀ k : Fin x.t, k.val ∈ Icc z.1 z.2 → ∀ j, D2.selected (D2.row s k j) = false := by
        intro k hk j
        by_contra hsel
        have htrue : D2.selected (D2.row s k j) = true := by cases h' : D2.selected (D2.row s k j) <;> simp_all
        apply hnot k.val hk
        unfold D2.support
        refine mem_union_right _ (mem_biUnion.mpr ⟨k, mem_univ _, ?_⟩)
        have hne : (D2.labels (D2.row s k)).Nonempty := ⟨j, mem_filter.mpr ⟨mem_univ _, htrue⟩⟩
        simp [hne]
      unfold D3.initialTable
      dsimp only
      have harm_eq : ∏ k with k.val ∈ Icc z.1 z.2, D3.armWeight (start L p x (permanents x.P w) s).src [] θ₁ k =
          ∏ k with k.val ∈ Icc z.1 z.2, D3.armWeight (start L p x (permanents x.P w) s).src [] θ₂ k :=
        prod_congr rfl fun k hk => by
          have hki := (mem_filter.mp hk).2
          change D3.armWeight s [] θ₁ k = D3.armWeight s [] θ₂ k
          simp [D3.armWeight, htrans k hki, D2.transitionVal]
      have hrow_eq : ∏ k with k.val ∈ Icc z.1 z.2, D3.rowWeight Q (start L p x (permanents x.P w) s).src (D3.draw w ρ) [] θ₁ k =
          ∏ k with k.val ∈ Icc z.1 z.2, D3.rowWeight Q (start L p x (permanents x.P w) s).src (D3.draw w ρ) [] θ₂ k :=
        prod_congr rfl fun k hk => by
          have hki := (mem_filter.mp hk).2
          change D3.rowWeight Q s (D3.draw w ρ) [] θ₁ k = D3.rowWeight Q s (D3.draw w ρ) [] θ₂ k
          unfold D3.rowWeight
          dsimp only
          congr 1
          refine prod_congr rfl fun j _ => ?_
          simp [D2.sideVal, hrow k hki j]
      have hinit_eq : (if z.1 = 0 then D2.initialVal d (θ₁.a 0) (start L p x (permanents x.P w) s).src.initial else 1) =
          (if z.1 = 0 then D2.initialVal d (θ₂.a 0) (start L p x (permanents x.P w) s).src.initial else 1) := by
        by_cases hz0 : z.1 = 0
        · have hsf : (start L p x (permanents x.P w) s).src.initial = false := hinit hz0
          simp [hz0, hsf, D2.initialVal]
        · simp [hz0]
      exact congrArg₂ (· * ·) (congrArg₂ (· * ·) hinit_eq harm_eq) hrow_eq
    · right; left
      have hval := P3.Coordinates.initial_valid (g := L.block.g) (R := p.R) Q (D3.draw w ρ) (by omega) (P3.perm_bound x w) hs
      exact ⟨hz, (hval.fixed _ (List.mem_map_of_mem hz)).1, hdisj⟩
  | succ n ih =>
    intro a ha l hl zF hzF
    rw [P3.layer_succ] at ha
    obtain ⟨a', ha', hstep⟩ := List.mem_flatMap.mp ha
    obtain ⟨l', hl', hw'⟩ := P3.layer_replay Q L p x w ρ n ha'
    have hval' := P3.Coordinates.layer_valid_of_outputs Q p x L w ρ hr hg ha' hl'
      (P3.Coordinates.outputs hd Q p x L w ρ hr hg n)
    unfold reduce at hstep; split at hstep
    · obtain ⟨⟨b, idx⟩, hidx, rfl⟩ := List.mem_map.mp hstep
      have hbi := List.mem_zipIdx_iff_getElem?.mp hidx
      have hbm : b ∈ D3.moves L.block.g l'.work := hw'.symm ▸ List.mem_of_getElem? hbi
      obtain rfl := Option.some.inj ((D3.advance_ok Q b idx hl' hw' hbi).symm.trans hl)
      have hi' : SC.Phi.Inv L.block.g l'.work := hw' ▸ (P3.layer_valid p x L w hr hg ha').1
      obtain ⟨hfoc, hE, hnw⟩ := P3.Coordinates.move_focus hbm
      have hwork' := (focus_spec hfoc).1
      -- Helper: any obstacle `ob lo hi att ∈ l'.work` has its `att` preserved inside some obstacle in `b.work`
      have hob_pres : ∀ lo hi att, Item.ob lo hi att ∈ l'.work →
          ∃ lo' hi' att', Item.ob lo' hi' att' ∈ b.work ∧ lo' ≤ lo ∧ hi ≤ hi' ∧
            ∀ r_att ∈ att, r_att ∈ att' := by
        intro lo hi att hob
        rw [hwork'] at hob
        simp only [List.mem_append, List.mem_cons] at hob
        unfold D3.Move.work wrap
        rcases hob with hm | hleft | hm | hright | hm
        · exact ⟨lo, hi, att, by simp [hm], le_rfl, le_rfl, fun _ h => h⟩
        · by_cases hjL : jLE b.events = true
          · have hres_ob : ∃ lo' hi' att', b.result = .ob lo' hi' att' ∧ lo' ≤ lo ∧ hi ≤ hi' ∧
                ∀ r_att ∈ att, r_att ∈ att' := by
              have hgap := gap_win (hwork' ▸ hi'.gap)
              have hlo_hi := hi'.lohi b.left (by rw [hwork']; simp)
              have hws : b.word.s ≤ b.word.e := hi'.lohi (.wd b.word) (by rw [hwork']; simp)
              have hR_ord := hi'.lohi b.right (by rw [hwork']; simp)
              have hbr_att : ∀ (r' : Rec d) (jR : Bool),
                  b.word.e ≤ r'.e →
                  attNew (.ob lo hi att) r' b.right true jR = some b.result →
                  ∃ lo' hi' att', b.result = .ob lo' hi' att' ∧ lo' ≤ lo ∧ hi ≤ hi' ∧
                    ∀ r_att ∈ att, r_att ∈ att' := by
                intro r' jR hre' hatt
                have hlh : hi + L.block.g < b.word.s := by rw [← hleft] at hgap; exact hgap.1
                rcases jR with _ | _ <;> rcases hRb : b.right with ⟨aR, bR, attR⟩ | _ <;>
                  simp only [hRb, attNew, Option.some.injEq] at hatt hgap hR_ord
                · exact ⟨lo, r'.e, _, hatt.symm, le_rfl, by omega, fun r0 hr0 => by simp [hr0]⟩
                · exact ⟨lo, r'.e, _, hatt.symm, le_rfl, by omega, fun r0 hr0 => by simp [hr0]⟩
                · exact ⟨lo, bR, _, hatt.symm, le_rfl, by simp [Item.lo, Item.hi] at hgap hR_ord; omega, fun r0 hr0 => by simp [hr0]⟩
                · exact ⟨lo, r'.e, _, hatt.symm, le_rfl, by omega, fun r0 hr0 => by simp [hr0]⟩
              unfold nw at hnw; obtain ⟨B, hB, hbr⟩ := Option.bind_eq_some_iff.mp hnw
              obtain ⟨heB, hclB⟩ := brOf_spec hB
              cases B with
              | fin ev wi st mk =>
                rw [heB, brEvs, jLE_of_clean (show clean ev from hclB)] at hjL; simp at hjL
              | tp ev =>
                rw [heB, brEvs, jLE_clean (show clean ev from hclB)] at hjL; simp [jLE, isJL] at hjL
              | tm ev p0 =>
                simp only [nwBr, ← hleft] at hbr; split at hbr
                · simp only [tmNew, Option.some.injEq] at hbr
                  have hlh : hi + L.block.g < b.word.s := by rw [← hleft] at hgap; exact hgap.1
                  exact ⟨lo, (evR b.word ev []).e, _, hbr.symm, le_rfl, by simp [evR]; omega,
                    fun r0 hr0 => by simp [hr0]⟩
                · simp at hbr
              | pair ev wi sides rl rr tail =>
                simp only [nwBr, ← hleft] at hbr
                have hcl : ∀ r' oL oR, b.word.e ≤ r'.e →
                    pairNew (.ob lo hi att) b.word b.right r' sides oL oR = some b.result →
                    isExh oL = true →
                    ∃ lo' hi' att', b.result = .ob lo' hi' att' ∧ lo' ≤ lo ∧ hi ≤ hi' ∧
                      ∀ r_att ∈ att, r_att ∈ att' := by
                  intro r' oL oR hre' hp hexh
                  unfold pairNew at hp; simp only [applyRun_j, hexh] at hp
                  unfold clNew at hp; simp only [jo, isOb, Bool.true_and, Bool.true_or, ↓reduceIte] at hp
                  split at hp
                  · simp at hp
                  · refine hbr_att _ _ ?_ hp
                    have h1 : r'.e = (applyRun .L r' sides oL).1.e := by
                      cases oL <;> simp [applyRun, succRec]
                    have h2 : (applyRun .L r' sides oL).1.e ≤ (applyRun .R (applyRun .L r' sides oL).1 (applyRun .L r' sides oL).2.1 oR).1.e := by
                      cases oR <;> simp [applyRun, succRec]
                    have h3 : ∀ (a : Rec d) (opt : Option (WWord d)), a.e ≤ ((opt.map fun x => a.absorb x.toRec .R).getD a).e := by
                      intro a opt; cases opt with
                      | none => exact le_rfl
                      | some u => exact le_max_left _ _
                    have h4 : ∀ (a : Rec d) (opt : Option (WWord d)), a.e ≤ ((opt.map fun x => a.absorb x.toRec .L).getD a).e := by
                      intro a opt; cases opt with
                      | none => exact le_rfl
                      | some u => exact le_max_left _ _
                    exact le_trans (by omega) (le_trans (h3 _ _) (h4 _ _))
                have hjl_tail : jLE tail = true := by rw [heB, brEvs, jLE_clean (show clean ev from hclB)] at hjL; exact hjL
                unfold nwPair at hbr
                rcases rl with _ | ⟨p0, i0⟩ <;> rcases rr with _ | ⟨q0, j0⟩ <;>
                  rcases tail with _ | ⟨e1, _ | ⟨e2, _ | _⟩⟩ <;> simp [jLE] at hbr hjl_tail
                · obtain ⟨oR, hoR, hp⟩ := Option.bind_eq_some_iff.mp hbr
                  rw [(decRun_R hoR).2] at hjl_tail; simp at hjl_tail
                · obtain ⟨oL, hoL, hp⟩ := Option.bind_eq_some_iff.mp hbr
                  exact hcl _ oL .none (by simp [evR]) hp (by rw [← (decRun_L hoL).1]; exact hjl_tail)
                · obtain ⟨oL, hoL, hbr⟩ := Option.bind_eq_some_iff.mp hbr
                  obtain ⟨oR, hoR, hp⟩ := Option.bind_eq_some_iff.mp hbr
                  have he1 : isJL e1 = true :=
                    hjl_tail.resolve_right (by rw [(decRun_R hoR).2]; decide)
                  exact hcl _ oL oR (by simp [evR]) hp (by rw [← (decRun_L hoL).1]; exact he1)
            obtain ⟨lo', hi', att', hres_eq, h1, h2, h3⟩ := hres_ob
            exact ⟨lo', hi', att', by rw [← hres_eq]; simp, h1, h2, h3⟩
          · exact ⟨lo, hi, att, by rw [hleft]; simp [Bool.eq_false_iff.mpr hjL], le_rfl, le_rfl, fun _ h => h⟩
        · cases hm
        · by_cases hjR : jRE b.events = true
          · have hres_ob : ∃ lo' hi' att', b.result = .ob lo' hi' att' ∧ lo' ≤ lo ∧ hi ≤ hi' ∧
                ∀ r_att ∈ att, r_att ∈ att' := by
              have hgap := gap_win (hwork' ▸ hi'.gap)
              have hL_ord := hi'.lohi b.left (by rw [hwork']; simp)
              have hws : b.word.s ≤ b.word.e := hi'.lohi (.wd b.word) (by rw [hwork']; simp)
              have hbr_att : ∀ (r' : Rec d) (jL : Bool),
                  r'.s ≤ b.word.s →
                  attNew b.left r' (.ob lo hi att) jL true = some b.result →
                  ∃ lo' hi' att', b.result = .ob lo' hi' att' ∧ lo' ≤ lo ∧ hi ≤ hi' ∧
                    ∀ r_att ∈ att, r_att ∈ att' := by
                intro r' jL hrs' hatt
                have hrl : b.word.e + L.block.g < lo := by rw [← hright] at hgap; exact hgap.2
                rcases jL with _ | _ <;> rcases hLb : b.left with ⟨aL, bL, attL⟩ | _ <;>
                  simp only [hLb, attNew, Option.some.injEq] at hatt hgap hL_ord
                · exact ⟨r'.s, hi, _, hatt.symm, by omega, le_rfl, fun r0 hr0 => by simp [hr0]⟩
                · exact ⟨r'.s, hi, _, hatt.symm, by omega, le_rfl, fun r0 hr0 => by simp [hr0]⟩
                · exact ⟨aL, hi, _, hatt.symm, by simp [Item.lo, Item.hi] at hgap hL_ord; omega, le_rfl, fun r0 hr0 => by simp [hr0]⟩
                · exact ⟨r'.s, hi, _, hatt.symm, by omega, le_rfl, fun r0 hr0 => by simp [hr0]⟩
              unfold nw at hnw; obtain ⟨B, hB, hbr⟩ := Option.bind_eq_some_iff.mp hnw
              obtain ⟨heB, hclB⟩ := brOf_spec hB
              cases B with
              | fin ev wi st mk =>
                rw [heB, brEvs, jRE_of_clean (show clean ev from hclB)] at hjR; simp at hjR
              | tm ev p0 =>
                rw [heB, brEvs, jRE_clean (show clean ev from hclB)] at hjR; simp [jRE, isJR] at hjR
              | tp ev =>
                simp only [nwBr, ← hright] at hbr; split at hbr
                · simp only [tpNew, Option.some.injEq] at hbr
                  have hrl : b.word.e + L.block.g < lo := by rw [← hright] at hgap; exact hgap.2
                  exact ⟨(evR b.word ev []).s, hi, _, hbr.symm, by simp [evR]; omega, le_rfl,
                    fun r0 hr0 => by simp [hr0]⟩
                · simp at hbr
              | pair ev wi sides rl rr tail =>
                simp only [nwBr, ← hright] at hbr
                have hcl : ∀ r' oL oR, r'.s ≤ b.word.s →
                    pairNew b.left b.word (.ob lo hi att) r' sides oL oR = some b.result →
                    isExh oR = true →
                    ∃ lo' hi' att', b.result = .ob lo' hi' att' ∧ lo' ≤ lo ∧ hi ≤ hi' ∧
                      ∀ r_att ∈ att, r_att ∈ att' := by
                  intro r' oL oR hrs' hp hexh
                  unfold pairNew at hp; simp only [applyRun_j, hexh] at hp
                  unfold clNew at hp; simp only [jo, isOb, Bool.true_and, Bool.or_true, ↓reduceIte] at hp
                  split at hp
                  · simp at hp
                  · refine hbr_att _ _ ?_ hp
                    have h1 : (applyRun .L r' sides oL).1.s ≤ r'.s := by
                      cases oL <;> simp [applyRun, succRec]
                    have h2 : (applyRun .R (applyRun .L r' sides oL).1 (applyRun .L r' sides oL).2.1 oR).1.s = (applyRun .L r' sides oL).1.s := by
                      cases oR <;> simp [applyRun, succRec]
                    have h3 : ∀ (a : Rec d) (opt : Option (WWord d)), ((opt.map fun x => a.absorb x.toRec .R).getD a).s ≤ a.s := by
                      intro a opt; cases opt with
                      | none => exact le_rfl
                      | some u => exact min_le_left _ _
                    have h4 : ∀ (a : Rec d) (opt : Option (WWord d)), ((opt.map fun x => a.absorb x.toRec .L).getD a).s ≤ a.s := by
                      intro a opt; cases opt with
                      | none => exact le_rfl
                      | some u => exact min_le_left _ _
                    exact le_trans (h4 _ _) (le_trans (h3 _ _) (by omega))
                have hjr_tail : jRE tail = true := by rw [heB, brEvs, jRE_clean (show clean ev from hclB)] at hjR; exact hjR
                unfold nwPair at hbr
                rcases rl with _ | ⟨p0, i0⟩ <;> rcases rr with _ | ⟨q0, j0⟩ <;>
                  rcases tail with _ | ⟨e1, _ | ⟨e2, _ | _⟩⟩ <;> simp [jRE] at hbr hjr_tail
                · obtain ⟨oR, hoR, hp⟩ := Option.bind_eq_some_iff.mp hbr
                  exact hcl _ .none oR (by simp [evR]) hp (by rw [← (decRun_R hoR).1]; exact hjr_tail)
                · obtain ⟨oL, hoL, hp⟩ := Option.bind_eq_some_iff.mp hbr
                  rw [(decRun_L hoL).2] at hjr_tail; simp at hjr_tail
                · obtain ⟨oL, hoL, hbr⟩ := Option.bind_eq_some_iff.mp hbr
                  obtain ⟨oR, hoR, hp⟩ := Option.bind_eq_some_iff.mp hbr
                  have he2 : isJR e2 = true :=
                    hjr_tail.resolve_left (by rw [(decRun_L hoL).2]; decide)
                  exact hcl _ oL oR (by simp [evR]) hp (by rw [← (decRun_R hoR).1]; exact he2)
            obtain ⟨lo', hi', att', hres_eq, h1, h2, h3⟩ := hres_ob
            exact ⟨lo', hi', att', by rw [← hres_eq]; simp, h1, h2, h3⟩
          · exact ⟨lo, hi, att, by rw [hright]; simp [Bool.eq_false_iff.mpr hjR], le_rfl, le_rfl, fun _ h => h⟩
        · exact ⟨lo, hi, att, by simp [hm], le_rfl, le_rfl, fun _ h => h⟩
      -- Now split on `b.result` in `l'.applyMove b`
      have hlw : (l'.applyMove b).work = b.work := by unfold D3.Layer.applyMove; cases b.result <;> rfl
      have hcarry : ∀ zF' ∈ l'.frozen,
          (∀ θ₁ θ₂, zF'.2 θ₁ = zF'.2 θ₂) ∨
          (zF'.1 ∈ a'.fixed ∧ P3.Coordinates.OnSpan zF'.1 zF'.2 ∧
            ¬ Disjoint (D2.support p.R a'.src) (Icc zF'.1.1 zF'.1.2)) ∨
          (∃ lo hi att, Item.ob lo hi att ∈ (l'.applyMove b).work ∧ ∃ r_att ∈ att,
            P3.Coordinates.OnSpan (r_att.s, r_att.e) zF'.2 ∧
            r_att.s ≤ r_att.e ∧ lo ≤ zF'.1.1 ∧ zF'.1.2 ≤ hi ∧ zF'.1.1 ≤ r_att.s ∧ r_att.e ≤ zF'.1.2) := by
        intro zF' hzF'
        rcases ih a' ha' l' hl' zF' hzF' with h1 | h2 | ⟨lo, hi, att, hob, r_att, hr_att, hspan, hord, h3, h4, h5, h6⟩
        · exact Or.inl h1
        · exact Or.inr (Or.inl h2)
        · obtain ⟨lo', hi', att', hob', hlo', hhi', hatt'⟩ := hob_pres lo hi att hob
          exact Or.inr (Or.inr ⟨lo', hi', att', hlw ▸ hob', r_att, hatt' r_att hr_att, hspan, hord,
            hlo'.trans h3, h4.trans hhi', h5, h6⟩)
      unfold D3.Layer.applyMove at hzF
      cases hres : b.result with
      | wd u =>
        rw [hres] at hzF
        exact hcarry zF hzF
      | ob lo_new hi_new att_new =>
        rw [hres] at hzF
        rcases List.mem_cons.mp hzF with rfl | hzF'
        · -- Newly attached frozen factor `(b.hull, (l'.product b).eval)`!
          right; right
          have hmem_res : Item.ob lo_new hi_new att_new ∈ (l'.applyMove b).work := by
            rw [hlw]; unfold D3.Move.work wrap; rw [hres]; simp
          -- Re-derive `OnSpan (r_att.s, r_att.e)` on the newly appended attachment `r_att ∈ att_new`
          have hout := (P3.Coordinates.result_move hd hg hi' hval' hbm).2
          rw [hres] at hout
          -- `hout : OnSpan b.hull (l'.product b).eval` ALREADY holds; now tighten endpoints by 1 on obstacle joins!
          have hgap := gap_win (hwork' ▸ hi'.gap)
          have hL_ord := hi'.lohi b.left (by rw [hwork']; simp)
          have hR_ord := hi'.lohi b.right (by rw [hwork']; simp)
          have hse : b.word.s ≤ b.word.e := hi'.lohi (.wd b.word) (by rw [hwork']; simp)
          -- Extract the newly added attachment `r_att ∈ att_new` and its endpoints
          have hnew_att : ∃ r_att ∈ att_new,
              r_att.s = (if jLE b.events && isOb b.left then b.left.hi + 1 else lo_new) ∧
              r_att.e = (if jRE b.events && isOb b.right then b.right.lo - 1 else hi_new) ∧
              r_att.s ≤ r_att.e ∧ lo_new ≤ b.hull.1 ∧ b.hull.2 ≤ hi_new ∧
              b.hull.1 ≤ r_att.s ∧ r_att.e ≤ b.hull.2 := by
            unfold nw at hnw; obtain ⟨B, hB, hbr⟩ := Option.bind_eq_some_iff.mp hnw
            obtain ⟨heB, hclB⟩ := brOf_spec hB
            cases B with
            | fin ev wi st mk => rw [hres] at hbr; simp [nwBr] at hbr
            | tp ev =>
              have hjL : jLE b.events = false := by rw [heB, brEvs, jLE_clean (show clean ev from hclB)]; rfl
              have hjR : jRE b.events = true := by rw [heB, brEvs, jRE_clean (show clean ev from hclB)]; rfl
              rw [hres] at hbr; simp only [nwBr] at hbr; split at hbr
              · cases hRb : b.right with
                | wd u' => cases hu' : u'.st <;> simp [hRb, tpNew, hu'] at hbr
                | ob aR bR attR =>
                  simp only [hRb, tpNew, Option.some.injEq, Item.ob.injEq] at hbr
                  obtain ⟨h1, h2, h3⟩ := hbr
                  unfold D3.Move.hull; rw [hres, hjL, hjR, hRb]
                  rw [hRb] at hgap hR_ord
                  simp only [isOb, Item.lo, Item.hi, evR, Bool.false_and, Bool.true_and, ↓reduceIte] at h1 h2 hgap hR_ord ⊢
                  let r0 := evR b.word ev []
                  let r1 : Rec d := { r0 with e := aR - 1, jn := r0.jn + 1, hist := r0.hist ++ [.sTp, .attach .R] }
                  refine ⟨r1, by rw [← h3]; simp [r1, r0, Item.lo], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
                  all_goals ((try simp only [r1, r0, evR, Bool.false_eq_true, ↓reduceIte]); try omega)
              · simp at hbr
            | tm ev p0 =>
              have hjL : jLE b.events = true := by rw [heB, brEvs, jLE_clean (show clean ev from hclB)]; rfl
              have hjR : jRE b.events = false := by rw [heB, brEvs, jRE_clean (show clean ev from hclB)]; rfl
              rw [hres] at hbr; simp only [nwBr] at hbr; split at hbr
              · cases hLb : b.left with
                | wd u' => simp only [hLb, tmNew] at hbr; split at hbr <;> simp at hbr
                | ob aL bL attL =>
                  simp only [hLb, tmNew, Option.some.injEq, Item.ob.injEq] at hbr
                  obtain ⟨h1, h2, h3⟩ := hbr
                  unfold D3.Move.hull; rw [hres, hjL, hjR, hLb]
                  rw [hLb] at hgap hL_ord
                  simp only [isOb, Item.lo, Item.hi, evR, Bool.false_and, Bool.true_and, ↓reduceIte] at h1 h2 hgap hL_ord ⊢
                  let r0 := evR b.word ev []
                  let r1 : Rec d := { r0 with s := bL + 1, jn := r0.jn + 1, hist := r0.hist ++ [.sTm, .attach .L] }
                  refine ⟨r1, by rw [← h3]; simp [r1, r0, Item.hi], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
                  all_goals ((try simp only [r1, r0, evR, Bool.false_eq_true, ↓reduceIte]); try omega)
              · simp at hbr
            | pair ev wi sides rl rr tail =>
              rw [hres] at hbr; simp only [nwBr] at hbr
              have hjl_eq : jLE b.events = jLE tail := by rw [heB, brEvs, jLE_clean (show clean ev from hclB)]
              have hjr_eq : jRE b.events = jRE tail := by rw [heB, brEvs, jRE_clean (show clean ev from hclB)]
              have hW_p : P3.Coordinates.Window L.block.g b.left b.word b.right :=
                ⟨hg, hL_ord, hR_ord, hgap.1, hgap.2, hse, (hi'.pos b.word (mem_words (by rw [hwork']; simp))).2⟩
              have hv_p := hval'.mult b.word (by rw [hwork']; simp)
              obtain ⟨i1p, j1p, hi1p, hij1p, hj1p, hl1p, hr1p, _⟩ :=
                P3.Coordinates.primary_box hd hW_p.pos hv_p hE hB
              have hfrom_pair : ∀ oL oR,
                  pairNew b.left b.word b.right (evR b.word ev wi) sides oL oR = some (.ob lo_new hi_new att_new) →
                  (∀ (a' : ℕ) (sx : Side d), oL = .succ a' sx → b.left.hi + 2 ≤ sx.piv) →
                  (∀ (a' : ℕ) (sx : Side d), oR = .succ a' sx → sx.piv + 2 ≤ b.right.lo) →
                  isExh oL = jLE b.events → isExh oR = jRE b.events →
                  ∃ r_att ∈ att_new,
                    r_att.s = (if jLE b.events && isOb b.left then b.left.hi + 1 else lo_new) ∧
                    r_att.e = (if jRE b.events && isOb b.right then b.right.lo - 1 else hi_new) ∧
                    r_att.s ≤ r_att.e ∧ lo_new ≤ b.hull.1 ∧ b.hull.2 ≤ hi_new ∧
                    b.hull.1 ≤ r_att.s ∧ r_att.e ≤ b.hull.2 := by
                intro oL oR hp hsL hsR heL heR
                unfold pairNew at hp; simp only [applyRun_j] at hp
                unfold clNew at hp
                split at hp
                · simp at hp
                · split at hp
                  · let x1 := applyRun .L (evR b.word ev wi) sides oL
                    let x2 := applyRun .R x1.1 x1.2.1 oR
                    let r1 := ((jw (isExh oR) b.right).map fun x => x2.1.absorb x.toRec .R).getD x2.1
                    let r2 := ((jw (isExh oL) b.left).map fun x => r1.absorb x.toRec .L).getD r1
                    have hgap1 := hgap.1; have hgap2 := hgap.2
                    have hx1 : x1.1.s ≤ b.word.s ∧ x1.1.e = b.word.e ∧ b.left.hi + 2 ≤ x1.1.s := by
                      cases oL with
                      | none => simp [x1, applyRun, evR]; omega
                      | exh _ => simp [x1, applyRun, evR]; omega
                      | succ a' sx =>
                        have h1 := hsL a' sx rfl
                        simp only [x1, applyRun, succRec, evR]
                        exact ⟨min_le_left _ _, trivial, le_min (by omega) h1⟩
                    have hx2 : x2.1.s = x1.1.s ∧ b.word.e ≤ x2.1.e ∧ x2.1.e + 2 ≤ b.right.lo := by
                      cases oR with
                      | none => simp [x2, applyRun, hx1.2]; omega
                      | exh _ => simp [x2, applyRun, hx1.2]; omega
                      | succ a' sx =>
                        have h1 := hsR a' sx rfl
                        simp only [x2, applyRun, succRec, hx1.2]
                        exact ⟨trivial, le_max_left _ _, by
                          have := max_le (show b.word.e + 2 ≤ b.right.lo by omega) h1
                          omega⟩
                    have hr1_p : r1.s ≤ x2.1.s ∧ x2.1.e ≤ r1.e ∧
                        (isExh oR = true → isOb b.right = false → r1.e = b.right.hi) ∧
                        (isOb b.right = true → r1.e = x2.1.e) ∧ b.left.hi + 2 ≤ r1.s := by
                      rcases hoR : isExh oR with _ | _ <;> rcases hRb : b.right with ⟨aR, bR, attR⟩ | uR
                      · simp only [r1, jw, hoR, hRb, isOb, Bool.false_eq_true, ↓reduceIte, Option.map_none, Option.getD_none]
                        exact ⟨le_rfl, le_rfl, by simp, fun _ => trivial, by omega⟩
                      · simp only [r1, jw, hoR, hRb, isOb, Bool.false_eq_true, ↓reduceIte, Option.map_none, Option.getD_none]
                        exact ⟨le_rfl, le_rfl, by simp, by simp, by omega⟩
                      · simp only [r1, jw, hoR, hRb, isOb, ↓reduceIte, Option.map_none, Option.getD_none]
                        exact ⟨le_rfl, le_rfl, by simp, fun _ => trivial, by omega⟩
                      · have hRu : uR.s ≤ uR.e := hi'.lohi (.wd uR) (by rw [hwork', hRb]; simp)
                        rw [hRb] at hgap2 hx2
                        simp only [r1, jw, hoR, hRb, isOb, ↓reduceIte, Option.map_some, Option.getD_some, Rec.absorb, Item.lo] at hgap2 hx2 ⊢
                        have hle_s : x2.1.s ≤ uR.s := by omega
                        have hle_e : x2.1.e ≤ uR.e := by omega
                        exact ⟨min_le_left _ _, le_max_left _ _, fun _ _ => by simp only [Item.hi]; exact max_eq_right hle_e, by simp,
                          by rw [min_eq_left hle_s]; omega⟩
                    have hr2_full : r2.s ≤ r2.e ∧
                        (isOb b.left = true → b.left.hi + 2 ≤ r2.s) ∧
                        (isOb b.right = true → r2.e + 2 ≤ b.right.lo) ∧
                        (isExh oL = true → isOb b.left = false → r2.s = b.left.lo) ∧
                        (isExh oR = true → isOb b.right = false → r2.e = b.right.hi) := by
                      rcases hoL : isExh oL with _ | _ <;> rcases hLb : b.left with ⟨aL, bL, attL⟩ | uL
                      · simp only [r2, jw, hoL, hLb, isOb, Bool.false_eq_true, ↓reduceIte, Option.map_none, Option.getD_none] at hr1_p ⊢
                        exact ⟨by omega, fun _ => hr1_p.2.2.2.2, fun h => by rw [hr1_p.2.2.2.1 h]; omega, by simp, hr1_p.2.2.1⟩
                      · simp only [r2, jw, hoL, hLb, isOb, Bool.false_eq_true, ↓reduceIte, Option.map_none, Option.getD_none] at hr1_p ⊢
                        exact ⟨by omega, by simp, fun h => by rw [hr1_p.2.2.2.1 h]; omega, by simp, hr1_p.2.2.1⟩
                      · simp only [r2, jw, hoL, hLb, isOb, ↓reduceIte, Option.map_none, Option.getD_none] at hr1_p ⊢
                        exact ⟨by omega, fun _ => hr1_p.2.2.2.2, fun h => by rw [hr1_p.2.2.2.1 h]; omega, by simp, hr1_p.2.2.1⟩
                      · have hLu : uL.s ≤ uL.e := hi'.lohi (.wd uL) (by rw [hwork', hLb]; simp)
                        rw [hLb] at hgap1 hr1_p
                        simp only [r2, jw, hoL, hLb, isOb, ↓reduceIte, Option.map_some, Option.getD_some, Rec.absorb, Item.hi] at hgap1 hr1_p ⊢
                        have hle_s : uL.s ≤ r1.s := by omega
                        have hle_e : uL.e ≤ r1.e := by omega
                        exact ⟨le_trans (min_le_left _ _) (le_trans (by omega) (le_max_left _ _)),
                          by simp, fun h => by rw [max_eq_left hle_e, hr1_p.2.2.2.1 h]; omega,
                          fun _ _ => by simp only [Item.lo]; exact min_eq_right hle_s,
                          fun h1 h2 => by rw [max_eq_left hle_e]; exact hr1_p.2.2.1 h1 h2⟩
                    change attNew b.left r2 b.right (isExh oL) (isExh oR) = some (.ob lo_new hi_new att_new) at hp
                    unfold D3.Move.hull; rw [hres, ← heL, ← heR]
                    rcases hoL : isExh oL with _ | _ <;> rcases hLb : b.left with ⟨aL, bL, attL⟩ | wL <;>
                      rcases hoR : isExh oR with _ | _ <;> rcases hRb : b.right with ⟨aR, bR, attR⟩ | wR <;>
                      simp only [hoL, hoR, hLb, hRb, attNew, Option.some.injEq, Item.ob.injEq, isOb, Item.lo, Item.hi,
                        Bool.true_and, Bool.false_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at hp hL_ord hR_ord hr2_full ⊢
                    all_goals try (simp at hp; done)
                    · obtain ⟨h1, h2, h3⟩ := hp
                      have := hr2_full.2.2.1 trivial
                      let ra : Rec d := { r2 with e := aR - 1, jn := r2.jn + 1, hist := r2.hist ++ [.attach .R] }
                      refine ⟨ra, by rw [← h3]; simp [ra, Item.lo], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ((try dsimp only [ra]); try omega)
                    · obtain ⟨h1, h2, h3⟩ := hp
                      have := hr2_full.2.2.1 trivial
                      let ra : Rec d := { r2 with e := aR - 1, jn := r2.jn + 1, hist := r2.hist ++ [.attach .R] }
                      refine ⟨ra, by rw [← h3]; simp [ra, Item.lo], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ((try dsimp only [ra]); try omega)
                    · obtain ⟨h1, h2, h3⟩ := hp
                      have := hr2_full.2.1 trivial
                      let ra : Rec d := { r2 with s := bL + 1, jn := r2.jn + 1, hist := r2.hist ++ [.attach .L] }
                      refine ⟨ra, by rw [← h3]; simp [ra], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ((try dsimp only [ra]); try omega)
                    · obtain ⟨h1, h2, h3⟩ := hp
                      have := hr2_full.2.1 trivial
                      let ra : Rec d := { r2 with s := bL + 1, jn := r2.jn + 1, hist := r2.hist ++ [.attach .L] }
                      refine ⟨ra, by rw [← h3]; simp [ra], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ((try dsimp only [ra]); try omega)
                    · obtain ⟨h1, h2, h3⟩ := hp
                      have := hr2_full.2.1 trivial; have := hr2_full.2.2.1 trivial
                      let ra : Rec d := { r2 with s := bL + 1, e := aR - 1, jn := r2.jn + 2, hist := r2.hist ++ [.attach .L, .attach .R] }
                      refine ⟨ra, by rw [← h3]; simp [ra], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ((try dsimp only [ra]); try omega)
                    · obtain ⟨h1, h2, h3⟩ := hp
                      have := hr2_full.2.1 trivial
                      let ra : Rec d := { r2 with s := bL + 1, jn := r2.jn + 1, hist := r2.hist ++ [.attach .L] }
                      refine ⟨ra, by rw [← h3]; simp [ra], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ((try dsimp only [ra]); try omega)
                    · obtain ⟨h1, h2, h3⟩ := hp
                      have := hr2_full.2.2.1 trivial
                      let ra : Rec d := { r2 with e := aR - 1, jn := r2.jn + 1, hist := r2.hist ++ [.attach .R] }
                      refine ⟨ra, by rw [← h3]; simp [ra, Item.lo], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ((try dsimp only [ra]); try omega)
                  · obtain ⟨_, _, h⟩ := Option.map_eq_some_iff.mp hp; cases h
              -- Inspect `nwPair`
              have hdec_L : ∀ (g0 p0 b0 n0 : ℕ) (e0 : Ev d) (a' : ℕ) (sx : Side d),
                  decRun g0 p0 b0 n0 .L e0 = some (.succ a' sx) →
                  a' + g0 < b0 + n0 ∧ sx.piv = p0 - (a' + 1) := by
                intro g0 p0 b0 n0 e0 a' sx hd0
                cases e0 <;> simp [decRun] at hd0
                obtain ⟨⟨_, hlt⟩, rfl, rfl⟩ := hd0
                exact ⟨hlt, rfl⟩
              have hdec_R : ∀ (g0 p0 b0 n0 : ℕ) (e0 : Ev d) (a' : ℕ) (sx : Side d),
                  decRun g0 p0 b0 n0 .R e0 = some (.succ a' sx) →
                  a' + g0 < b0 + n0 ∧ sx.piv = p0 + a' + 1 := by
                intro g0 p0 b0 n0 e0 a' sx hd0
                cases e0 <;> simp [decRun] at hd0
                obtain ⟨⟨_, hlt⟩, rfl, rfl⟩ := hd0
                exact ⟨hlt, rfl⟩
              have hgbL : gapB b.left (Item.wd b.word) = b.word.s - (b.left.hi + 1) := by
                cases b.left <;> rfl
              have hgbR : gapB (Item.wd b.word) b.right = b.right.lo - (b.word.e + 1) := by
                cases b.right <;> rfl
              unfold nwPair at hbr
              rcases rl with _ | ⟨p0, i0⟩ <;> rcases rr with _ | ⟨q0, j0⟩ <;>
                rcases tail with _ | ⟨e1, _ | ⟨e2, _ | _⟩⟩ <;> simp at hbr
              · exact hfrom_pair .none .none hbr (by simp) (by simp)
                  (by rw [hjl_eq]; simp [jLE, isExh]) (by rw [hjr_eq]; simp [jRE, isExh])
              · obtain ⟨oR, hoR, hp⟩ := Option.bind_eq_some_iff.mp hbr
                have hR0 := decRun_R hoR
                rcases hr1p with hnone | hsome; · cases hnone
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hsome)
                exact hfrom_pair .none oR hp (by simp)
                  (fun a' sx hx => by
                    have h := hdec_R _ _ _ _ _ _ _ (hx ▸ hoR)
                    rw [hgbR] at h; omega)
                  (by rw [hjl_eq]; simp [jLE, isExh, hR0.2]) (by rw [hjr_eq]; simp [jRE, isExh, hR0.1])
              · obtain ⟨oL, hoL, hp⟩ := Option.bind_eq_some_iff.mp hbr
                have hL0 := decRun_L hoL
                rcases hl1p with hnone | hsome; · cases hnone
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hsome)
                exact hfrom_pair oL .none hp
                  (fun a' sx hx => by
                    have h := hdec_L _ _ _ _ _ _ _ (hx ▸ hoL)
                    rw [hgbL] at h; omega)
                  (by simp) (by rw [hjl_eq]; simp [jLE, isExh, hL0.1]) (by rw [hjr_eq]; simp [jRE, isExh, hL0.2])
              · obtain ⟨oL, hoL, hbr⟩ := Option.bind_eq_some_iff.mp hbr
                obtain ⟨oR, hoR, hp⟩ := Option.bind_eq_some_iff.mp hbr
                have hL0 := decRun_L hoL; have hR0 := decRun_R hoR
                rcases hl1p with hnone | hsomeL; · cases hnone
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hsomeL)
                rcases hr1p with hnone | hsomeR; · cases hnone
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hsomeR)
                exact hfrom_pair oL oR hp
                  (fun a' sx hx => by
                    have h := hdec_L _ _ _ _ _ _ _ (hx ▸ hoL)
                    rw [hgbL] at h; omega)
                  (fun a' sx hx => by
                    have h := hdec_R _ _ _ _ _ _ _ (hx ▸ hoR)
                    rw [hgbR] at h; omega)
                  (by rw [hjl_eq]; simp [jLE, isExh, hL0.1, hR0.2]) (by rw [hjr_eq]; simp [jRE, isExh, hL0.2, hR0.1])
          -- Now prove `OnSpan (r_att.s, r_att.e) (l'.product b).eval` directly from `P3.Coordinates.Box`!
          obtain ⟨r_att, hr_att, hrs, hre, hord_att, hlo1, hhi1, hb1, hb2⟩ := hnew_att
          have hon_att : P3.Coordinates.OnSpan (r_att.s, r_att.e) (l'.product b).eval := by
            -- Tighter `OnSpan`: in `CA1V2_P3_Outputs.lean`, `Box.left` and `Box.right` actually hold on
            -- `(b.left.hi + 2)` and `(b.right.lo - 2)` on obstacle joins, so we only need `OnSpan (r_att.s, r_att.e)`!
            -- Notice `P3.Coordinates.Box.left` starts from `b.left.hi + 2 ≥ r_att.s` and `Box.right` stops at `b.right.lo - 2 ≤ r_att.e`.
            have hgood : ∀ y ∈ l'.work, P3.Coordinates.Good l' y := fun y hy => by
              rintro v' rfl; exact ⟨hval'.mult _ hy, (hi'.pos v' (mem_words hy)).2⟩
            have hW : P3.Coordinates.Window L.block.g b.left b.word b.right :=
              ⟨hg, hL_ord, hR_ord, hgap.1, hgap.2, hse, (hi'.pos b.word (mem_words (by rw [hwork']; simp))).2⟩
            have hb_g := hgood b.left (by rw [hwork']; simp)
            have hc_g := hgood b.right (by rw [hwork']; simp)
            have hv_g := hval'.mult b.word (by rw [hwork']; simp)
            -- Directly build `Box r_att.s r_att.e (l'.product b) []` by cases on `brOf`
            have hbox_eval : ∀ {s0 e0 : ℕ} {f0 : D3.Factor d},
                P3.Coordinates.Box s0 e0 f0 [] → P3.Coordinates.OnSpan (s0, e0) f0.eval := by
              intro s0 e0 f0 hbx
              exact hbx.output (y := .ob lo_new hi_new att_new) trivial (by intro _ h; cases h)
            unfold nw at hnw; obtain ⟨B, hB, hbr⟩ := Option.bind_eq_some_iff.mp hnw
            obtain ⟨heB, hclB⟩ := brOf_spec hB
            have hpb := P3.Coordinates.primary_box hd hW.pos hv_g hE hB
            have hprod_eq : l'.product b =
                (((D3.primary b.word (l'.free b.word) b.events).times
                  (D3.runProduct b.runs)).times
                  (l'.neighbor (jRE b.events) b.right)).times
                  (l'.neighbor (jLE b.events) b.left) := rfl
            rw [hprod_eq]
            unfold D3.Move.runs; rw [hB]
            cases B with
            | fin ev wi st mk => rw [hres] at hbr; simp [nwBr] at hbr
            | tp ev =>
              have hjL : jLE b.events = false := by rw [heB, brEvs, jLE_clean (show clean ev from hclB)]; rfl
              have hjR : jRE b.events = true := by rw [heB, brEvs, jRE_clean (show clean ev from hclB)]; rfl
              rw [hjL, hjR]
              have hrb_ob : isOb b.right = true := by
                simp only [nwBr] at hbr; split at hbr
                · cases hRb : b.right with
                  | ob _ _ _ => rfl
                  | wd u' => cases hu' : u'.st <;> simp [hRb, tpNew, hu', hres] at hbr
                · simp at hbr
              have hlo_eq : lo_new = b.word.s := by
                simp only [nwBr] at hbr; split at hbr
                · cases hRb : b.right with
                  | wd u' => cases hu' : u'.st <;> simp [hRb, tpNew, hu', hres] at hbr
                  | ob _ _ _ => simp [hRb, tpNew, evR, hres] at hbr; exact hbr.1.symm
                · simp at hbr
              have hr_s : r_att.s = b.word.s := by simp [hrs, hjL, hlo_eq]
              have hr_e : r_att.e = b.right.lo - 1 := by simp [hre, hjR, hrb_ob]
              rw [hr_s, hr_e]
              have hbx : P3.Coordinates.Box b.word.s (b.right.lo - 1)
                  ((D3.primary b.word (l'.free b.word) b.events).times (D3.runProduct [])) [] :=
                hpb.emptyRuns.widen le_rfl (by omega)
              have hbxR : P3.Coordinates.Box b.word.s (b.right.lo - 1)
                  (((D3.primary b.word (l'.free b.word) b.events).times (D3.runProduct [])).times
                    (l'.neighbor true b.right)) [] := by
                cases hRb : b.right with
                | wd _ => simp [hRb, isOb] at hrb_ob
                | ob _ _ _ => rw [hRb] at hbx; exact hbx.emptyR
              exact hbox_eval hbxR.emptyR
            | tm ev p0 =>
              have hjL : jLE b.events = true := by rw [heB, brEvs, jLE_clean (show clean ev from hclB)]; rfl
              have hjR : jRE b.events = false := by rw [heB, brEvs, jRE_clean (show clean ev from hclB)]; rfl
              rw [hjL, hjR]
              have hlb_ob : isOb b.left = true := by
                simp only [nwBr] at hbr; split at hbr
                · cases hLb : b.left with
                  | ob _ _ _ => rfl
                  | wd u' => simp only [hLb, tmNew] at hbr; split at hbr <;> simp [hres] at hbr
                · simp at hbr
              have hhi_eq : hi_new = b.word.e := by
                simp only [nwBr] at hbr; split at hbr
                · cases hLb : b.left with
                  | wd u' => simp only [hLb, tmNew] at hbr; split at hbr <;> simp [hres] at hbr
                  | ob _ _ _ => simp [hLb, tmNew, evR, hres] at hbr; exact hbr.2.1.symm
                · simp at hbr
              have hr_s : r_att.s = b.left.hi + 1 := by simp [hrs, hjL, hlb_ob]
              have hr_e : r_att.e = b.word.e := by simp [hre, hjR, hhi_eq]
              rw [hr_s, hr_e]
              have hbx : P3.Coordinates.Box (b.left.hi + 1) b.word.e
                  ((((D3.primary b.word (l'.free b.word) b.events).times (D3.runProduct [])).times
                    (l'.neighbor false b.right)).times (l'.neighbor true b.left))
                  (D3.primary b.word (l'.free b.word) b.events).forward := by
                have h1 := hpb.emptyRuns.emptyR.widen (by omega : b.left.hi + 1 ≤ b.word.s - 1) le_rfl
                cases hLb : b.left with
                | wd _ => simp [hLb, isOb] at hlb_ob
                | ob _ _ _ => rw [hLb] at h1; exact h1.emptyR
              exact hbx.output (y := .ob lo_new hi_new att_new) trivial (by intro _ h; cases h)
            | pair ev wi sides rl rr tail =>
              have hjL : jLE b.events = jLE tail := by rw [heB, brEvs, jLE_clean (show clean ev from hclB)]
              have hjR : jRE b.events = jRE tail := by rw [heB, brEvs, jRE_clean (show clean ev from hclB)]
              rw [hjL, hjR]
              obtain ⟨i1, j1, hi1, hij1, hj1, hl1, hr1, hpf⟩ := hpb
              simp only [nwBr] at hbr
              obtain ⟨i2, j2, hi2, hl2, hr2, hj2, hy2, hz2, hpb2⟩ :=
                P3.Coordinates.pair_box hW (a := evR b.word ev wi) rfl rfl hi1 hij1 hj1 hl1 hr1 hpf hbr
              rw [hres] at hy2 hz2
              simp only [Item.lo, Item.hi] at hy2 hz2
              have hLS_le_e : P3.Coordinates.LS b.left (jLE tail) i2 ≤ j2 := by
                unfold P3.Coordinates.LS; split <;> omega
              have hi2_le_e : i2 ≤ r_att.e := by
                rw [hre, hjR]; cases hjR' : jRE tail <;> cases hRb : b.right <;>
                  simp only [hjR', hRb, isOb, Item.hi, Item.lo, Bool.true_and, Bool.false_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at hz2 hj2 hR_ord ⊢ <;> omega
              have hr_s_le : r_att.s ≤ P3.Coordinates.LS b.left (jLE tail) i2 := by
                rw [hrs, hjL]; unfold P3.Coordinates.LS
                cases hjL' : jLE tail <;> cases hLb : b.left <;>
                  simp only [hjL', hLb, isOb, Item.hi, Item.lo, Bool.true_and, Bool.false_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at hy2 hi2 hL_ord ⊢ <;> omega
              have hR_le_e : P3.Coordinates.RS b.right (jRE tail) j2 ≤ r_att.e := by
                rw [hre, hjR]; unfold P3.Coordinates.RS
                cases hjR' : jRE tail <;> cases hRb : b.right <;>
                  simp only [hjR', hRb, isOb, Item.hi, Item.lo, Bool.true_and, Bool.false_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at hz2 hj2 hR_ord ⊢ <;> omega
              have hbxR : P3.Coordinates.Box (P3.Coordinates.LS b.left (jLE tail) i2) r_att.e
                  (((D3.primary b.word (l'.free b.word) b.events).times
                    (D3.runProduct (tail.filterMap (D3.runEvent rl rr)))).times
                    (l'.neighbor (jRE tail) b.right)) (l'.neighbor (jRE tail) b.right).forward := by
                cases hjR' : jRE tail with
                | false =>
                  have heq_e : r_att.e = j2 := by rw [hre, hjR, hjR']; simp [hjR'] at hz2 ⊢; exact hz2
                  rw [heq_e]; rw [hjR'] at hpb2; exact hpb2.emptyR
                | true =>
                  cases hRb : b.right with
                  | ob _ _ _ =>
                    simp only [hjR', hRb, P3.Coordinates.RS, isOb, Bool.true_and, ↓reduceIte] at hpb2 hR_le_e
                    exact (hpb2.widen le_rfl hR_le_e).emptyR
                  | wd uR =>
                    have heq_e : r_att.e = P3.Coordinates.stopR (.wd uR) true j2 := by
                      rw [hre, hjR, hjR', hRb]; simp [P3.Coordinates.stopR, isOb, Item.hi]
                      rw [hjR', hRb] at hz2; exact hz2
                    rw [heq_e]
                    rw [hjR', hRb] at hpb2
                    exact P3.Coordinates.Box.right (r := true) (hRb ▸ hc_g) (hRb ▸ hR_ord)
                      hLS_le_e (by rw [hRb] at hj2; omega) hpb2
              have hbxLR : P3.Coordinates.Box r_att.s r_att.e
                  ((((D3.primary b.word (l'.free b.word) b.events).times
                    (D3.runProduct (tail.filterMap (D3.runEvent rl rr)))).times
                    (l'.neighbor (jRE tail) b.right)).times
                    (l'.neighbor (jLE tail) b.left)) (l'.neighbor (jRE tail) b.right).forward := by
                cases hjL' : jLE tail with
                | false =>
                  have heq_s : r_att.s = i2 := by rw [hrs, hjL, hjL']; simp [hjL'] at hy2 ⊢; exact hy2
                  rw [heq_s]; rw [hjL'] at hbxR; exact hbxR.emptyR
                | true =>
                  cases hLb : b.left with
                  | ob _ _ _ =>
                    simp only [hjL', hLb, P3.Coordinates.LS, isOb, Bool.true_and, ↓reduceIte] at hbxR hr_s_le
                    exact (hbxR.widen hr_s_le le_rfl).emptyR
                  | wd uL =>
                    have heq_s : r_att.s = P3.Coordinates.startL (.wd uL) true i2 := by
                      rw [hrs, hjL, hjL', hLb]; simp [P3.Coordinates.startL, isOb, Item.lo]
                      rw [hjL', hLb] at hy2; exact hy2
                    rw [heq_s]
                    rw [hjL', hLb] at hbxR
                    exact P3.Coordinates.Box.left (l := true) (hLb ▸ hb_g) (hLb ▸ hL_ord)
                      hi2_le_e (by rw [hLb] at hi2; omega) hbxR
              exact hbxLR.output (y := .ob lo_new hi_new att_new) trivial (by intro _ h; cases h)
          exact ⟨lo_new, hi_new, att_new, hmem_res, r_att, hr_att, hon_att, hord_att, hlo1, hhi1, hb1, hb2⟩
        · exact hcarry zF hzF'
    · rw [List.mem_singleton] at hstep; subst a
      obtain rfl := Option.some.inj (hl'.symm.trans hl)
      exact ih a' ha' l' hl' zF hzF

end ReplayLocality

end CritFPTAS.CA1V2J.P7.altAgy
