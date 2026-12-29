import CritFPTAS.CA1V2_P7K_S6_g_5a

/-!
# CA-1 v2, P7K, Step 6, piece 6g5 (part b): the data of a side option

For a side incidence of a residual history, every option row is a label of `labelsAt` at a real
side slot of a pivot inside the word, annotated with the word's tie name, and its canonical index
is the ordinary window `(v.s, span, offset, role·(d+2)+slot)` with physical label `(pivot, slot)`
(`side_data`). Facts from agy `word_clean`, `clean_slot_full` (CA1V2_P7_alt_agy_Geom.lean:146,248)
and `Inv.pos`/`WWord.StPos`.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P7K.S6.G
open Finset MeasureTheory AH ReadoutAsm CA2 SC.Phi SC.Words
open AH.N.RD8S (slotL)

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

variable {d m : ℕ}

section Labels
variable (x : Instc d) (w : Word d x.t)

theorem labelsAt_props {i : ℕ} {s : Fin d} {lab : RowD} (h : lab ∈ labelsAt x w i s) :
    lab.pos = i ∧ lab.slot = some s.val := by
  unfold labelsAt at h
  rcases List.mem_cons.mp h with rfl | h
  · exact ⟨rfl, rfl⟩
  · unfold D4.outputs at h
    obtain ⟨path, _, h⟩ := List.mem_flatMap.mp h
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨rfl, rfl⟩
    · obtain ⟨q, _, h⟩ := List.mem_flatMap.mp h
      rcases List.mem_cons.mp h with rfl | h
      · exact ⟨rfl, rfl⟩
      · obtain ⟨⟨e, test⟩, _, h⟩ := List.mem_filterMap.mp h
        by_cases hqe : q = e
        · simp [hqe] at h
        · simp only [hqe, ↓reduceIte, Option.some.injEq] at h
          subst h
          exact ⟨rfl, rfl⟩

theorem mem_sideIncs {ws : List (WWord d)} {z : WWord d × Role × Side d} (h : z ∈ sideIncs ws) :
    ∃ v ∈ ws, z.1 = v ∧
      ((∃ a b, v.st = .CO a b ∧ ((z.2.1 = .oA ∧ z.2.2 = a) ∨ (z.2.1 = .oB ∧ z.2.2 = b))) ∨
        (∃ a, v.st = .CP a ∧ z.2.1 = .p ∧ z.2.2 = a)) := by
  unfold sideIncs at h
  obtain ⟨v, hv, h⟩ := List.mem_flatMap.mp h
  refine ⟨v, hv, ?_⟩
  revert h
  cases hst : v.st with
  | CO a b =>
    intro h
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at h
    rcases h with rfl | rfl
    · exact ⟨rfl, Or.inl ⟨a, b, rfl, Or.inl ⟨rfl, rfl⟩⟩⟩
    · exact ⟨rfl, Or.inl ⟨a, b, rfl, Or.inr ⟨rfl, rfl⟩⟩⟩
  | CP a =>
    intro h
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at h
    subst h
    exact ⟨rfl, Or.inr ⟨a, rfl, rfl, rfl⟩⟩
  | _ => intro h; simp at h

end Labels

section Side
variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d)
local notation "L₀" => (plan hd Q ε h)

theorem roleNo_le (ro : Role) : 1 ≤ D4.roleNo ro ∧ D4.roleNo ro ≤ 3 := by
  cases ro <;> simp [D4.roleNo]

/-- The data of a side option. -/
theorem side_data (hx : OK (L₀).K ε p x) {w : Word d x.t} (hw : x.P.live w)
    {r : Replay d x.t} (hr : r ∈ P7.residual L₀ p x w) {js : List (Option ℕ)}
    (k : Fin (sideIncs (words r.work)).length) {q : D4.Inc d}
    (hq : q ∈ optList x w r js (.inl k)) :
    ∃ (s : Fin d) (win : D6.Window d x.t),
      ((sideIncs (words r.work)).get k).2.2.piv ∈ Icc ((sideIncs (words r.work)).get k).1.s
        ((sideIncs (words r.work)).get k).1.e ∧
      ((sideIncs (words r.work)).get k).1.e + (L₀).block.g < x.t ∧
      q.1 ∈ labelsAt x w ((sideIncs (words r.work)).get k).2.2.piv s ∧
      q = D4.annotate ((sideIncs (words r.work)).get k).1.s
        (some ⟨((sideIncs (words r.work)).get k).1.hist, ((sideIncs (words r.work)).get k).1.s,
          ((sideIncs (words r.work)).get k).2.1, false⟩) q.1 ∧
      s ∈ D6.sides x w ((sideIncs (words r.work)).get k).2.2.piv ∧
      D6.index x (recOf x (P7.slot0 hd) r (.inl k)) q = some (.inl win) ∧
      ConcreteD.Idx13.st (Sum.inl win : D6.Index d x.t) = ((sideIncs (words r.work)).get k).1.s ∧
      ConcreteD.Idx13.len (Sum.inl win : D6.Index d x.t) =
        ((sideIncs (words r.work)).get k).1.e + 1 - ((sideIncs (words r.work)).get k).1.s ∧
      D6.physical x w (.inl win) = some (((sideIncs (words r.work)).get k).2.2.piv, s) := by
  classical
  have hR : 1 ≤ p.R := hx.1
  have hg : 2 ≤ (L₀).block.g := le_trans (by decide : 2 ≤ 6) (le_max_left _ _)
  have hfin : r ∈ finals L₀ p x (permanents x.P w) := (List.mem_filter.mp hr).1
  simp only [optList, List.mem_filter, decide_eq_true_eq] at hq
  simp only [recOf]
  have hmem : (sideIncs (words r.work)).get k ∈ sideIncs (words r.work) := List.get_mem _ k
  generalize (sideIncs (words r.work)).get k = z at hq hmem ⊢
  rcases z with ⟨v, ro, a⟩
  obtain ⟨v₀, hv, hvv, hcases⟩ := mem_sideIncs hmem
  simp only at hvv hcases
  subst hvv
  have hvw : Item.wd v ∈ r.work := by
    unfold words at hv
    obtain ⟨it, hit, he⟩ := List.mem_filterMap.mp hv
    cases it with
    | wd v' => simp only [Option.some.injEq] at he; subst he; exact hit
    | ob => simp at he
  obtain ⟨hs1, hse, het, _, hclean⟩ := P7.altAgy.word_clean L₀ p x w hR hg hw hfin hvw
  have hpos : 1 ≤ v.s ∧ v.StPos := by
    have hfin' := hfin
    change r ∈ P3.layer L₀ p x w (rounds L₀ p x (permanents x.P w)) at hfin'
    exact (P3.layer_valid p x L₀ w hR hg hfin').1.pos v hv
  have hpiv : a.piv ∈ Icc v.s v.e := by
    have hst := hpos.2
    unfold WWord.StPos at hst
    rcases hcases with ⟨a', b', hst', hab⟩ | ⟨a', hst', _, hza⟩
    · rw [hst'] at hst
      rcases hab with ⟨_, hza⟩ | ⟨_, hzb⟩
      · rw [hza]; exact mem_Icc.mpr ⟨hst.2.1, hst.2.2.1⟩
      · rw [hzb]; exact mem_Icc.mpr ⟨hst.2.2.2.1, hst.2.2.2.2⟩
    · rw [hst'] at hst; rw [hza]; exact mem_Icc.mpr hst
  have hpt : a.piv < x.t := by have := mem_Icc.mp hpiv; omega
  obtain ⟨hmenu, _⟩ := hq
  unfold sideMenuL at hmenu
  rw [dif_pos hpt] at hmenu
  obtain ⟨l, _, hl⟩ := List.mem_flatMap.mp hmenu
  set J := slotL (letterAt w ⟨a.piv, hpt⟩)
  set s := D2.sideSlot J l with hs
  obtain ⟨lab, hlab, rfl⟩ := List.mem_map.mp hl
  have hlp := labelsAt_props x w hlab
  have hsJ : s ≠ J := by
    obtain ⟨n, hn⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
    subst hn
    exact Fin.succAbove_ne J l
  have hside : s ∈ D6.sides x w a.piv := by
    have hfull := P7.altAgy.clean_slot_full x w hw hs1 (by omega) hclean hpiv
    exact hfull.2.2 s hsJ
  -- the index
  have hsd : s.val < d := s.isLt
  have hr1 := roleNo_le ro
  let r' := D4.roleNo ro * (d + 2) + s.val
  have hr' : r' < D0.roles d := by
    unfold D0.roles; simp only [r']; nlinarith
  have hvs : v.s < x.t + 1 := by omega
  have hspan : v.e + 1 - v.s < x.t + 2 := by omega
  have hoff : a.piv - v.s < x.t + 2 + 1 := by have := mem_Icc.mp hpiv; omega
  let win : D6.Window d x.t := (⟨v.s, hvs⟩, ⟨v.e + 1 - v.s, hspan⟩, ⟨a.piv - v.s, hoff⟩, ⟨r', hr'⟩)
  refine ⟨s, win, hpiv, het, hlab, rfl, hside, ?_, rfl, rfl, ?_⟩
  · -- `D6.index`
    unfold D6.index
    have h2 : v.toRec.span = v.e + 1 - v.s := rfl
    simp [D4.annotate, hlp.2, hlp.1, canonRec, D6.atFin, h2, hvs, hspan, hoff, hr', win, r']
  · -- `D6.physical`
    show D6.request x w win = _
    unfold D6.request
    have hj : v.s + (a.piv - v.s) = a.piv := by have := mem_Icc.mp hpiv; omega
    have hdiv : r' / (d + 2) = D4.roleNo ro := by
      simp only [r']
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega : 0 < d + 2),
        Nat.div_eq_of_lt (by omega : s.val < d + 2), zero_add]
    have hmod : r' % (d + 2) = s.val := by
      simp only [r']
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega : s.val < d + 2)]
    simp only [win, hj, hdiv, hmod]
    rw [if_pos ⟨hpt, by have := mem_Icc.mp hpiv; omega, by omega⟩]
    simp [D6.atFin, hsd, hside]

end Side

end CritFPTAS.CA1V2J.P7K.S6.G
end
