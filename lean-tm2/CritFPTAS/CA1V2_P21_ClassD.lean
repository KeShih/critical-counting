import CritFPTAS.CA1V2I
import CritFPTAS.CA1V2_P23
import CritFPTAS.CA1V2_P23_Run
import CritFPTAS.CA1V2_P16_Replay
import CritFPTAS.CA1V2_P7_Frontier

/-!
# Risk probe: D9.replay true (vacant) against the D8 β-average for class D.

Scratch only. Section ConstCD is copied from CA1V2_P21_alt_agy_Values.lean:30–259
(spin independence of `.CD` tables), here compiled in isolation.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.RiskD9
open Finset MeasureTheory AH AH.N ReadoutAsm CA2 SC.Phi SC.Words
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

variable {d m t : ℕ}

section ConstCD
open D3 SC.Phi.N.lemmaB_inj_aux
variable {g : ℕ}

def ConstCD (l : Layer d) : Prop :=
  ∀ u, .wd u ∈ l.work → u.st.cdPiv.isSome → ∀ σ τ, l.free u σ = l.free u τ

private lemma not_cd_stOf {mk : Bool} {n : ℕ} {xs : List (Side d)} {j : Option ℕ} {st : WSt d}
    (h : stOf mk n xs j = some st) : st.cdPiv.isSome = false := by
  unfold stOf at h
  split_ifs at h
  · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h; rfl
  · cases xs with
    | nil => cases h
    | cons x xs =>
      cases xs with
      | nil => cases h
      | cons y ys => cases h; rfl
  · cases xs with
    | nil => cases h
    | cons x xs => cases j <;> (cases h; rfl)
  · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h; rfl

private lemma not_cd_clNew {b c : Item d} {a : SC.Phi.Rec d} {mk : Bool} {xs : List (Side d)}
    {l r : Bool} {u : WWord d} (h : clNew b a mk xs l r c = some (.wd u)) :
    u.st.cdPiv.isSome = false := by
  unfold clNew at h
  split at h
  · contradiction
  dsimp only at h
  split at h
  · cases b <;> cases c <;> cases l <;> cases r <;> simp [attNew] at h
  · obtain ⟨st, hst, hu⟩ := Option.map_eq_some_iff.mp h
    cases Item.wd.inj hu
    exact not_cd_stOf hst

private lemma not_cd_nwPair {g : ℕ} {b c : Item d} {v u : WWord d} {a : SC.Phi.Rec d}
    {xs : List (Side d)} {ls rs : Option D2.Span} {es : List (Ev d)}
    (h : nwPair g b v c a xs ls rs es = some (.wd u)) : u.st.cdPiv.isSome = false := by
  unfold nwPair at h
  split at h
  · exact not_cd_clNew h
  · obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h; exact not_cd_clNew h
  · obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h; exact not_cd_clNew h
  · obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h; exact not_cd_clNew h
  · contradiction

private lemma chBr_cd {w : WWord d} {es : List (Ev d)} {p : ℕ} {E : List (Ev d)}
    {ev : List (Ev d)} {wi : List (ℕ × ℕ)} {i : ℕ} {mk : Bool}
    (h : chBr w es p E = some (.fin ev wi (.CD i) mk)) : E = [.sM] ∧ p = i := by
  unfold chBr at h
  split at h
  · cases h; exact ⟨rfl, rfl⟩
  · split at h
    · split at h
      · cases h
      · cases h
    · cases h
  · cases h
  · cases h
  · cases h

private lemma fin_cd {w : WWord d} {E : List (Ev d)} {ev : List (Ev d)} {wi : List (ℕ × ℕ)}
    {i : ℕ} {mk : Bool} (h : brOf w E = some (.fin ev wi (.CD i) mk)) :
    (w.st = .U2 i .M ∧ E = [.rowC0]) ∨
      (∃ y : Side d, w.st = .U1 y ∧ y.piv = i ∧ E = [.rowB0, .sM]) ∨
      (w.st = .U2 i .F ∧ E = [.rowC0, .sM]) := by
  unfold brOf at h
  split at h <;> (try cases h)
  · rename_i hm hst
    obtain ⟨h1, h2⟩ := chBr_cd h
    subst h1
    exact Or.inr (Or.inl ⟨_, hst, h2, rfl⟩)
  · rename_i hm hst
    exact Or.inl ⟨hst, rfl⟩
  · rename_i hm hst
    obtain ⟨h1, h2⟩ := chBr_cd h
    subst h1; subst h2
    exact Or.inr (Or.inr ⟨hst, rfl⟩)

private lemma cd_move_const (l : Layer d) (b : Move d) {u : WWord d}
    (hm : b ∈ moves g l.work) (hr : b.result = .wd u) (hcd : u.st.cdPiv.isSome) :
    ∀ σ τ, ((l.product b).multiplier u.st) σ = ((l.product b).multiplier u.st) τ := by
  obtain ⟨_, _, hnw⟩ := P3.Coordinates.move_focus (l := l) hm
  rw [hr] at hnw
  obtain ⟨B, hB, ho⟩ := Option.bind_eq_some_iff.mp hnw
  obtain ⟨he, hcl⟩ := brOf_spec hB
  cases B with
  | pair ev wi xs a z tail =>
    exact False.elim (Bool.noConfusion ((not_cd_nwPair ho).symm.trans hcd))
  | tp ev =>
    simp only [nwBr] at ho
    split at ho
    · cases hc : b.right with
      | ob => simp [tpNew, hc] at ho
      | wd w =>
        cases hw : w.st <;> simp [tpNew, hc, hw] at ho
        · subst ho; simp [WSt.cdPiv] at hcd
        · subst ho; simp [WSt.cdPiv] at hcd
        · subst ho; simp [WSt.cdPiv] at hcd
    · contradiction
  | tm ev j =>
    simp only [nwBr] at ho
    split at ho
    · cases hb : b.left with
      | ob => simp [tmNew, hb] at ho
      | wd w =>
        simp only [tmNew, hb] at ho
        split at ho
        · cases Item.wd.inj (Option.some.inj ho)
          simp [WSt.cdPiv] at hcd
        · contradiction
    · contradiction
  | fin ev wi st mk =>
    simp only [nwBr, Option.some.injEq] at ho
    cases Item.wd.inj ho
    simp only [brPre] at hcl
    have hjl : jLE b.events = false := by rw [he, brEvs]; exact jLE_of_clean hcl
    have hjr : jRE b.events = false := by rw [he, brEvs]; exact jRE_of_clean hcl
    have hruns : b.runs = [] := by unfold Move.runs; rw [hB]
    have hprod : l.product b = primary b.word (l.free b.word) b.events := by
      simp only [Layer.product, hjl, hjr, Layer.neighbor, hruns, runProduct, Factor.times]
      cases primary b.word (l.free b.word) b.events
      simp
    rw [hprod]
    have hst' : st.cdPiv.isSome := hcd
    obtain ⟨i, rfl⟩ : ∃ i, st = .CD i := by
      cases st <;> simp [WSt.cdPiv] at hst' ⊢
    rcases fin_cd hB with ⟨hs, hev⟩ | ⟨y, hs, hy, hev⟩ | ⟨hs, hev⟩
    · intro σ τ
      simp [primary, hs, hev, Factor.multiplier, Factor.eval, keptSides, keptForward]
    · subst hy
      intro σ τ
      simp [primary, hs, hev, chain, Factor.multiplier, Factor.eval, keptSides, keptForward]
    · intro σ τ
      simp [primary, hs, hev, chain, Factor.multiplier, Factor.eval, keptSides, keptForward]


private lemma constCD_advance (l : Layer d) (b : Move d) (hm : b ∈ moves g l.work)
    (hc : ConstCD l) : ConstCD (l.applyMove b) := by
  intro u hu hcd σ τ
  cases hr : b.result with
  | ob lo hi att =>
    simp only [Layer.applyMove, hr] at hu ⊢
    rcases P3.Cut.old_or_result hm hu with hu' | h
    · exact hc u hu' hcd σ τ
    · rw [hr] at h; cases h
  | wd v =>
    simp only [Layer.applyMove, hr] at hu ⊢
    simp only [Function.update_apply]
    split
    · next heq =>
      subst u
      exact cd_move_const l b hm hr hcd σ τ
    · next hne =>
      rcases P3.Cut.old_or_result hm hu with hu' | h
      · exact hc u hu' hcd σ τ
      · rw [hr] at h; exact (hne (Item.wd.inj h)).elim

theorem single_constCD (hd : 2 ≤ d) (L : Plan d) (p : Par) (x : Instc d)
    (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g) {n : ℕ} {a : Replay d x.t}
    (ha : a ∈ P23.sentinel L p x n) (hc : P23.Clean a) :
    ∀ l, D9.layer L p {a with fixed := []} = some l → ConstCD l := by
  induction n generalizing a with
  | zero =>
    obtain ⟨s, _, rfl⟩ := List.mem_map.mp ha
    intro l hl u hu hcd
    obtain ⟨_, l', hl', hw', _, _⟩ := P23.local_clean L p x hd hr hg ha hc
    cases Option.some.inj (hl.symm.trans hl')
    rw [hw'] at hu
    obtain ⟨z, _, he⟩ := List.mem_map.mp hu
    unfold D2.item at he
    split at he
    · cases Item.wd.inj he
      unfold D2.freeWord D2.lastState at hcd
      split at hcd
      · dsimp only at hcd; split at hcd <;> simp [WSt.cdPiv] at hcd
      · simp [WSt.cdPiv] at hcd
    · contradiction
  | succ n ih =>
    have hn := (P23.sentinel_valid L p x hr hg ha).1
    have ht := P23.time_bound L p x hr hg ha
    rw [P23.sentinel_succ] at ha
    obtain ⟨b, hb, h⟩ := List.mem_flatMap.mp ha
    unfold reduce at h
    split at h
    · obtain ⟨⟨r, j⟩, hj, rfl⟩ := List.mem_map.mp h
      have hm : r ∈ moves L.block.g b.work :=
        List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp hj)
      have hi := (P23.sentinel_valid L p x hr hg hb).1
      obtain ⟨hc', v, hv⟩ := P23.clean_advance hg hi hm hn ht hc
      obtain ⟨_, lb, hlb, hwb, _, _⟩ := P23.local_clean L p x hd hr hg hb hc'
      have hcb := ih hb hc' lb hlb
      intro l hl
      have hstep : D9.layer L p {advance L.block.g ∅ b r j with fixed := []} = some (lb.applyMove r) := by
        have hloc := P23.local_move_self hd L.block.g j (insert 0 (insert x.t ∅)) hm
        unfold D9.layer at hlb ⊢
        simp only [advance, List.foldlM_append, List.foldlM_cons, List.foldlM_nil]
        unfold D4.blockers at hlb ⊢
        simp only [hlb]
        simp [hwb]
        exact ⟨r, hloc, rfl⟩
      cases Option.some.inj (hl.symm.trans hstep)
      exact constCD_advance lb r (hwb.symm ▸ hm) hcb
    · rw [List.mem_singleton.mp h] at hc ⊢
      exact ih hb hc

end ConstCD

/-! ## Class D rows carry no tie names, so `D8.resolved` is empty -/

section Resolved
open D4

theorem product_mem {α : Type} {menus : List (List α)} {l : List α}
    (h : l ∈ D4.product menus) : ∀ z ∈ l, ∃ s ∈ menus, z ∈ s := by
  induction menus generalizing l with
  | nil => simp [D4.product] at h; simp [h]
  | cons s ss ih =>
    rw [D4.product] at h
    obtain ⟨u, hu, h'⟩ := List.mem_flatMap.mp h
    obtain ⟨l', hl', rfl⟩ := List.mem_map.mp h'
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact ⟨s, List.mem_cons_self, hu⟩
    · obtain ⟨s', hs', hz'⟩ := ih hl' z hz
      exact ⟨s', List.mem_cons_of_mem _ hs', hz'⟩

theorem rows_project (J : IRec d) (qs : List (Inc d)) : D4.rows (D4.project J qs) = qs := by
  simp only [D4.rows, D4.project]
  induction qs with
  | nil => rfl
  | cons q qs ih => simp [ih]

/-- Wiring changes the destination fields of an incidence, never its tie name. -/
theorem matchInput_nm {q y r : Inc d} (h : D4.matchInput q y = some r) : r.2.nm = q.2.nm := by
  unfold D4.matchInput at h
  cases hq : q.1.matIO with
  | none => simp [hq] at h
  | some qe =>
    cases hy : y.1.matIO with
    | none => simp [hq, hy] at h
    | some ya =>
      simp only [hq, hy] at h
      by_cases hg : q.2.wd ≠ y.2.wd ∧ qe.2 = ya.1
      · simp [hg] at h
        rw [← h]
      · simp [hg] at h

theorem land_nm {x : Instc d} {w : Word d x.t} {q r : Inc d} {a : Key x.V} {D : Declaration x.V}
    (h : D4.land x w q a D = some r) : r.2.nm = q.2.nm := by
  unfold D4.land at h
  by_cases hg : q.2.wd ≠ D.owner ∨ D.str
  · simp only [hg, guard, if_true] at h
    cases hf : D.faces.zipIdx.find? (fun z => decide (a ∈ z.1.tags)) with
    | none => simp [hf] at h
    | some fn =>
      simp [hf] at h
      rw [← h]
  · simp [hg] at h

/-- Wiring changes the destination fields of an incidence, never its tie name. -/
theorem arrows_nm {x : Instc d} {w : Word d x.t} {ds : List (Declaration x.V)}
    {rs : List (Inc d)} {q₀ q : Inc d} (h : q ∈ D4.arrows x w ds rs q₀) :
    q.2.nm = q₀.2.nm := by
  unfold D4.arrows at h
  split at h
  · obtain ⟨y, _, hy⟩ := List.mem_filterMap.mp h
    exact matchInput_nm hy
  · split at h
    · split at h
      · obtain ⟨D, _, hy⟩ := List.mem_filterMap.mp h
        exact land_nm hy
      · simp at h
    · cases List.mem_singleton.mp h; rfl

theorem terminal_restrict (g R : ℕ) (a : Replay d t) (b : Block d) :
    D4.terminal (D4.restrictTo g R a b) = b.terminal := by
  change (b.stretch.map Item.wd ++ [b.terminal]).getLast?.getD _ = _
  simp

variable (L : Plan d) (p : Par) (x : Instc d)

/-- Every row of a frame on a history ending in a completed D word has no tie name. -/
theorem frames_nm {w : Word d x.t} {h : Replay d x.t} {F : Frame d x.t}
    (hF : F ∈ D4.frames L p x w h) {v : WWord d} (hv : D4.terminal h = .wd v)
    (hcd : v.st.cdPiv.isSome) : F.hist = h ∧ ∀ q ∈ D4.rows F.recd, q.2.nm = none := by
  obtain ⟨s, _, hF1⟩ := List.mem_flatMap.mp hF
  obtain ⟨front, hfront, hF2⟩ := List.mem_flatMap.mp hF1
  obtain ⟨back, hback, rfl⟩ := List.mem_map.mp hF2
  refine ⟨rfl, fun q hq => ?_⟩
  change q ∈ D4.rows (D4.project _ (front ++ back)) at hq
  rw [rows_project] at hq
  rcases List.mem_append.mp hq with hq | hq
  · obtain ⟨sm, hsm, hqs⟩ := product_mem hfront q hq
    obtain ⟨ij, _, rfl⟩ := List.mem_map.mp hsm
    unfold D4.stopped at hqs
    dsimp only at hqs
    split at hqs
    · obtain ⟨r, _, rfl⟩ := List.mem_map.mp hqs; rfl
    · simp at hqs
  · unfold D4.terminalRows at hback
    rw [hv] at hback
    cases hst : v.st <;> simp only [hst, WSt.cdPiv, Option.isSome] at hcd hback
    all_goals try contradiction
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hback
    cases List.mem_singleton.mp hq
    obtain ⟨r', _, rfl⟩ := List.mem_map.mp hr
    rfl

/-- On any one-block occurrence whose terminal is a completed D word,
`D8.resolved` is empty. Hence the indicator in `D8.replayFactor` and in
`D9.replay false` compares two empty lists and is always true. -/
theorem resolved_split {a : Replay d x.t} {c : List (Part d x.t)} (hsp : c ∈ split L p x a)
    {J : Part d x.t} (hJc : J ∈ c) {v : WWord d}
    (hv : D4.terminal J.hist = .wd v) (hcd : v.st.cdPiv.isSome) :
    D8.resolved J = [] ∧ D8.sides J.hist = [] := by
  classical
  refine ⟨?_, ?_⟩
  · unfold split at hsp
    split at hsp
    · contradiction
    split at hsp
    · simp at hsp; subst hsp; simp at hJc
    obtain ⟨bs, _, hm⟩ := List.mem_flatMap.mp hsp
    obtain ⟨w', _, hw'⟩ := Finset.mem_biUnion.mp (Finset.mem_toList.mp (List.mem_filter.mp hm).1)
    obtain ⟨fs, hfs, hw'⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp hw')
    obtain ⟨wired, hwired, he⟩ := List.mem_filterMap.mp hw'
    dsimp only at he
    split at he
    · have eq := Option.some.inj he
      have hJmem : J ∈ wired.map (D4.emit L x w' (D4.matrix wired)) := by rw [eq]; exact hJc
      obtain ⟨G, hG, rfl⟩ := List.mem_map.mp hJmem
      obtain ⟨wl, hwl, hGw⟩ := product_mem hwired G hG
      obtain ⟨F, hF, rfl⟩ := List.mem_map.mp hwl
      obtain ⟨fl, hfl, hFf⟩ := product_mem hfs F hF
      obtain ⟨h₀, _, rfl⟩ := List.mem_map.mp hfl
      obtain ⟨qs, hqs, rfl⟩ := List.mem_map.mp hGw
      have hFJ := frames_nm L p x hFf (v := v) (by
        have : (D4.emit L x w' (D4.matrix wired) ({F with recd := D4.project F.recd.base qs})).hist
            = F.hist := rfl
        rw [← (frames_nm L p x hFf (v := v) ?_ hcd).1]
        · exact hv
        · obtain ⟨s, _, hF1⟩ := List.mem_flatMap.mp hFf
          obtain ⟨front, _, hF2⟩ := List.mem_flatMap.mp hF1
          obtain ⟨back, _, rfl⟩ := List.mem_map.mp hF2
          exact hv) hcd
      unfold D8.resolved
      apply List.filterMap_eq_nil_iff.mpr
      intro q hq
      change q ∈ D4.rows (D4.project F.recd.base qs) at hq
      rw [rows_project] at hq
      obtain ⟨menu, hmenu, hqm⟩ := product_mem hqs q hq
      obtain ⟨q₀, hq₀, rfl⟩ := List.mem_map.mp hmenu
      rw [arrows_nm hqm, hFJ.2 q₀ hq₀]
      simp
    · simp at he
  · unfold D8.sides
    rw [hv]
    cases hst : v.st <;> simp [hst, WSt.cdPiv, D3.keptSides] at hcd ⊢

/-- One-block occurrences (the D9 fibres). -/
theorem resolved_cd {J : Part d x.t} (hJ : J ∈ D9.singles L p x) {v : WWord d}
    (hv : D4.terminal J.hist = .wd v) (hcd : v.st.cdPiv.isSome) :
    D8.resolved J = [] ∧ D8.sides J.hist = [] := by
  obtain ⟨a, _, hsp⟩ := (D9.mem_singles L p x J).mp hJ
  exact resolved_split L p x hsp (List.mem_singleton_self J) hv hcd

/-- Every interval of every actual D8 placement (on any word) whose terminal is a
completed D word, in particular a removed class-D interval. -/
theorem resolved_placement {w : Word d x.t} {c : List (Part d x.t)}
    (hc : c ∈ D8.placements L p x w) {J : Part d x.t} (hJc : J ∈ c) {v : WWord d}
    (hv : D4.terminal J.hist = .wd v) (hcd : v.st.cdPiv.isSome) :
    D8.resolved J = [] ∧ D8.sides J.hist = [] := by
  classical
  unfold D8.placements at hc
  obtain ⟨a, _, hsp⟩ := List.mem_flatMap.mp (List.mem_filter.mp hc).1
  exact resolved_split L p x hsp hJc hv hcd

end Resolved

/-! ## The generic identity: no slot test and a constant table -/

section Generic
variable (L : Plan d) (p : Par) (x : Instc d)

/-- If the joint slot test compares two empty lists and the replayed table is
constant in the spins, the vacant evaluation equals the β-average. -/
theorem replay_true_eq_false (w : Word d x.t) (η : Ω L p x) (I : Part d x.t)
    (hs : D8.sides I.hist = []) (hr : D8.resolved I = [])
    (hc : ∀ l, D9.layer L p I.hist = some l → ∀ σ τ,
      D9.evaluate I.hist l σ = D9.evaluate I.hist l τ) :
    D9.replay L p x w η true I = D9.replay L p x w η false I := by
  unfold D9.replay
  cases hl : D9.layer L p I.hist with
  | none => rfl
  | some l =>
    dsimp only
    rw [hs, hr]
    simp only [List.map_nil, if_true, Bool.false_eq_true, if_false]
    congr 2
    have hpos : (Fintype.card (D3.Beta d x.t) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [Finset.sum_congr rfl fun β _ => hc l hl (D3.physical x w I.hist.src β η.1.1)
      ⟨fun _ => 0, fun _ _ => 0⟩]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel_left₀ _ hpos]

end Generic

end CritFPTAS.CA1V2J.RiskD9

/-! ## Class D fibre elements (inside the P23 namespace, to reuse its API) -/

namespace CritFPTAS.CA1V2J.P23.RiskD9
open Finset AH ReadoutAsm CA2 SC.Phi SC.Words
open CritFPTAS.CA1V2J.RiskD9 (ConstCD single_constCD resolved_cd replay_true_eq_false)

variable {d m t g : ℕ}

private theorem gaps' {ys : List (Item d)}
    (hp : ys.Pairwise (fun a b => a.hi + g < b.lo)) :
    (words ys).Pairwise (fun a b => a.e < b.s) := by
  induction ys with
  | nil => simp [words]
  | cons y ys ih =>
    obtain ⟨hf,ht⟩ := List.pairwise_cons.mp hp
    cases y with
    | ob => exact ih ht
    | wd u =>
      refine List.pairwise_cons.mpr ⟨?_,ih ht⟩
      intro v hv
      obtain ⟨z,hz,hz'⟩ := List.mem_filterMap.mp hv
      cases z <;> simp at hz'
      subst v
      exact lt_of_le_of_lt (Nat.le_add_right ..) (hf _ hz)

variable (L : Plan d) (p : Par) (x : Instc d)

/-- The restricted one-block replay and the sentinel run have the same D9 layer. -/
theorem layer_restrict (hd : 2 ≤ d) (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    {a : Replay d x.t} (ha : a ∈ finals L p x ∅) (hc : Clean a)
    (hcov : ∀ i ∈ D2.support p.R a.src, ∃ u ∈ words a.work, i ∈ Icc u.s u.e)
    (b : D4.Block d) (hin : ∀ u ∈ words a.work, b.span.1 ≤ u.s ∧ u.e ≤ b.span.2) :
    D9.layer L p (D4.restrictTo L.block.g p.R a b) = D9.layer L p {a with fixed := []} := by
  change a ∈ sentinel L p x (rounds L p x ∅) at ha
  have site (i : ℕ) (hi : ∃ u ∈ words a.work, i ∈ Icc u.s u.e) : D4.inside b.span i := by
    obtain ⟨u,hu,h⟩ := hi
    obtain ⟨hl,hr⟩ := hin _ hu
    exact decide_eq_true ⟨hl.trans (mem_Icc.mp h).1,(mem_Icc.mp h).2.trans hr⟩
  have hs := restrict_all (sentinel_reach L p x ha).1 (R := p.R)
    (fun i hi => site _ (hcov _ hi))
  obtain ⟨hstep,hfix⟩ := clean_steps hd L p x hr hg ha hc
  obtain ⟨hbl,l,hl,hw,hf,hv⟩ := local_clean L p x hd hr hg ha hc
  rw [hl]
  let r := D4.restrictTo L.block.g p.R a b
  have hP : insert 0 (insert x.t (D4.blockers r)) =
      insert 0 (insert x.t (D4.blockers {a with fixed := []})) := by
    change insert 0 (insert x.t (D4.blockers (D4.restrictTo _ _ _ _))) =
      insert 0 (insert x.t (D4.blockers a))
    rw [blockers_restrict,hbl]
    ext i
    simp
    tauto
  have hstep' : r.steps = a.steps :=
    List.filter_eq_self.mpr (fun e he => site _ (hstep _ he))
  have hfix' : r.fixed = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro z hz
    obtain ⟨hz,hz'⟩ := List.mem_filter.mp hz
    simp only [Bool.and_eq_true,Bool.not_eq_true',decide_eq_false_iff_not] at hz'
    exact hz'.2 (hs.symm ▸ hfix _ hz)
  have hsrc : r.src = a.src := hs
  change D9.layer L p r = _
  unfold D9.layer at hl ⊢
  simp only [hsrc, hfix', hstep',D2.beginReplay,hP]
  exact hl

/-- **Class D.** For every element of a directional fibre the vacant evaluation
used by `D9.scalar` equals the β-averaged replay with the joint slot test. -/
theorem replay_D (hd : 2 ≤ d) (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    (n : Name L p x) (J : Part d x.t) (hJ : J ∈ fiber L p x n)
    (hcls : (iv L p x n).cls = true) (w : Word d x.t) (η : Ω L p x) :
    D9.replay L p x w η true J = D9.replay L p x w η false J := by
  obtain ⟨hJs, hfits⟩ := (D9.mem_fiber L p x n J).mp hJ
  have hW := windowed L p x hd hr hg n J hJ
  obtain ⟨y, hy, b, hb, hhist, v, hv⟩ := decode hJs hfits.1
  obtain ⟨hwords, hstr, hclean, hcov⟩ := single_free hd L p x hr hg hy hb hv.word
  have htk : J.recd.base.tkind = .D := by
    by_contra hne
    have := hW.terminal hne
    rw [hcls] at this; cases this
  have hvcd : v.st.cdPiv.isSome := by
    rw [hv.kind] at htk
    cases hst : v.st <;> simp [kindOf, hst, WSt.cdPiv] at htk ⊢
  obtain ⟨hres, hsides⟩ := resolved_cd L p x hJs hv.term hvcd
  refine replay_true_eq_false L p x w η J hsides hres ?_
  -- the layer of the restricted block is the sentinel layer
  have hv' := (sentinel_valid L p x hr hg (n := rounds L p x ∅) hy).1
  have hp := gaps' (P3.Barrier.all_gaps hv'.gap hv'.lohi)
  rw [hwords] at hp
  have hin : ∀ u ∈ words y.work, b.span.1 ≤ u.s ∧ u.e ≤ b.span.2 := by
    have hlast := (List.pairwise_append.mp hp).2.2
    have ho : ∀ u ∈ b.stretch ++ [v], u.s ≤ u.e := by
      rw [← hwords]
      intro u hu
      obtain ⟨z,hz,hz'⟩ := List.mem_filterMap.mp hu
      cases z <;> simp at hz'
      subst u
      exact hv'.lohi _ hz
    rw [hwords]
    intro u hu
    refine ⟨?_, ?_⟩
    · unfold D4.Block.span
      rw [hv.word]
      cases he : b.stretch with
      | nil =>
        rw [he] at hu
        simp at hu
        subst hu
        simp [Item.lo]
      | cons z zs =>
        rw [he, List.cons_append] at hp ho hu
        change z.s ≤ u.s
        rcases List.mem_cons.mp hu with rfl|h
        · exact le_rfl
        · exact (ho z List.mem_cons_self).trans ((List.pairwise_cons.mp hp).1 u h).le
    · unfold D4.Block.span
      rw [hv.word]
      change u.e ≤ v.e
      rcases List.mem_append.mp hu with h|h
      · exact (hlast _ h _ List.mem_cons_self).le.trans (ho v (by simp))
      · rw [List.mem_singleton.mp h]
  have hleq := layer_restrict L p x hd hr hg hy hclean hcov b hin
  have hy' : y ∈ sentinel L p x (rounds L p x ∅) := hy
  intro l hl σ τ
  rw [hhist, hleq] at hl
  have hconst := single_constCD hd L p x hr hg hy' hclean l hl
  obtain ⟨_, l', hl', hw', hf', _⟩ := local_clean L p x hd hr hg hy' hclean
  cases Option.some.inj (hl.symm.trans hl')
  -- all words of the recorded work list are completed D words of the sentinel work list
  have hJw : words J.hist.work = b.stretch ++ [v] := by
    rw [hhist]
    change words (b.stretch.map Item.wd ++ [b.terminal]) = _
    simp [words, hv.word, List.filterMap_map]
  unfold D9.evaluate
  rw [hf']
  simp only [List.map_nil, List.prod_nil, mul_one]
  congr 1
  apply List.map_congr_left
  intro u hu
  rw [hJw] at hu
  have hcd : u.st.cdPiv.isSome := by
    rcases List.mem_append.mp hu with h|h
    · exact hstr u h
    · rw [List.mem_singleton.mp h]; exact hvcd
  have hmem : Item.wd u ∈ l.work := by
    rw [hw']
    rw [← hwords] at hu
    obtain ⟨z,hz,hz'⟩ := List.mem_filterMap.mp hu
    cases z <;> simp at hz'
    subst u
    exact hz
  exact hconst u hmem hcd σ τ

/-- Consequently the D9 multiplier's replay at the erased word is the
priority-free D8 replay, and `P16.ReplayScale.replay` factors D8's. -/
theorem replayFactor_D (Q : Quadrature d m) (ρ : Fin x.t → Fin m)
    (hd : 2 ≤ d) (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    (n : Name L p x) (J : Part d x.t) (hJ : J ∈ fiber L p x n)
    (hcls : (iv L p x n).cls = true) (w : Word d x.t) (η : Ω L p x) :
    D8.replayFactor L p x w η Q ρ J =
      (P16.ReplayScale.weight Q L p J.hist (D3.draw w ρ) : ℂ) *
        D9.replay L p x (D9.slots (iv L p x n) w) η (iv L p x n).cls J := by
  rw [P16.ReplayScale.replay, hcls, replay_D L p x hd hr hg n J hJ hcls]
  -- the vacant evaluation does not read the word
  congr 1
  rw [← replay_D L p x hd hr hg n J hJ hcls, ← replay_D L p x hd hr hg n J hJ hcls]
  unfold D9.replay
  rfl

end CritFPTAS.CA1V2J.P23.RiskD9
end

#print axioms CritFPTAS.CA1V2J.P23.RiskD9.replay_D
#print axioms CritFPTAS.CA1V2J.P23.RiskD9.replayFactor_D
#print axioms CritFPTAS.CA1V2J.RiskD9.resolved_cd
#print axioms CritFPTAS.CA1V2J.RiskD9.resolved_placement
