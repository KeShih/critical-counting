import CritFPTAS.citnDefsNodes

/-!
# citn node `kcol_split` (Node CN-B1: contact.md Lemma 4, cut decomposition of kernel columns)

Frozen statement: `lean/CritFPTAS/CITNNodes.lean:149`, theorem `CritFPTAS.CITN.kcol_split` (v1); its
type is `P_kcol_split` (`citnDefsNodes.lean:304`, `open Classical in`).  Proved here as
`N.kcol_split : P_kcol_split` and, with the frozen binder list verbatim, as
`N.kcol_split_proof`.  No other node is assumed (`may_assume` empty).

Source (contact.md Lemma 4): "For all raw `p`, `x` and `q`:
`y_{px}(q) = Σ_{a=0}^{J₀} Φ_j(p)(x,q,a)·m_a(x,q)`" with `Φ_j(p)(x,q,a) = live(p)·α_p(x)·g_p(q,a)`,
`g_p(q,a) = 1{N_p(q) = a}(1+θ)^a`, and
`m_a(x,q) = (1+θ)^{N_x(q)}·1{a + N_x(q) ≤ J₀}·ilive_δ(x)·1{endDart_δ(x) = endDart q}`.

## Proof (the four steps of contact.md)

Fix a live prefix `p` with run state `st` and a continuation `x`; write `R = aRun P δ x` for the
automaton run of `x` from the end dart `δ = (st.pred, st.cur)`.

1. **Residual set** (`kcol_split_live`, at the root with `E = []`): `v ∈ st.R ↔ v ∈ S ∧ v ∉ E(p)`
   (`E(p) = ersOf P p`): every move erases `cur` and the earlier slots (`earlierL` = `earlier`).
2. **Liveness** (`kcol_split_live`, at `st` with `E = E(p)`): `x ++ p` is live iff `x` is
   internally live from `δ` (`R.ilive`) and every arrival of `R` avoids `E(p)` (`alphaE = 1`), and
   then the automaton's final dart is the end dart of `x ++ p` (`Process.step`: an arrival is in
   the remaining set iff it is in `S` and not erased earlier).
3. **Types** (`kcol_split_types`): on live `x ++ p`, the departure sites of `x` lie in `st.R` (so
   they never departed in `p`), hence `D(x ++ p) = D(p) ⊔ D_x` (disjoint, `D_x` = the types of `R`)
   and `N(q, x ++ p) = N_p(q) + N_x(q)`.
4. **Assembly** (`kcol_split_proof`): exactly one `a` (`= N_p(q)`) contributes to the range sum;
   if `x ++ p` is dead, `α_p(x)·ilive_δ(x) = 0` and both sides vanish.

## Reuse

`I14.run_joinW`, `I14.runFrom`, `I14.joinW`, `I14.typeSet`, `I14.endDart` (IntegT14);
`I14.run_eq_runFrom_root`, `I14.rootSt` (IntegT14I12); `DirectedProblem.run_inv`, `step_eq_some`,
`mem_earlier` (Process); `DirectedProblem.pastType_succ_of_run`, `mem_R_iff` (PublicTableBall);
Mathlib `Finset.inter_union_distrib_left`, `Finset.card_union_of_disjoint`, `Finset.sum_ite_eq`,
`List.all_eq_true`, `List.mem_filterMap`.
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS.CITN.N

open Finset
open CritFPTAS CritFPTAS.CITN CritFPTAS.EngA

section KcolSplit

variable {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}

/-- `earlierL` lists the vertices of `earlier`. -/
theorem kcol_split_mem_earlierL (P : DirectedProblem V d) (st : WalkState V) (ℓ : Letter d)
    (v : V) : v ∈ earlierL P st.pred st.cur ℓ ↔ v ∈ P.earlier st ℓ.1 ℓ.2 := by
  rw [P.mem_earlier]
  simp [earlierL, List.mem_filterMap]

/-- The plain automaton at a dart whose slot is empty: weight `0`. -/
theorem kcol_split_cStep_none (P : DirectedProblem V d) (pr : Option V) (c : V) (ℓ : Letter d)
    (h : P.slots c pr (ℓ.1 ℓ.2) = none) :
    (cStep P wSpec 0 (.dart pr c, 0, 0, 0) ℓ).2.2.2 = 0 := by
  simp [cStep, h]

/-- The plain automaton at a dart whose slot is outside `S`: weight `0`. -/
theorem kcol_split_cStep_notS (P : DirectedProblem V d) (pr : Option V) (c y : V) (ℓ : Letter d)
    (h : P.slots c pr (ℓ.1 ℓ.2) = some y) (hy : y ∉ P.S) :
    (cStep P wSpec 0 (.dart pr c, 0, 0, 0) ℓ).2.2.2 = 0 := by
  simp [cStep, h, hy]

/-- The plain automaton at a dart whose slot is `y ∈ S`. -/
theorem kcol_split_cStep_S (P : DirectedProblem V d) (pr : Option V) (c y : V) (ℓ : Letter d)
    (h : P.slots c pr (ℓ.1 ℓ.2) = some y) (hy : y ∈ P.S) :
    (cStep P wSpec 0 (.dart pr c, 0, 0, 0) ℓ).1.1 = .dart (some c) y ∧
      (cStep P wSpec 0 (.dart pr c, 0, 0, 0) ℓ).2.1 = some y ∧
      (cStep P wSpec 0 (.dart pr c, 0, 0, 0) ℓ).2.2.1 = c :: earlierL P pr c ℓ ∧
      (cStep P wSpec 0 (.dart pr c, 0, 0, 0) ℓ).2.2.2 = 1 := by
  simp [cStep, h, hy, wSpec, trkStep]

/-- The equation of `aRun` at a nonempty word. -/
theorem kcol_split_aRun_succ (P : DirectedProblem V d) (u : WSt V) {m : ℕ} (x : Word d (m + 1)) :
    aRun P u x =
      ((cStep P wSpec 0 ((aRun P u (Fin.tail x)).1, 0, 0, 0) (x 0)).1.1,
        (aRun P u (Fin.tail x)).2.1 ++ (cStep P wSpec 0 ((aRun P u (Fin.tail x)).1, 0, 0, 0) (x 0)).2.2.1,
        (aRun P u (Fin.tail x)).2.2.1 ++
          (cStep P wSpec 0 ((aRun P u (Fin.tail x)).1, 0, 0, 0) (x 0)).2.1.toList,
        (aRun P u (Fin.tail x)).2.2.2.1 ++ hType (aRun P u (Fin.tail x)).1 (x 0),
        ((aRun P u (Fin.tail x)).2.2.2.2 &&
            decide ((cStep P wSpec 0 ((aRun P u (Fin.tail x)).1, 0, 0, 0) (x 0)).2.2.2 = 1)) &&
          !hit (cStep P wSpec 0 ((aRun P u (Fin.tail x)).1, 0, 0, 0) (x 0)).2.1
            (aRun P u (Fin.tail x)).2.1) := by
  rfl

/-- **Steps 1–2 (residual set and liveness).**  For a start state `st` whose remaining set is
`S \ E`: the run of `x` from `st` is live iff the automaton run from the dart of `st` is internally
live and its arrivals avoid `E`; then the automaton's final state is the dart of the end state and
the end remaining set is `S \ (E ∪ erasures of x)`. -/
theorem kcol_split_live (P : DirectedProblem V d) (E : List V) (st : WalkState V)
    (hE : ∀ v, v ∈ st.R ↔ v ∈ P.S ∧ v ∉ E) :
    ∀ {m : ℕ} (x : Word d m),
      (∀ st', I14.runFrom P st x = some st' →
        (aRun P (.dart st.pred st.cur) x).2.2.2.2 = true ∧
        (∀ y ∈ (aRun P (.dart st.pred st.cur) x).2.2.1, y ∉ E) ∧
        (aRun P (.dart st.pred st.cur) x).1 = .dart st'.pred st'.cur ∧
        (∀ v, v ∈ st'.R ↔ v ∈ P.S ∧ v ∉ E ∧ v ∉ (aRun P (.dart st.pred st.cur) x).2.1)) ∧
      (I14.runFrom P st x = none →
        ¬ ((aRun P (.dart st.pred st.cur) x).2.2.2.2 = true ∧
          ∀ y ∈ (aRun P (.dart st.pred st.cur) x).2.2.1, y ∉ E))
  | 0, x => by
    refine ⟨fun st' h => ?_, fun h => ?_⟩
    · have h' : st = st' := Option.some.inj h
      subst h'
      refine ⟨rfl, by simp [aRun], rfl, fun v => ?_⟩
      rw [hE v]
      simp [aRun]
    · exact absurd h (by simp [I14.runFrom])
  | m + 1, x => by
    have IH := kcol_split_live P E st hE (Fin.tail x)
    have hrun : I14.runFrom P st x =
        (I14.runFrom P st (Fin.tail x)).bind fun s => P.step s (x 0) := rfl
    rw [kcol_split_aRun_succ, hrun]
    set R := aRun P (.dart st.pred st.cur) (Fin.tail x) with hR
    cases h1 : I14.runFrom P st (Fin.tail x) with
    | none =>
      have hn := IH.2 h1
      refine ⟨fun st' h => by simp at h, fun _ => ?_⟩
      rintro ⟨hl, ha⟩
      apply hn
      simp only [Bool.and_eq_true] at hl
      refine ⟨hl.1.1, fun y hy => ha y (List.mem_append_left _ hy)⟩
    | some s1 =>
      obtain ⟨hl1, ha1, hd1, hm1⟩ := IH.1 s1 h1
      rw [hd1]
      simp only [Option.bind_some]
      cases hsl : P.slots s1.cur s1.pred ((x 0).1 (x 0).2) with
      | none =>
        have hw := kcol_split_cStep_none P s1.pred s1.cur (x 0) hsl
        have hstep : P.step s1 (x 0) = none := by simp [DirectedProblem.step, hsl]
        rw [hstep, hw]
        refine ⟨fun st' h => by simp at h, fun _ => ?_⟩
        simp
      | some y =>
        by_cases hyS : y ∈ P.S
        · obtain ⟨c1, c2, c3, c4⟩ := kcol_split_cStep_S P s1.pred s1.cur y (x 0) hsl hyS
          rw [c1, c2, c3, c4]
          by_cases hyR : y ∈ s1.R
          · have hstep : P.step s1 (x 0) =
                some ⟨(s1.R.erase s1.cur) \ P.earlier s1 (x 0).1 (x 0).2, y, some s1.cur⟩ := by
              simp [DirectedProblem.step, hsl, hyR]
            rw [hstep]
            have hy' := (hm1 y).1 hyR
            refine ⟨fun st' h => ?_, fun h => by simp at h⟩
            have h' := (Option.some.inj h).symm
            subst h'
            refine ⟨?_, ?_, rfl, fun v => ?_⟩
            · simp [hl1, hit, hy'.2.2]
            · intro z hz
              simp only [Option.toList_some, List.mem_append, List.mem_singleton] at hz
              rcases hz with hz | rfl
              · exact ha1 z hz
              · exact hy'.2.1
            · simp only [Finset.mem_sdiff, Finset.mem_erase, List.mem_append, List.mem_cons]
              rw [hm1 v, ← kcol_split_mem_earlierL]
              tauto
          · have hstep : P.step s1 (x 0) = none := by
              simp [DirectedProblem.step, hsl, hyR]
            rw [hstep]
            refine ⟨fun st' h => by simp at h, fun _ => ?_⟩
            rintro ⟨hl, ha⟩
            apply hyR
            rw [hm1 y]
            refine ⟨hyS, ha y (by simp), ?_⟩
            have hl' := hl
            simp [hit] at hl'
            exact hl'.2
        · have hw := kcol_split_cStep_notS P s1.pred s1.cur y (x 0) hsl hyS
          have hyR : y ∉ s1.R := fun h => hyS ((hm1 y).1 h).1
          have hstep : P.step s1 (x 0) = none := by
            simp [DirectedProblem.step, hsl, hyR]
          rw [hstep, hw]
          refine ⟨fun st' h => by simp at h, fun _ => ?_⟩
          simp

/-- **Step 1** at the root: the remaining set of a live history is `S \ E(p)`. -/
theorem kcol_split_root (P : DirectedProblem V d) {j : ℕ} (p : Word d j) (st : WalkState V)
    (hst : P.run p = some st) :
    (aRun P (.dart none P.root) p).1 = .dart st.pred st.cur ∧
      ∀ v, v ∈ st.R ↔ v ∈ P.S ∧ v ∉ ersOf P p := by
  have hr : I14.runFrom P (I14.rootSt P) p = some st := by
    rw [← I14.run_eq_runFrom_root]; exact hst
  have L := (kcol_split_live P [] (I14.rootSt P) (fun v => by simp [I14.rootSt]) p).1 st hr
  refine ⟨L.2.2.1, fun v => ?_⟩
  rw [L.2.2.2 v]
  simp [ersOf, I14.rootSt]

/-- **Step 3 (types).**  On a live joined word `x ++ p` (prefix state `st`, joined state `st'`),
the departure sites of `x` lie in `st.R` and not in `st'.R`, and the past types of `x ++ p` are
those of `x` (the automaton's type list) together with those of `p`. -/
theorem kcol_split_types (P : DirectedProblem V d) {j : ℕ} (p : Word d j) (st : WalkState V)
    (hst : P.run p = some st) (hE : ∀ v, v ∈ st.R ↔ v ∈ P.S ∧ v ∉ ersOf P p) :
    ∀ {m : ℕ} (x : Word d m) (st' : WalkState V), I14.runFrom P st x = some st' →
      (∀ v τ, (v, τ) ∈ (aRun P (.dart st.pred st.cur) x).2.2.2.1 → v ∈ st.R ∧ v ∉ st'.R) ∧
      (∀ v τ, P.pastType (I14.joinW x p) v = some τ ↔
        (v, τ) ∈ (aRun P (.dart st.pred st.cur) x).2.2.2.1 ∨ P.pastType p v = some τ)
  | 0, x, st', h => by
    have h' : st = st' := Option.some.inj h
    subst h'
    refine ⟨fun v τ hv => by simp [aRun] at hv, fun v τ => ?_⟩
    simp [aRun, I14.joinW]
  | m + 1, x, st', h => by
    have hrun : I14.runFrom P st x =
        (I14.runFrom P st (Fin.tail x)).bind fun s => P.step s (x 0) := rfl
    rw [hrun] at h
    obtain ⟨s1, h1, hs⟩ := Option.bind_eq_some_iff.1 h
    have IH := kcol_split_types P p st hst hE (Fin.tail x) s1 h1
    have L1 := (kcol_split_live P (ersOf P p) st hE (Fin.tail x)).1 s1 h1
    have hsub1 : ∀ v, v ∈ s1.R → v ∈ st.R := fun v hv => by
      rw [hE v]; exact ⟨((L1.2.2.2 v).1 hv).1, ((L1.2.2.2 v).1 hv).2.1⟩
    have hrun1 : P.run (I14.joinW (Fin.tail x) p) = some s1 := by
      rw [I14.run_joinW, hst]; exact h1
    have I1 := P.run_inv _ s1 hrun1
    obtain ⟨u, -, -, rfl⟩ := P.step_eq_some hs
    rw [kcol_split_aRun_succ, L1.2.2.1]
    simp only [hType]
    refine ⟨fun v τ hv => ?_, fun v τ => ?_⟩
    · simp only [List.mem_append, List.mem_singleton, Prod.mk.injEq] at hv
      rcases hv with hv | ⟨rfl, -⟩
      · obtain ⟨h1', h2'⟩ := IH.1 v τ hv
        refine ⟨h1', fun hv' => h2' ?_⟩
        simp only [Finset.mem_sdiff, Finset.mem_erase] at hv'
        exact hv'.1.2
      · refine ⟨hsub1 _ I1.cur_mem, ?_⟩
        simp
    · have hrunT : P.run (Fin.tail (Fin.cons (x 0) (I14.joinW (Fin.tail x) p) :
          Word d (j + m + 1))) = some s1 := by
        rw [Fin.tail_cons]; exact hrun1
      show P.pastType (Fin.cons (x 0) (I14.joinW (Fin.tail x) p) : Word d (j + m + 1)) v = _ ↔ _
      rw [P.pastType_succ_of_run _ hrunT, Fin.tail_cons, Fin.cons_zero]
      simp only [List.mem_append, List.mem_singleton, Prod.mk.injEq]
      by_cases hc : s1.cur = v
      · subst hc
        have hnp : P.pastType p s1.cur = none :=
          ((P.mem_R_iff p st hst s1.cur).1 (hsub1 _ I1.cur_mem)).2.1
        have hnx : ∀ τ', (s1.cur, τ') ∉ (aRun P (.dart st.pred st.cur) (Fin.tail x)).2.2.2.1 :=
          fun τ' hτ => (IH.1 _ τ' hτ).2 I1.cur_mem
        simp only [if_true, Option.some.injEq, hnp, reduceCtorEq, or_false, true_and]
        constructor
        · rintro rfl; exact Or.inr rfl
        · rintro (hτ | rfl)
          · exact absurd hτ (hnx τ)
          · rfl
      · simp only [hc, if_false, Ne.symm hc, false_and, or_false]
        exact IH.2 v τ

/-- **Lemma 4 with the frozen binder list.** -/
theorem kcol_split_core (P : DirectedProblem V d) (θ : ℝ) (J : ℕ) {j m : ℕ}
    (p : Word d j) (x : Word d m) (q : Word d (j + m)) (st : WalkState V)
    (hst : P.run p = some st) [Decidable (P.live (I14.joinW x p))] :
    K0 P θ J q (I14.joinW x p) * (if P.live (I14.joinW x p) then 1 else 0) =
      ∑ a ∈ Finset.range (J + 1), alphaE P (ersOf P p) (.dart st.pred st.cur) x *
        (if (I14.typeSet P q ∩ I14.typeSet P p).card = a then (1 + θ) ^ a else 0) *
        mMul P θ J (st.pred, st.cur) x q a := by
  obtain ⟨-, hE⟩ := kcol_split_root P p st hst
  set a₀ := (I14.typeSet P q ∩ I14.typeSet P p).card with ha₀
  set R := aRun P (.dart st.pred st.cur) x with hR
  have hsum : ∀ f : ℕ → ℝ,
      ∑ a ∈ Finset.range (J + 1), alphaE P (ersOf P p) (.dart st.pred st.cur) x *
        (if a₀ = a then (1 + θ) ^ a else 0) * f a =
      if a₀ ≤ J then alphaE P (ersOf P p) (.dart st.pred st.cur) x * (1 + θ) ^ a₀ * f a₀
        else 0 := by
    intro f
    have : ∀ a, alphaE P (ersOf P p) (.dart st.pred st.cur) x *
        (if a₀ = a then (1 + θ) ^ a else 0) * f a =
        if a₀ = a then alphaE P (ersOf P p) (.dart st.pred st.cur) x * (1 + θ) ^ a₀ * f a₀
          else 0 := by
      intro a
      split_ifs with h
      · subst h; rfl
      · ring
    simp only [this, Finset.sum_ite_eq, Finset.mem_range]
    by_cases h : a₀ ≤ J
    · rw [if_pos (by omega), if_pos h]
    · rw [if_neg (by omega), if_neg h]
  rw [hsum]
  have hmM : ∀ a, mMul P θ J (st.pred, st.cur) x q a =
      if a + (I14.typeSet P q ∩ R.2.2.2.1.toFinset).card ≤ J ∧ R.2.2.2.2 = true ∧
          R.1.toDart = I14.endDart P q then
        (1 + θ) ^ (I14.typeSet P q ∩ R.2.2.2.1.toFinset).card else 0 := fun a => rfl
  cases hx : I14.runFrom P st x with
  | none =>
    have hdead : ¬ P.live (I14.joinW x p) := by
      unfold DirectedProblem.live
      rw [I14.run_joinW, hst]
      simp [hx]
    rw [if_neg hdead, mul_zero]
    have hn := (kcol_split_live P (ersOf P p) st hE x).2 hx
    by_cases hal : ∀ y ∈ R.2.2.1, y ∉ ersOf P p
    · have hil : R.2.2.2.2 ≠ true := fun h => hn ⟨h, hal⟩
      split_ifs
      · rw [hmM, if_neg (fun h => hil h.2.1), mul_zero]
      · rfl
    · have h0 : alphaE P (ersOf P p) (.dart st.pred st.cur) x = 0 := by
        unfold alphaE
        rw [if_neg]
        intro h
        apply hal
        intro y hy
        have := List.all_eq_true.1 h y hy
        simpa using this
      rw [h0]
      simp
  | some st' =>
    obtain ⟨hil, hal, hd, -⟩ := (kcol_split_live P (ersOf P p) st hE x).1 st' hx
    obtain ⟨ht1, ht2⟩ := kcol_split_types P p st hst hE x st' hx
    have hrunJ : P.run (I14.joinW x p) = some st' := by
      rw [I14.run_joinW, hst]; exact hx
    have hlive : P.live (I14.joinW x p) := by
      unfold DirectedProblem.live; rw [hrunJ]; rfl
    have hendJ : I14.endDart P (I14.joinW x p) = some (st'.pred, st'.cur) := by
      unfold I14.endDart; rw [hrunJ]; rfl
    have hα : alphaE P (ersOf P p) (.dart st.pred st.cur) x = 1 := by
      unfold alphaE
      rw [if_pos]
      exact List.all_eq_true.2 fun y hy => by simpa using hal y hy
    have htype : I14.typeSet P (I14.joinW x p) = I14.typeSet P p ∪ R.2.2.2.1.toFinset := by
      ext ⟨v, τ⟩
      simp only [I14.typeSet, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        List.mem_toFinset]
      rw [ht2 v τ]
      tauto
    have hdisj : Disjoint (I14.typeSet P p) R.2.2.2.1.toFinset := by
      rw [Finset.disjoint_left]
      rintro ⟨v, τ⟩ h1 h2
      simp only [I14.typeSet, Finset.mem_filter, Finset.mem_univ, true_and] at h1
      rw [List.mem_toFinset] at h2
      have hvR := (ht1 v τ h2).1
      have := ((P.mem_R_iff p st hst v).1 hvR).2.1
      rw [this] at h1
      cases h1
    have hcard : (I14.typeSet P q ∩ I14.typeSet P (I14.joinW x p)).card =
        a₀ + (I14.typeSet P q ∩ R.2.2.2.1.toFinset).card := by
      rw [htype, Finset.inter_union_distrib_left, Finset.card_union_of_disjoint]
      exact Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hdisj
    rw [if_pos hlive, mul_one, hα, one_mul, hmM]
    unfold K0 Kf
    rw [hcard, hendJ]
    have hd' : R.1.toDart = some (st'.pred, st'.cur) := by rw [hR, hd]; rfl
    have hil' : R.2.2.2.2 = true := hil
    set N := (I14.typeSet P q ∩ R.2.2.2.1.toFinset).card
    by_cases hJ : a₀ + N ≤ J
    · have hJ0 : a₀ ≤ J := by omega
      by_cases he : I14.endDart P q = some (st'.pred, st'.cur)
      · simp [hd', hil', hJ, hJ0, he, pow_add]
      · have he' : ¬ some (st'.pred, st'.cur) = I14.endDart P q := fun h => he h.symm
        simp [hd', hil', hJ, hJ0, he, he']
    · simp [hd', hil', hJ]

set_option linter.unusedVariables false in
open Classical in
/-- **Node CN-B1 (contact.md Lemma 4, cut decomposition of clipped kernel columns).**  Source:
"For all raw `p`, `x` and `q`: `y_{px}(q) = Σ_{a=0}^{J₀} Φ_j(p)(x,q,a)·m_a(x,q)`" with
`Φ_j(p)(x,q,a) = live(p)·α_p(x)·g_p(q,a)`, `g_p(q,a) = 1{N_p(q) = a}(1+θ)^a`, and
`m_a(x,q) = (1+θ)^{N_x(q)}·1{a + N_x(q) ≤ J₀}·ilive_δ(x)·1{endDart_δ(x) = endDart q}` — the
multiplier depends on the prefix only through its end dart `δ` ("The `p`-independence of `m_a` is
the whole point"). Here for a live prefix `p` (run state `st`) and the joined word `x ++ p`
(`I14.joinW`); `α`, `m` from the automaton run (`alphaE`, `mMul`). -/
theorem kcol_split_proof (P : DirectedProblem V d) (θ : ℝ) (hθ : 0 ≤ θ) (J : ℕ) {j m : ℕ}
    (p : Word d j) (x : Word d m) (q : Word d (j + m)) (st : WalkState V)
    (hst : P.run p = some st) :
    K0 P θ J q (I14.joinW x p) * (if P.live (I14.joinW x p) then 1 else 0) =
      ∑ a ∈ Finset.range (J + 1), alphaE P (ersOf P p) (.dart st.pred st.cur) x *
        (if (I14.typeSet P q ∩ I14.typeSet P p).card = a then (1 + θ) ^ a else 0) *
        mMul P θ J (st.pred, st.cur) x q a :=
  kcol_split_core P θ J p x q st hst

end KcolSplit

/-- **Node CN-B1 `kcol_split`** (contact.md Lemma 4), as the frozen proposition. -/
theorem kcol_split : P_kcol_split := by
  intro V _ _ d P θ hθ J j m p x q st hst
  exact kcol_split_proof P θ hθ J p x q st hst

end CritFPTAS.CITN.N
