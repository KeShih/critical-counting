import CritFPTAS.SCInterpBasic

/-!
# SC-INTERP node `exc_count` (proof; obligation `scinterp`)

Proves `SCInterp.ExcCountStmt d` (`SCInterpDefs.lean:511`, `SCInterpNodes.lean:45`,
`proof/interpolation.md:91,103`).
-/

set_option linter.unusedSectionVars false

noncomputable section

namespace CritFPTAS
namespace SCInterp
namespace N

open Finset AH

section helpers

variable {V : Type*} [DecidableEq V] {d : ℕ} (P : DirectedProblem V d)

/-! ## §1. Cumulative sums, live prefixes, and bare-path geometry -/

open Classical in
/-- `cumSum` rewritten as a sum over chronological steps via `stepHist`. -/
private lemma cumSum_eq_sum_stepHist (live : LiveP d) (a : Fn d) :
    ∀ {t : ℕ} (w : Word d t),
      cumSum live a t w = ∑ k : Fin t,
        if live (stepHist t w (Fin.rev k)).1 (stepHist t w (Fin.rev k)).2 then
          a (stepHist t w (Fin.rev k)).1 (stepHist t w (Fin.rev k)).2
        else 0
  | 0, _ => by simp [cumSum]
  | t + 1, w => by
    rw [cumSum, Fin.sum_univ_castSucc, cumSum_eq_sum_stepHist live a (Fin.tail w)]
    congr 1
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [Fin.rev_castSucc, stepHist_succ]
    · generalize hp : stepHist (t + 1) w (Fin.rev (Fin.last t)) = p
      have h0 : p = ⟨t, Fin.tail w⟩ := by rw [← hp, Fin.rev_last, stepHist_zero]
      subst h0
      rfl

/-- Every strict prefix `stepHist t w (Fin.rev k)` of a live word is live. -/
private lemma live_stepHist : ∀ {t : ℕ} {w : Word d t}, P.live w →
    ∀ k : Fin t, P.live (stepHist t w (Fin.rev k)).2
  | 0, _, _, k => k.elim0
  | t + 1, w, hw, k => by
    have htail : P.live (Fin.tail w) := AH.live_tail P hw
    refine Fin.lastCases ?_ (fun k' => ?_) k
    · rw [Fin.rev_last, stepHist_zero]
      exact htail
    · rw [Fin.rev_castSucc, stepHist_succ]
      exact live_stepHist htail k'

/-- Unpacking a successful `bareStep`. -/
private lemma bareStep_eq_some {bs bs' : BareState V} {ℓ : Letter d}
    (h : P.bareStep bs ℓ = some bs') :
    ∃ u, P.slots bs.cur bs.pred (ℓ.1 ℓ.2) = some u ∧ u ∈ P.S ∧ u ∉ bs.visited ∧
      bs' = ⟨insert u bs.visited, u, some bs.cur⟩ := by
  unfold DirectedProblem.bareStep at h
  cases hs : P.slots bs.cur bs.pred (ℓ.1 ℓ.2) with
  | none => rw [hs] at h; simp at h
  | some u =>
    simp only [hs] at h
    split_ifs at h with hu
    exact ⟨u, rfl, hu.1, hu.2, (Option.some.inj h).symm⟩

/-- In a successful bare run, `cur ∈ visited` and any predecessor lies in `visited`. -/
private lemma bareRun_mem_visited : ∀ {t : ℕ} {w : Word d t} {bs : BareState V},
    P.bareRun w = some bs →
      bs.cur ∈ bs.visited ∧ bs.visited ⊆ P.S ∧ ∀ x, bs.pred = some x → x ∈ bs.visited
  | 0, w, bs, h => by
    simp only [DirectedProblem.bareRun, Option.some.injEq] at h
    subst h
    refine ⟨mem_singleton_self _, singleton_subset_iff.2 P.root_mem, fun _ hx => by cases hx⟩
  | t + 1, w, bs, h => by
    obtain ⟨bs0, h0, hs⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨hcv, hvS, _⟩ := bareRun_mem_visited h0
    obtain ⟨u, _, huS, _, rfl⟩ := bareStep_eq_some P hs
    refine ⟨mem_insert_self _ _, insert_subset huS hvS, fun x hx => ?_⟩
    cases Option.some.inj hx
    exact mem_insert_of_mem hcv

/-- Full invariant of the bare state on a live word. -/
private lemma bareRun_inv_of_live {t : ℕ} {w : Word d t} (hw : P.live w) :
    ∃ bs : BareState V, P.bareRun w = some bs ∧
      bs.cur ∈ bs.visited ∧ bs.visited ⊆ P.S ∧
      (bs.pred = none → bs.cur = P.root) ∧
      (∀ x, bs.pred = some x → P.G.Adj bs.cur x) ∧
      (∀ x, bs.pred = some x → x ∈ bs.visited) := by
  obtain ⟨st, hst⟩ := Option.isSome_iff_exists.1 hw
  obtain ⟨bs, hbs, hcur, hpred, hcv, hvS, -, -⟩ := P.bare_inv w st hst
  have hI := P.run_inv w st hst
  have ⟨_, _, hpm⟩ := bareRun_mem_visited P hbs
  refine ⟨bs, hbs, hcv, hvS, ?_, ?_, hpm⟩
  · intro hp; rw [hcur]; exact hI.root (hpred ▸ hp)
  · intro x hx; rw [hcur]; exact hI.adj x (hpred ▸ hx)

/-- The vertex set of `barePath P w` equals `bs.visited` on a bare-live word. -/
private lemma barePath_toFinset_eq : ∀ {t : ℕ} {w : Word d t} {bs : BareState V},
    P.bareRun w = some bs → (SCGreen.barePath P w).toFinset = bs.visited
  | 0, w, bs, h => by
    simp only [DirectedProblem.bareRun, Option.some.injEq] at h
    subst h
    simp [SCGreen.barePath]
  | t + 1, w, bs, h => by
    obtain ⟨bs0, h0, hs⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨u, _, _, _, rfl⟩ := bareStep_eq_some P hs
    have hp : SCGreen.barePath P w = u :: SCGreen.barePath P (Fin.tail w) := by
      simp [SCGreen.barePath, h]
    rw [hp, List.toFinset_cons, barePath_toFinset_eq h0]

/-- `termV P w = bs.cur` when `P.bareRun w = some bs`. -/
private lemma termV_eq {t : ℕ} {w : Word d t} {bs : BareState V} (h : P.bareRun w = some bs) :
    termV P w = bs.cur := by
  simp [termV, h]

/-- `visited` is `insert (termV P w) (univ.image (pivAt P w))`, with `termV` fresh and `pivAt`
injective. -/
private lemma visited_pivAt_facts : ∀ {t : ℕ} {w : Word d t} {bs : BareState V},
    P.bareRun w = some bs →
      bs.visited = insert (termV P w) (univ.image (pivAt P w)) ∧
        termV P w ∉ univ.image (pivAt P w) ∧
        Function.Injective (pivAt P w)
  | 0, w, bs, h => by
    simp only [DirectedProblem.bareRun, Option.some.injEq] at h
    subst h
    refine ⟨by simp [termV, DirectedProblem.bareRun], by simp, fun i => i.elim0⟩
  | t + 1, w, bs, h => by
    obtain ⟨bs0, h0, hs⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨ih_vis, ih_fresh, ih_inj⟩ := visited_pivAt_facts h0
    obtain ⟨u, _, _, hunv, rfl⟩ := bareStep_eq_some P hs
    have hterm : termV P w = u := termV_eq P h
    have hterm0 : termV P (Fin.tail w) = bs0.cur := termV_eq P h0
    have hplast : pivAt P w (Fin.last t) = bs0.cur := by
      unfold pivAt; rw [bareAt_last, h0]
    have himg : univ.image (pivAt P w) = bs0.visited := by
      rw [ih_vis, hterm0]
      ext x
      simp only [mem_image, mem_univ, true_and, mem_insert]
      constructor
      · rintro ⟨k, rfl⟩
        refine Fin.lastCases (Or.inl hplast) (fun k' => Or.inr ⟨k', ?_⟩) k
        exact (pivAt_castSucc P w k').symm
      · rintro (rfl | ⟨k', rfl⟩)
        · exact ⟨Fin.last t, hplast⟩
        · exact ⟨k'.castSucc, pivAt_castSucc P w k'⟩
    refine ⟨by rw [hterm, himg], by rw [hterm, himg]; exact hunv, ?_⟩
    intro k₁ k₂
    refine Fin.lastCases ?_ (fun a => ?_) k₁
    · refine Fin.lastCases (fun _ => rfl) (fun b hEq => ?_) k₂
      rw [hplast, pivAt_castSucc] at hEq
      exact absurd (mem_image.2 ⟨b, mem_univ _, hEq.symm⟩) (hterm0 ▸ ih_fresh)
    · refine Fin.lastCases (fun hEq => ?_) (fun b hEq => ?_) k₂
      · rw [hplast, pivAt_castSucc] at hEq
        exact absurd (mem_image.2 ⟨a, mem_univ _, hEq⟩) (hterm0 ▸ ih_fresh)
      · rw [pivAt_castSucc, pivAt_castSucc] at hEq
        exact congrArg Fin.castSucc (ih_inj hEq)

/-- Every earlier pivot `pivAt P w k₁` (`k₁ ≤ k₂`) lies in the visited set at `k₂`. -/
private lemma pivAt_mem_bareAt_visited : ∀ {t : ℕ} {w : Word d t} {bs : BareState V},
    P.bareRun w = some bs → ∀ {k₁ k₂ : Fin t} {bs₂ : BareState V},
      k₁ ≤ k₂ → bareAt P w k₂ = some bs₂ → pivAt P w k₁ ∈ bs₂.visited
  | 0, _, _, _, k₁, _, _, _, _ => k₁.elim0
  | t + 1, w, bs, h, k₁, k₂, bs₂, hle, hb₂ => by
    obtain ⟨bs0, h0, hs⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨ih_vis, _, _⟩ := visited_pivAt_facts P h0
    refine Fin.lastCases ?_ (fun k₂' => ?_) k₂ hle hb₂
    · intro _ hb
      rw [bareAt_last, h0, Option.some.injEq] at hb
      subst hb
      have hterm0 : termV P (Fin.tail w) = bs0.cur := termV_eq P h0
      have hplast : pivAt P w (Fin.last t) = bs0.cur := by
        unfold pivAt; rw [bareAt_last, h0]
      rw [ih_vis, hterm0]
      refine Fin.lastCases (by rw [hplast]; exact mem_insert_self _ _) (fun k₁' => ?_) k₁
      rw [pivAt_castSucc]
      exact mem_insert_of_mem (mem_image_of_mem _ (mem_univ _))
    · intro hle' hb
      rw [bareAt_castSucc] at hb
      have hk1 : k₁.1 < t := lt_of_le_of_lt hle' k₂'.2
      have hk1eq : k₁ = Fin.castSucc ⟨k₁.1, hk1⟩ := by ext; rfl
      rw [hk1eq, pivAt_castSucc]
      exact pivAt_mem_bareAt_visited h0 (show (⟨k₁.1, hk1⟩ : Fin t) ≤ k₂' from hle') hb

/-- The visited set at any prefix `k` is a subset of the final visited set. -/
private lemma bareAt_visited_sub : ∀ {t : ℕ} {w : Word d t} {bs : BareState V},
    P.bareRun w = some bs → ∀ {k : Fin t} {bsk : BareState V},
      bareAt P w k = some bsk → bsk.visited ⊆ bs.visited
  | 0, _, _, _, k, _, _ => k.elim0
  | t + 1, w, bs, h, k, bsk, hb => by
    obtain ⟨bs0, h0, hs⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨u, _, _, _, rfl⟩ := bareStep_eq_some P hs
    refine Fin.lastCases ?_ (fun k' => ?_) k hb
    · intro hbl
      rw [bareAt_last, h0, Option.some.injEq] at hbl
      subst hbl
      exact subset_insert _ _
    · intro hbc
      rw [bareAt_castSucc] at hbc
      exact (bareAt_visited_sub h0 hbc).trans (subset_insert _ _)

/-- A predecessor `bsm.pred = some x` at step `m` is the immediately preceding pivot `m'`. -/
private lemma bareAt_pred_eq : ∀ {t : ℕ} {w : Word d t} {m : Fin t} {bsm : BareState V},
    bareAt P w m = some bsm → ∀ x, bsm.pred = some x →
      ∃ m' : Fin t, m'.1 + 1 = m.1 ∧ pivAt P w m' = x
  | 0, _, m, _, _, _, _ => m.elim0
  | t + 1, w, m, bsm, hb, x, hx => by
    refine Fin.lastCases ?_ (fun m₀ => ?_) m hb
    · intro hbl
      rw [bareAt_last] at hbl
      cases t with
      | zero =>
        simp only [DirectedProblem.bareRun, Option.some.injEq] at hbl
        subst hbl; cases hx
      | succ t' =>
        obtain ⟨bs0, h0, hs⟩ := Option.bind_eq_some_iff.1 hbl
        obtain ⟨_, _, _, _, rfl⟩ := bareStep_eq_some P hs
        cases Option.some.inj hx
        refine ⟨(Fin.last t').castSucc, by simp, ?_⟩
        rw [pivAt_castSucc]
        unfold pivAt
        rw [bareAt_last, h0]
    · intro hbc
      rw [bareAt_castSucc] at hbc
      obtain ⟨m', hm', hp⟩ := bareAt_pred_eq hbc x hx
      exact ⟨m'.castSucc, hm', by rw [pivAt_castSucc]; exact hp⟩

/-- The chosen slot at step `k` addresses the next pivot (or `termV` at the last step). -/
private lemma slotAt_chosen_eq : ∀ {t : ℕ} {w : Word d t} {bs : BareState V},
    P.bareRun w = some bs →
      (∀ k m : Fin t, k.1 + 1 = m.1 →
        slotAt P w k ((letterAt w k).1 (letterAt w k).2) = some (pivAt P w m)) ∧
      (∀ k : Fin t, k.1 + 1 = t →
        slotAt P w k ((letterAt w k).1 (letterAt w k).2) = some (termV P w))
  | 0, _, _, _ => ⟨fun k => k.elim0, fun k => k.elim0⟩
  | t + 1, w, bs, h => by
    obtain ⟨bs0, h0, hs⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨ih1, ih2⟩ := slotAt_chosen_eq h0
    obtain ⟨u, huslot, _, _, rfl⟩ := bareStep_eq_some P hs
    have hlast : slotAt P w (Fin.last t) ((letterAt w (Fin.last t)).1 (letterAt w (Fin.last t)).2) =
        some (termV P w) := by
      simp only [slotAt, bareAt_last, letterAt_last, h0, huslot, termV_eq P h]
    constructor
    · intro k m hkm
      refine Fin.lastCases ?_ (fun k₀ => ?_) k hkm
      · intro hkm'; exfalso; have := m.2; simp at hkm'; omega
      · intro hkm'
        rw [slotAt_castSucc, letterAt_castSucc]
        refine Fin.lastCases ?_ (fun m₀ => ?_) m hkm'
        · intro hkt
          have hp : pivAt P w (Fin.last t) = termV P (Fin.tail w) := by
            unfold pivAt; rw [bareAt_last, h0, termV_eq P h0]
          rw [hp]
          exact ih2 k₀ (by simpa using hkt)
        · intro hkm0
          rw [pivAt_castSucc]
          exact ih1 k₀ m₀ hkm0
    · intro k hk
      refine Fin.lastCases (fun _ => hlast) (fun k₀ hk₀ => ?_) k hk
      exfalso; have := k₀.2; simp at hk₀; omega

/-! ## §2. Bare-walk failure along a simple exterior chain -/

/-- A simple `P.G`-walk from `bs.cur` through unvisited vertices of `P.S` back to `z ∈ bs.visited`
forces `¬ AllLive P.bareLiveP (q.length + 1) s u` (`proof/interpolation.md:91,103`). -/
private lemma bareFail_from_walk :
    ∀ {a b : V} (q : P.G.Walk a b) {s : ℕ} (u : Word d s) (bs : BareState V) (z : V),
      P.bareRun u = some bs →
      bs.cur = a →
      bs.cur ∈ bs.visited →
      (bs.pred = none → bs.cur = P.root) →
      (∀ x, bs.pred = some x → P.G.Adj bs.cur x) →
      (∀ x, bs.pred = some x → x ∈ bs.visited) →
      q.support.Nodup →
      (∀ x ∈ q.support.tail, x ∈ P.S ∧ x ∉ bs.visited) →
      z ∈ P.S →
      z ∈ bs.visited →
      P.G.Adj b z →
      (q.length = 0 → bs.pred ≠ some z) →
      (q.length = 1 → a ≠ z) →
      ¬ AllLive P.bareLiveP (q.length + 1) s u
  | a, _, .nil, s, u, bs, z, hrun, hcur, _, hroot, hpadj, _, _, _, hzS, hzvis, hbz, hne0, _ => by
    intro hall
    have hadj : P.G.Adj bs.cur z := hcur ▸ hbz
    obtain ⟨j, hj⟩ := P.slot_cover bs.cur bs.pred z hzS hadj (hne0 rfl) hroot hpadj
    have h1 := (hall ((1 : Equiv.Perm (Fin d)), j)).1
    show False
    have hb : (P.bareRun (ext u ((1 : Equiv.Perm (Fin d)), j))).isSome = true := h1
    rw [P.bareRun_ext, hrun] at hb
    simp only [Option.bind_some, DirectedProblem.bareStep, Equiv.Perm.coe_one, id_eq, hj] at hb
    simp [hzvis] at hb
  | a, b, .cons (v := c) hac q', s, u, bs, z, hrun, hcur, hcv, hroot, hpadj, hpvis,
      hnodup, htail, hzS, hzvis, hbz, _, hne1 => by
    intro hall
    have hc_mem : c ∈ (SimpleGraph.Walk.cons hac q').support.tail := by
      simp [SimpleGraph.Walk.start_mem_support]
    obtain ⟨hcS, hcnv⟩ := htail c hc_mem
    have hne_c : bs.pred ≠ some c := fun hp => hcnv (hpvis c hp)
    obtain ⟨j, hj⟩ := P.slot_cover bs.cur bs.pred c hcS (hcur ▸ hac) hne_c hroot hpadj
    set ℓ : Letter d := ((1 : Equiv.Perm (Fin d)), j)
    set bs' : BareState V := ⟨insert c bs.visited, c, some bs.cur⟩
    have hrun' : P.bareRun (ext u ℓ) = some bs' := by
      rw [P.bareRun_ext, hrun]
      simp only [Option.bind_some, DirectedProblem.bareStep, ℓ, Equiv.Perm.coe_one, id_eq, hj]
      simp [hcS, hcnv, bs']
    have hnd' : q'.support.Nodup := (List.nodup_cons.1 (by simpa using hnodup)).2
    have hc_not_tail : c ∉ q'.support.tail := by
      cases hq : q'.support with
      | nil => simp
      | cons x xs =>
        have hx0 : q'.support.head? = some c := by cases q' <;> simp
        rw [hq] at hx0
        have hx : x = c := Option.some.inj hx0
        rw [hq, hx] at hnd'
        exact (List.nodup_cons.1 hnd').1
    have htail' : ∀ x ∈ q'.support.tail, x ∈ P.S ∧ x ∉ bs'.visited := by
      intro x hx
      have hx' : x ∈ (SimpleGraph.Walk.cons hac q').support.tail := by
        simp only [SimpleGraph.Walk.support_cons, List.tail_cons]
        exact List.mem_of_mem_tail hx
      obtain ⟨hxS, hxnv⟩ := htail x hx'
      refine ⟨hxS, ?_⟩
      simp only [bs', mem_insert, not_or]
      exact ⟨fun hxc => hc_not_tail (hxc ▸ hx), hxnv⟩
    have hne0' : q'.length = 0 → bs'.pred ≠ some z := by
      intro h0 hp
      have hlen1 : (SimpleGraph.Walk.cons hac q').length = 1 := by simp [h0]
      exact hne1 hlen1 (hcur ▸ Option.some.inj hp)
    have hne1' : q'.length = 1 → c ≠ z := fun _ hcz => hcnv (hcz ▸ hzvis)
    have hall' : AllLive P.bareLiveP (q'.length + 1) (s + 1) (ext u ℓ) := (hall ℓ).2
    exact bareFail_from_walk q' (ext u ℓ) bs' z hrun' rfl (mem_insert_self _ _)
      (fun h => by cases h) (fun x hx => by cases Option.some.inj hx; exact hcur ▸ hac.symm)
      (fun x hx => by cases Option.some.inj hx; exact mem_insert_of_mem hcv)
      hnd' htail' hzS (mem_insert_of_mem hzvis) hbz hne0' hne1' hall'

/-- Monotonicity of `bareClose` in the window radius. -/
private lemma bareClose_mono {r₁ r₂ t : ℕ} {w : Word d t} (hr : r₁ ≤ r₂)
    (h : P.bareClose r₁ w) : P.bareClose r₂ w := by
  intro hall
  exact h (DirectedProblem.allLive_mono P.bareLiveP r₁ (r₂ - r₁) t w
    (by rwa [Nat.add_sub_cancel' hr]))

/-- A single-step bare failure at slot `s` of departure `k` triggers `bareClose 1`. -/
private lemma bareClose_one_of_slot_fail {t : ℕ} {w : Word d t} {k : Fin t} {bsk : BareState V}
    (hb : bareAt P w k = some bsk) (s : Fin d)
    (hfail : ∀ u, P.slots bsk.cur bsk.pred s = some u → ¬ (u ∈ P.S ∧ u ∉ bsk.visited)) :
    P.bareClose 1 (stepHist t w (Fin.rev k)).2 := by
  intro hall
  have h1 := (hall ((1 : Equiv.Perm (Fin d)), s)).1
  have hrun : (P.bareRun (ext (stepHist t w (Fin.rev k)).2 ((1 : Equiv.Perm (Fin d)), s))).isSome =
      true := h1
  rw [P.bareRun_ext] at hrun
  change ((bareAt P w k).bind _).isSome = true at hrun
  rw [hb] at hrun
  simp only [Option.bind_some, DirectedProblem.bareStep, Equiv.Perm.coe_one, id_eq] at hrun
  cases hs : P.slots bsk.cur bsk.pred s with
  | none => simp only [hs] at hrun; simp at hrun
  | some u =>
    simp only [hs] at hrun
    rw [if_neg (hfail u hs)] at hrun
    simp at hrun

/-- Every vertex in the support of a non-nil walk in `extG P vs` lies in `P.S` and outside `vs`. -/
private lemma extG_walk_support_mem {vs : Finset V} :
    ∀ {a b : V} (p : (SCForest.extG P vs).Walk a b), 1 ≤ p.length →
      ∀ x ∈ p.support, x ∈ P.S ∧ x ∉ vs
  | _, _, .nil, hlen, _, _ => by simp at hlen
  | a, b, .cons (v := c) hac p', _, x, hx => by
    simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hx
    rcases hx with rfl | hx'
    · exact ⟨hac.1.2.1, hac.2.1⟩
    · cases p' with
      | nil =>
        simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hx'
        subst hx'
        exact ⟨hac.1.2.2, hac.2.2⟩
      | cons hcd p'' =>
        exact extG_walk_support_mem (.cons hcd p'') (by simp) x hx'

/-- Graph homomorphism from `extG P vs` to `P.GS`. -/
private def extGToGS (vs : Finset V) : SCForest.extG P vs →g P.GS where
  toFun := id
  map_rel' h := h.1

/-- Graph homomorphism from `extG P vs` to `P.G`. -/
private def extGToG (vs : Finset V) : SCForest.extG P vs →g P.G where
  toFun := id
  map_rel' h := h.1.1

/-! ## §3. Flagged departures and `P.GS`-balls -/

open Classical in
/-- Departures `k : Fin t` flagged by `bareClose (rb + 1)`. -/
private def flagged (rb : ℕ) {t : ℕ} (w : Word d t) : Finset (Fin t) :=
  univ.filter (fun k => P.bareClose (rb + 1) (stepHist t w (Fin.rev k)).2)

/-- The number of flagged departures is at most `dampCharge`. -/
private lemma card_flagged_le_dampCharge (Dp : V → ℝ) (hDp : ∀ v, 0 ≤ Dp v) (rb : ℕ)
    {t : ℕ} (w : Word d t) (hw : P.live w) :
    ((flagged P rb w).card : ℝ) ≤ P.dampCharge Dp rb t w := by
  classical
  unfold DirectedProblem.dampCharge
  rw [cumSum_eq_sum_stepHist]
  have hcard : ((flagged P rb w).card : ℝ) =
      ∑ k : Fin t, if P.bareClose (rb + 1) (stepHist t w (Fin.rev k)).2 then (1 : ℝ) else 0 := by
    rw [flagged, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs <;> simp
  rw [hcard]
  refine Finset.sum_le_sum fun k _ => ?_
  have hlive : P.liveP (stepHist t w (Fin.rev k)).1 (stepHist t w (Fin.rev k)).2 :=
    live_stepHist P hw k
  rw [if_pos hlive]
  have hcD : 0 ≤ P.chargeD Dp (stepHist t w (Fin.rev k)).1 (stepHist t w (Fin.rev k)).2 := by
    unfold DirectedProblem.chargeD
    split
    · exact hDp _
    · exact le_rfl
  unfold DirectedProblem.bareCloseInd
  linarith

section fintype

variable [Fintype V]

open Classical in
/-- The ball of radius `r` around `v` in `P.GS`. -/
private def gsBall (v : V) (r : ℕ) : Finset V :=
  univ.filter (fun u => ∃ p : P.GS.Walk v u, p.length ≤ r)

/-- Cardinality bound `(gsBall P v r).card ≤ (d + 2) ^ r` via `GS_degree_le`. -/
private lemma card_gsBall_le (v : V) : ∀ r : ℕ, (gsBall P v r).card ≤ (d + 2) ^ r
  | 0 => by
    classical
    have hsub : gsBall P v 0 ⊆ {v} := by
      intro u hu
      obtain ⟨p, hp⟩ := (mem_filter.1 hu).2
      rw [mem_singleton]
      exact (SimpleGraph.Walk.eq_of_length_eq_zero (Nat.eq_zero_of_le_zero hp)).symm
    exact (card_le_card hsub).trans (by simp)
  | r + 1 => by
    classical
    have hsub : gsBall P v (r + 1) ⊆
        gsBall P v r ∪ (gsBall P v r).biUnion (fun x => P.GS.neighborFinset x) := by
      intro u hu
      obtain ⟨p, hp⟩ := (mem_filter.1 hu).2
      by_cases hle : p.length ≤ r
      · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, p, hle⟩)
      · have hpos : 0 < p.reverse.length := by rw [SimpleGraph.Walk.length_reverse]; omega
        cases hpr : p.reverse with
        | nil => rw [hpr] at hpos; simp at hpos
        | cons hadj q' =>
          rename_i x
          have hqlen : q'.reverse.length ≤ r := by
            rw [SimpleGraph.Walk.length_reverse]
            have h1 : p.reverse.length = q'.length + 1 := by rw [hpr]; rfl
            rw [SimpleGraph.Walk.length_reverse] at h1
            omega
          refine mem_union_right _ (mem_biUnion.2 ⟨x, mem_filter.2 ⟨mem_univ _, q'.reverse, hqlen⟩, ?_⟩)
          exact (SimpleGraph.mem_neighborFinset P.GS x u).2 hadj.symm
    have hdeg : ∀ x : V, (P.GS.neighborFinset x).card ≤ d + 1 := fun x => by
      rw [SimpleGraph.card_neighborFinset_eq_degree]
      exact P.GS_degree_le x
    calc (gsBall P v (r + 1)).card
        ≤ (gsBall P v r).card + ((gsBall P v r).biUnion (fun x => P.GS.neighborFinset x)).card :=
          (card_le_card hsub).trans (card_union_le _ _)
      _ ≤ (gsBall P v r).card + ∑ x ∈ gsBall P v r, (P.GS.neighborFinset x).card :=
          Nat.add_le_add_left card_biUnion_le _
      _ ≤ (gsBall P v r).card + ∑ _x ∈ gsBall P v r, (d + 1) :=
          Nat.add_le_add_left (sum_le_sum fun x _ => hdeg x) _
      _ = (d + 2) * (gsBall P v r).card := by
          rw [sum_const, smul_eq_mul]; ring
      _ ≤ (d + 2) * (d + 2) ^ r := Nat.mul_le_mul_left _ (card_gsBall_le v r)
      _ = (d + 2) ^ (r + 1) := by rw [pow_succ']

/-- For `u ∈ exX P (barePath P w)`, `(slotsTo P w k u).card` is `1` if `P.GS.Adj (pivAt P w k) u`
and `0` otherwise. -/
private lemma card_slotsTo_exX {t : ℕ} {w : Word d t} (hw : P.live w)
    {u : V} (hu : u ∈ SCForest.exX P (SCGreen.barePath P w)) (k : Fin t) :
    (slotsTo P w k u).card = if P.GS.Adj (pivAt P w k) u then 1 else 0 := by
  obtain ⟨bs, hbs, _, hvS, _, _, _⟩ := bareRun_inv_of_live P hw
  obtain ⟨bsk, hbk, hcvk, hvSk, hrootk, hpadjk, hpvisk⟩ :=
    bareRun_inv_of_live P (live_stepHist P hw k)
  have hbk' : bareAt P w k = some bsk := hbk
  have hpiv : pivAt P w k = bsk.cur := by unfold pivAt; rw [hbk']
  have hpath : (SCGreen.barePath P w).toFinset = bs.visited := barePath_toFinset_eq P hbs
  have hunl : u ∉ bs.visited := hpath ▸ (mem_filter.1 hu).2.1
  have huS : u ∈ P.S := by
    obtain ⟨_, _, hadj⟩ := (mem_filter.1 hu).2.2
    exact hadj.2.2
  have hsub : bsk.visited ⊆ bs.visited := bareAt_visited_sub P hbs hbk'
  split_ifs with hadj
  · have hne_pred : bsk.pred ≠ some u := fun hp => hunl (hsub (hpvisk u hp))
    obtain ⟨s, hs⟩ := P.slot_cover bsk.cur bsk.pred u huS (hpiv ▸ hadj.1) hne_pred hrootk hpadjk
    have hs_slot : slotAt P w k s = some u := by unfold slotAt; rw [hbk']; exact hs
    have hs_side : s ∈ sideSlots (letterAt w k) := by
      rw [sideSlots, mem_filter]
      refine ⟨mem_univ _, fun heq => ?_⟩
      obtain ⟨hch1, hch2⟩ := slotAt_chosen_eq P hbs
      obtain ⟨hvis, _, _⟩ := visited_pivAt_facts P hbs
      have huv : u ∈ bs.visited := by
        by_cases hkt : k.1 + 1 < t
        · have h1 := hch1 k ⟨k.1 + 1, hkt⟩ rfl
          rw [← heq, hs_slot, Option.some.injEq] at h1
          rw [h1, hvis]
          exact mem_insert_of_mem (mem_image_of_mem _ (mem_univ _))
        · have h2 := hch2 k (by have := k.2; omega)
          rw [← heq, hs_slot, Option.some.injEq] at h2
          rw [h2, hvis]
          exact mem_insert_self _ _
      exact hunl huv
    have huniq : slotsTo P w k u = {s} := by
      ext s'
      simp only [slotsTo, mem_filter, mem_singleton]
      constructor
      · rintro ⟨_, hs'⟩
        unfold slotAt at hs'
        rw [hbk'] at hs'
        exact P.slot_inj bsk.cur bsk.pred s' s u hs' hs
      · rintro rfl
        exact ⟨hs_side, hs_slot⟩
    rw [huniq, card_singleton]
  · have hempty : slotsTo P w k u = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro s hs
      have hss := (mem_filter.1 hs).2
      unfold slotAt at hss
      rw [hbk'] at hss
      have hGadj : P.G.Adj (pivAt P w k) u := hpiv ▸ (P.slot_adj _ _ _ _ hss).1
      have hpS : pivAt P w k ∈ P.S := hpiv ▸ hvSk hcvk
      exact hadj ⟨hGadj, hpS, huS⟩
    rw [hempty, card_empty]

/-! ## §4. Part 1: bounding exceptional roots and exceptional slots (`nExc`) -/

/-- Exceptional exterior roots (`exX \ ordRoots`) are bounded by `(d + 1) * (1 + #flagged)`. -/
private lemma card_exc_roots_le {rb : ℕ} (hrb : 1 ≤ rb) {t : ℕ} {w : Word d t} (hw : P.live w) :
    (SCForest.exX P (SCGreen.barePath P w) \ ordRoots P w).card ≤
      (d + 1) * (1 + (flagged P rb w).card) := by
  classical
  obtain ⟨bs, hbs, _, hvS, _, _, _⟩ := bareRun_inv_of_live P hw
  obtain ⟨hvis, _, hpiv_inj⟩ := visited_pivAt_facts P hbs
  have hpath : (SCGreen.barePath P w).toFinset = bs.visited := barePath_toFinset_eq P hbs
  have hsub : SCForest.exX P (SCGreen.barePath P w) \ ordRoots P w ⊆
      P.GS.neighborFinset (termV P w) ∪
        (flagged P rb w).biUnion (fun k => P.GS.neighborFinset (pivAt P w k)) := by
    intro u hu
    obtain ⟨huX, huNotOrd⟩ := mem_sdiff.1 hu
    have hunl : u ∉ bs.visited := hpath ▸ (mem_filter.1 huX).2.1
    obtain ⟨v, hv, hvu⟩ := (mem_filter.1 huX).2.2
    have huS : u ∈ P.S := hvu.2.2
    by_cases ht_adj : P.GS.Adj (termV P w) u
    · exact mem_union_left _ ((SimpleGraph.mem_neighborFinset P.GS _ _).2 ht_adj)
    · have hne1 : addrCount P w u ≠ 1 := by
        intro h1
        exact huNotOrd (mem_filter.2 ⟨huX, h1, ht_adj⟩)
      set Su : Finset (Fin t) := univ.filter (fun k => P.GS.Adj (pivAt P w k) u)
      have haddr : addrCount P w u = Su.card := by
        unfold addrCount
        rw [Finset.card_filter]
        exact Finset.sum_congr rfl fun k _ => card_slotsTo_exX P hw huX k
      have hSu_pos : 0 < Su.card := by
        rw [hpath, hvis, mem_insert] at hv
        rcases hv with rfl | hvk
        · exact absurd hvu ht_adj
        · obtain ⟨k, _, rfl⟩ := mem_image.1 hvk
          exact card_pos.2 ⟨k, mem_filter.2 ⟨mem_univ _, hvu⟩⟩
      have hSu_gt1 : 1 < Su.card := by omega
      obtain ⟨k₁, hk₁, k₂, hk₂, hne⟩ := one_lt_card.1 hSu_gt1
      have hadj₁ : P.GS.Adj (pivAt P w k₁) u := (mem_filter.1 hk₁).2
      have hadj₂ : P.GS.Adj (pivAt P w k₂) u := (mem_filter.1 hk₂).2
      have hflag : ∀ {a b : Fin t}, a < b → P.GS.Adj (pivAt P w a) u → P.GS.Adj (pivAt P w b) u →
          b ∈ flagged P rb w := by
        intro a b hab ha hb'
        obtain ⟨bsb, hbb, hcvb, hvSb, hrootb, hpadjb, hpvisb⟩ :=
          bareRun_inv_of_live P (live_stepHist P hw b)
        have hbb' : bareAt P w b = some bsb := hbb
        have hcurb : bsb.cur = pivAt P w b := by unfold pivAt; rw [hbb']
        have hva_vis : pivAt P w a ∈ bsb.visited :=
          pivAt_mem_bareAt_visited P hbs (le_of_lt hab) hbb'
        have hvaS : pivAt P w a ∈ P.S := hvSb hva_vis
        have hunv : u ∉ bsb.visited := fun h => hunl (bareAt_visited_sub P hbs hbb' h)
        let q : P.G.Walk (pivAt P w b) u := .cons hb'.1 .nil
        have hfail : P.bareClose 2 (stepHist t w (Fin.rev b)).2 :=
          bareFail_from_walk P q (stepHist t w (Fin.rev b)).2 bsb (pivAt P w a)
            hbb hcurb hcvb hrootb hpadjb hpvisb
            (by simp [q, P.G.ne_of_adj hb'.1])
            (by intro x hx; simp [q] at hx; subst hx; exact ⟨huS, hunv⟩)
            hvaS hva_vis ha.1.symm
            (by simp [q])
            (fun _ heq => hab.ne' (hpiv_inj heq))
        exact mem_filter.2 ⟨mem_univ _, bareClose_mono P (by omega) hfail⟩
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact mem_union_right _ (mem_biUnion.2
          ⟨k₂, hflag hlt hadj₁ hadj₂, (SimpleGraph.mem_neighborFinset P.GS _ _).2 hadj₂⟩)
      · exact mem_union_right _ (mem_biUnion.2
          ⟨k₁, hflag hgt hadj₂ hadj₁, (SimpleGraph.mem_neighborFinset P.GS _ _).2 hadj₁⟩)
  have hdeg : ∀ x : V, (P.GS.neighborFinset x).card ≤ d + 1 := fun x => by
    rw [SimpleGraph.card_neighborFinset_eq_degree]; exact P.GS_degree_le x
  calc (SCForest.exX P (SCGreen.barePath P w) \ ordRoots P w).card
      ≤ (P.GS.neighborFinset (termV P w)).card +
          ((flagged P rb w).biUnion (fun k => P.GS.neighborFinset (pivAt P w k))).card :=
        (card_le_card hsub).trans (card_union_le _ _)
    _ ≤ (d + 1) + ∑ k ∈ flagged P rb w, (P.GS.neighborFinset (pivAt P w k)).card :=
        Nat.add_le_add (hdeg _) card_biUnion_le
    _ ≤ (d + 1) + ∑ _k ∈ flagged P rb w, (d + 1) :=
        Nat.add_le_add_left (sum_le_sum fun k _ => hdeg _) _
    _ = (d + 1) * (1 + (flagged P rb w).card) := by rw [sum_const, smul_eq_mul]; ring

/-- At most `(d + 1) * A.card` side slots address vertices in a set `A ⊆ P.S`. -/
private lemma card_slots_targeting_le {t : ℕ} {w : Word d t} (hw : P.live w)
    (A : Finset V) (hAS : A ⊆ P.S) :
    ((univ.sigma (fun k : Fin t => excSlots P w k)).filter
      (fun ks => ∃ u ∈ A, slotAt P w ks.1 ks.2 = some u)).card ≤ (d + 1) * A.card := by
  classical
  obtain ⟨bs, hbs, _, hvS, _, _, _⟩ := bareRun_inv_of_live P hw
  obtain ⟨hvis, _, hpiv_inj⟩ := visited_pivAt_facts P hbs
  set E := univ.sigma (fun k : Fin t => excSlots P w k)
  have hsub : E.filter (fun ks => ∃ u ∈ A, slotAt P w ks.1 ks.2 = some u) ⊆
      A.biUnion (fun u => E.filter (fun ks => slotAt P w ks.1 ks.2 = some u)) := by
    intro ks hks
    obtain ⟨hksE, u, huA, hsu⟩ := mem_filter.1 hks
    exact mem_biUnion.2 ⟨u, huA, mem_filter.2 ⟨hksE, hsu⟩⟩
  have hsingle : ∀ u ∈ A, (E.filter (fun ks => slotAt P w ks.1 ks.2 = some u)).card ≤ d + 1 := by
    intro u huA
    have hmap : Set.MapsTo (fun ks : (k : Fin t) × Fin d => pivAt P w ks.1)
        ↑(E.filter (fun ks => slotAt P w ks.1 ks.2 = some u))
        ↑(P.GS.neighborFinset u) := by
      intro ks hks
      simp only [mem_coe, mem_filter] at hks ⊢
      obtain ⟨_, hsu⟩ := hks
      obtain ⟨bsk, hbk, hcvk, hvSk, _, _, _⟩ := bareRun_inv_of_live P (live_stepHist P hw ks.1)
      have hbk' : bareAt P w ks.1 = some bsk := hbk
      unfold slotAt at hsu
      rw [hbk'] at hsu
      have hpiv : pivAt P w ks.1 = bsk.cur := by unfold pivAt; rw [hbk']
      rw [SimpleGraph.mem_neighborFinset]
      exact ⟨hpiv ▸ (P.slot_adj _ _ _ _ hsu).1.symm, hAS huA, hpiv ▸ hvSk hcvk⟩
    have hinj : Set.InjOn (fun ks : (k : Fin t) × Fin d => pivAt P w ks.1)
        ↑(E.filter (fun ks => slotAt P w ks.1 ks.2 = some u)) := by
      intro ks₁ h₁ ks₂ h₂ hEq
      have hk : ks₁.1 = ks₂.1 := hpiv_inj hEq
      obtain ⟨_, hs₁⟩ := mem_filter.1 (mem_coe.1 h₁)
      obtain ⟨_, hs₂⟩ := mem_filter.1 (mem_coe.1 h₂)
      obtain ⟨bsk, hbk, _, _, _, _, _⟩ := bareRun_inv_of_live P (live_stepHist P hw ks₁.1)
      have hbk' : bareAt P w ks₁.1 = some bsk := hbk
      cases ks₁ with | mk k₁ s₁ =>
      cases ks₂ with | mk k₂ s₂ =>
      dsimp at hk hs₁ hs₂
      subst hk
      unfold slotAt at hs₁ hs₂
      rw [hbk'] at hs₁ hs₂
      have hs : s₁ = s₂ := P.slot_inj bsk.cur bsk.pred s₁ s₂ u hs₁ hs₂
      subst hs; rfl
    calc (E.filter (fun ks => slotAt P w ks.1 ks.2 = some u)).card
        ≤ (P.GS.neighborFinset u).card := card_le_card_of_injOn _ hmap hinj
      _ ≤ d + 1 := by rw [SimpleGraph.card_neighborFinset_eq_degree]; exact P.GS_degree_le u
  calc (E.filter (fun ks => ∃ u ∈ A, slotAt P w ks.1 ks.2 = some u)).card
      ≤ (A.biUnion (fun u => E.filter (fun ks => slotAt P w ks.1 ks.2 = some u))).card :=
        card_le_card hsub
    _ ≤ ∑ u ∈ A, (E.filter (fun ks => slotAt P w ks.1 ks.2 = some u)).card := card_biUnion_le
    _ ≤ ∑ _u ∈ A, (d + 1) := sum_le_sum hsingle
    _ = (d + 1) * A.card := by rw [sum_const, smul_eq_mul, mul_comm]

/-- Bound on total exceptional slots `∑ k, (excSlots P w k).card`. -/
private lemma sum_excSlots_le {rb : ℕ} (hrb : 1 ≤ rb) {t : ℕ} {w : Word d t} (hw : P.live w) :
    (∑ k : Fin t, (excSlots P w k).card) ≤
      (d + (d + 1) * (d + 2)) * (1 + (flagged P rb w).card) := by
  classical
  obtain ⟨bs, hbs, hcv, hvS, _, _, _⟩ := bareRun_inv_of_live P hw
  obtain ⟨hvis, _, hpiv_inj⟩ := visited_pivAt_facts P hbs
  have hpath : (SCGreen.barePath P w).toFinset = bs.visited := barePath_toFinset_eq P hbs
  set E := univ.sigma (fun k : Fin t => excSlots P w k)
  set A : Finset V :=
    insert (termV P w) ((flagged P rb w).image (pivAt P w) ∪
      (SCForest.exX P (SCGreen.barePath P w) \ ordRoots P w))
  have hAS : A ⊆ P.S := by
    intro x hx
    simp only [A, mem_insert, mem_union, mem_image, mem_sdiff] at hx
    rcases hx with rfl | ⟨k, _, rfl⟩ | ⟨hxX, _⟩
    · exact hvS (hvis ▸ mem_insert_self _ _)
    · exact hvS (hvis ▸ mem_insert_of_mem (mem_image_of_mem _ (mem_univ _)))
    · obtain ⟨_, _, hadj⟩ := (mem_filter.1 hxX).2.2
      exact hadj.2.2
  have hcover : E ⊆ E.filter (fun ks => ks.1 ∈ flagged P rb w) ∪
      E.filter (fun ks => ∃ u ∈ A, slotAt P w ks.1 ks.2 = some u) := by
    intro ks hks
    rcases ks with ⟨k, s⟩
    have hs_exc : s ∈ excSlots P w k := (mem_sigma.1 hks).2
    have hs_side : s ∈ sideSlots (letterAt w k) := (mem_filter.1 hs_exc).1
    have hs_notOrd : ∀ i ∈ ordRoots P w, slotAt P w k s ≠ some i := (mem_filter.1 hs_exc).2
    obtain ⟨bsk, hbk, hcvk, hvSk, hrootk, hpadjk, hpvisk⟩ :=
      bareRun_inv_of_live P (live_stepHist P hw k)
    have hbk' : bareAt P w k = some bsk := hbk
    have hcurk : pivAt P w k = bsk.cur := by unfold pivAt; rw [hbk']
    cases hsl : slotAt P w k s with
    | none =>
      have hfail : P.bareClose 1 (stepHist t w (Fin.rev k)).2 :=
        bareClose_one_of_slot_fail P hbk' s fun u hu => by
          simp only [slotAt, hbk', hu] at hsl; cases hsl
      exact mem_union_left _ (mem_filter.2 ⟨hks, mem_filter.2 ⟨mem_univ _,
        bareClose_mono P (by omega) hfail⟩⟩)
    | some u =>
      have huslot : P.slots bsk.cur bsk.pred s = some u := by
        unfold slotAt at hsl; rw [hbk'] at hsl; exact hsl
      by_cases huS : u ∈ P.S
      · by_cases hul : u ∈ bs.visited
        · rw [hvis, mem_insert] at hul
          rcases hul with rfl | hup
          · exact mem_union_right _ (mem_filter.2 ⟨hks, termV P w, mem_insert_self _ _, hsl⟩)
          · obtain ⟨m, _, rfl⟩ := mem_image.1 hup
            have hne_km : k ≠ m := by
              intro hEq; subst hEq
              exact P.G.loopless.irrefl _ (hcurk ▸ (P.slot_adj _ _ _ _ huslot).1)
            rcases lt_or_gt_of_ne hne_km with hlt | hgt
            · -- Chord to later pivot `m`: charge `m` by 1-step bare failure.
              have hne_next : k.1 + 1 ≠ m.1 := by
                intro hnext
                have hch := (slotAt_chosen_eq P hbs).1 k m hnext
                unfold slotAt at hch; rw [hbk'] at hch
                have heq_s := P.slot_inj bsk.cur bsk.pred s _ _ huslot hch
                exact (mem_filter.1 hs_side).2 heq_s
              obtain ⟨bsm, hbm, hcvm, hvSm, hrootm, hpadjm, hpvism⟩ :=
                bareRun_inv_of_live P (live_stepHist P hw m)
              have hbm' : bareAt P w m = some bsm := hbm
              have hcurm : bsm.cur = pivAt P w m := by unfold pivAt; rw [hbm']
              have hvk_vis : pivAt P w k ∈ bsm.visited :=
                pivAt_mem_bareAt_visited P hbs (le_of_lt hlt) hbm'
              have hne_pred : bsm.pred ≠ some (pivAt P w k) := by
                intro hp
                obtain ⟨m', hm', hpm'⟩ := bareAt_pred_eq P hbm' (pivAt P w k) hp
                have hkm' : k = m' := hpiv_inj hpm'.symm
                exact hne_next (by rw [hkm', hm'])
              have hfail_m : P.bareClose 1 (stepHist t w (Fin.rev m)).2 :=
                bareFail_from_walk P (.nil : P.G.Walk (pivAt P w m) (pivAt P w m))
                  (stepHist t w (Fin.rev m)).2 bsm (pivAt P w k)
                  hbm hcurm hcvm hrootm hpadjm hpvism
                  (by simp) (by simp) (hvSm hvk_vis) hvk_vis
                  (hcurk ▸ (P.slot_adj _ _ _ _ huslot).1).symm
                  (fun _ => hne_pred) (by simp)
              have hm_fl : m ∈ flagged P rb w :=
                mem_filter.2 ⟨mem_univ _, bareClose_mono P (by omega) hfail_m⟩
              have huA : pivAt P w m ∈ A :=
                mem_insert_of_mem (mem_union_left _ (mem_image_of_mem _ hm_fl))
              exact mem_union_right _ (mem_filter.2 ⟨hks, pivAt P w m, huA, hsl⟩)
            · -- Chord to earlier pivot `m < k`: charge `k` by 1-step bare failure.
              have hvm_vis : pivAt P w m ∈ bsk.visited :=
                pivAt_mem_bareAt_visited P hbs (le_of_lt hgt) hbk'
              have hfail_k : P.bareClose 1 (stepHist t w (Fin.rev k)).2 :=
                bareClose_one_of_slot_fail P hbk' s fun u' hu' => by
                  rw [huslot, Option.some.injEq] at hu'
                  subst hu'; simp [hvm_vis]
              exact mem_union_left _ (mem_filter.2 ⟨hks, mem_filter.2 ⟨mem_univ _,
                bareClose_mono P (by omega) hfail_k⟩⟩)
        · -- Exterior root `u ∉ l.toFinset`: must lie in `exX \ ordRoots ⊆ A`.
          have huX : u ∈ SCForest.exX P (SCGreen.barePath P w) := by
            rw [SCForest.exX, SCForest.extRoots, mem_filter]
            refine ⟨mem_univ _, hpath ▸ hul, pivAt P w k, ?_, ?_⟩
            · rw [hpath, hvis]; exact mem_insert_of_mem (mem_image_of_mem _ (mem_univ _))
            · exact ⟨hcurk ▸ (P.slot_adj _ _ _ _ huslot).1, hcurk ▸ hvSk hcvk, huS⟩
          have huNotOrd : u ∉ ordRoots P w := fun hord => hs_notOrd u hord hsl
          have huA : u ∈ A := mem_insert_of_mem (mem_union_right _ (mem_sdiff.2 ⟨huX, huNotOrd⟩))
          exact mem_union_right _ (mem_filter.2 ⟨hks, u, huA, hsl⟩)
      · -- Neighbour outside `P.S`: charge `k` by 1-step bare failure.
        have hfail_k : P.bareClose 1 (stepHist t w (Fin.rev k)).2 :=
          bareClose_one_of_slot_fail P hbk' s fun u' hu' => by
            rw [huslot, Option.some.injEq] at hu'
            subst hu'; simp [huS]
        exact mem_union_left _ (mem_filter.2 ⟨hks, mem_filter.2 ⟨mem_univ _,
          bareClose_mono P (by omega) hfail_k⟩⟩)
  have hE1 : (E.filter (fun ks => ks.1 ∈ flagged P rb w)).card ≤ d * (flagged P rb w).card := by
    have hsub1 : E.filter (fun ks => ks.1 ∈ flagged P rb w) ⊆
        (flagged P rb w).sigma (fun _ => (univ : Finset (Fin d))) := by
      intro ks hks
      exact mem_sigma.2 ⟨(mem_filter.1 hks).2, mem_univ _⟩
    calc (E.filter (fun ks => ks.1 ∈ flagged P rb w)).card
        ≤ ((flagged P rb w).sigma (fun _ => (univ : Finset (Fin d)))).card := card_le_card hsub1
      _ = d * (flagged P rb w).card := by
          rw [card_sigma, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
  have hAcard : A.card ≤ (d + 2) * (1 + (flagged P rb w).card) := by
    have hroots := card_exc_roots_le P hrb hw
    calc A.card
        ≤ 1 + ((flagged P rb w).image (pivAt P w) ∪
            (SCForest.exX P (SCGreen.barePath P w) \ ordRoots P w)).card :=
          (card_insert_le _ _).trans (by omega)
      _ ≤ 1 + (((flagged P rb w).image (pivAt P w)).card +
            (SCForest.exX P (SCGreen.barePath P w) \ ordRoots P w).card) :=
          Nat.add_le_add_left (card_union_le _ _) _
      _ ≤ 1 + ((flagged P rb w).card + (d + 1) * (1 + (flagged P rb w).card)) :=
          Nat.add_le_add_left (Nat.add_le_add card_image_le hroots) _
      _ = (d + 2) * (1 + (flagged P rb w).card) := by ring
  have hE2 := card_slots_targeting_le P hw A hAS
  have hcardE : E.card = ∑ k : Fin t, (excSlots P w k).card := card_sigma _ _
  calc ∑ k : Fin t, (excSlots P w k).card
      = E.card := hcardE.symm
    _ ≤ (E.filter (fun ks => ks.1 ∈ flagged P rb w)).card +
          (E.filter (fun ks => ∃ u ∈ A, slotAt P w ks.1 ks.2 = some u)).card :=
        (card_le_card hcover).trans (card_union_le _ _)
    _ ≤ d * (flagged P rb w).card + (d + 1) * A.card := Nat.add_le_add hE1 hE2
    _ ≤ d * (1 + (flagged P rb w).card) + (d + 1) * ((d + 2) * (1 + (flagged P rb w).card)) :=
        Nat.add_le_add (Nat.mul_le_mul_left d (Nat.le_add_left _ _)) (Nat.mul_le_mul_left _ hAcard)
    _ = (d + (d + 1) * (d + 2)) * (1 + (flagged P rb w).card) := by ring

/-! ## §5. Part 2: bounding non-separated ordinary roots (`ordRoots \ ordSep`) -/

/-- An exterior simple path of length `1..3` between two roots whose pivots satisfy `k₂ ≤ k₁`
triggers `bareClose 5` at `k₁` (`proof/interpolation.md:103`). -/
private lemma flagged_of_short_extPath {rb : ℕ} (hrb : 4 ≤ rb) {t : ℕ} {w : Word d t}
    (hw : P.live w) {a b : V} (q : (SCForest.exH P (SCGreen.barePath P w)).Walk a b)
    (hq_nd : q.support.Nodup) (hq_pos : 1 ≤ q.length) (hq_le : q.length ≤ 3)
    {k₁ k₂ : Fin t} (hk : k₂ ≤ k₁)
    (ha : P.GS.Adj (pivAt P w k₁) a) (hb : P.GS.Adj (pivAt P w k₂) b) :
    k₁ ∈ flagged P rb w := by
  classical
  obtain ⟨bs, hbs, _, _, _, _, _⟩ := bareRun_inv_of_live P hw
  obtain ⟨bs₁, hb₁, hcv₁, hvS₁, hroot₁, hpadj₁, hpvis₁⟩ :=
    bareRun_inv_of_live P (live_stepHist P hw k₁)
  have hb₁' : bareAt P w k₁ = some bs₁ := hb₁
  have hcur₁ : bs₁.cur = pivAt P w k₁ := by unfold pivAt; rw [hb₁']
  have hpath : (SCGreen.barePath P w).toFinset = bs.visited := barePath_toFinset_eq P hbs
  have hsub₁ : bs₁.visited ⊆ bs.visited := bareAt_visited_sub P hbs hb₁'
  have hq_mem : ∀ x ∈ q.support, x ∈ P.S ∧ x ∉ bs.visited := fun x hx => by
    have := extG_walk_support_mem P q hq_pos x hx
    exact ⟨this.1, hpath ▸ this.2⟩
  set qG : P.G.Walk (pivAt P w k₁) b := .cons ha.1 (q.map (extGToG P _))
  have hsupp : qG.support = pivAt P w k₁ :: q.support := by
    simp [qG, SimpleGraph.Walk.support_map, extGToG]
  have hnd : qG.support.Nodup := by
    rw [hsupp, List.nodup_cons]
    refine ⟨fun hmem => (hq_mem _ hmem).2 (hsub₁ (hcur₁ ▸ hcv₁)), hq_nd⟩
  have htail : ∀ x ∈ qG.support.tail, x ∈ P.S ∧ x ∉ bs₁.visited := by
    intro x hx
    rw [hsupp, List.tail_cons] at hx
    exact ⟨(hq_mem x hx).1, fun h => (hq_mem x hx).2 (hsub₁ h)⟩
  have hlen : qG.length = q.length + 1 :=
    congrArg (· + 1) (SimpleGraph.Walk.length_map (extGToG P _) q)
  have hvk₂_vis : pivAt P w k₂ ∈ bs₁.visited := pivAt_mem_bareAt_visited P hbs hk hb₁'
  have hfail : P.bareClose (qG.length + 1) (stepHist t w (Fin.rev k₁)).2 :=
    bareFail_from_walk P qG (stepHist t w (Fin.rev k₁)).2 bs₁ (pivAt P w k₂)
      hb₁ hcur₁ hcv₁ hroot₁ hpadj₁ hpvis₁ hnd htail (hvS₁ hvk₂_vis) hvk₂_vis hb.1.symm
      (by omega) (by omega)
  exact mem_filter.2 ⟨mem_univ _, bareClose_mono P (by omega) hfail⟩

/-- Non-separated ordinary roots (`ordRoots \ ordSep`) are bounded by
`(d + 2) ^ 4 * (1 + #flagged)`. -/
private lemma card_ordRoots_sdiff_ordSep_le {rb : ℕ} (hrb : 4 ≤ rb) {t : ℕ} {w : Word d t}
    (hw : P.live w) :
    (ordRoots P w \ ordSep P w).card ≤ (d + 2) ^ 4 * (1 + (flagged P rb w).card) := by
  classical
  obtain ⟨bs, hbs, _, _, _, _, _⟩ := bareRun_inv_of_live P hw
  obtain ⟨hvis, _, _⟩ := visited_pivAt_facts P hbs
  have hpath : (SCGreen.barePath P w).toFinset = bs.visited := barePath_toFinset_eq P hbs
  have hsub : ordRoots P w \ ordSep P w ⊆
      gsBall P (termV P w) 4 ∪
        (flagged P rb w).biUnion (fun k => gsBall P (pivAt P w k) 4) := by
    intro i hi
    obtain ⟨hiOrd, hiNotSep⟩ := mem_sdiff.1 hi
    have hiX : i ∈ SCForest.exX P (SCGreen.barePath P w) := (mem_filter.1 hiOrd).1
    have hnotTerm : ¬ P.GS.Adj (termV P w) i := (mem_filter.1 hiOrd).2.2
    obtain ⟨vi, hvi, hvi_adj⟩ := (mem_filter.1 hiX).2.2
    have hki : ∃ k_i : Fin t, P.GS.Adj (pivAt P w k_i) i := by
      rw [hpath, hvis, mem_insert] at hvi
      rcases hvi with rfl | hvk
      · exact absurd hvi_adj hnotTerm
      · obtain ⟨k, _, rfl⟩ := mem_image.1 hvk
        exact ⟨k, hvi_adj⟩
    obtain ⟨k_i, hki_adj⟩ := hki
    have hnotInSep : i ∉ SCClkHard.sepRoots P (SCGreen.barePath P w) :=
      fun hs => hiNotSep (mem_inter.2 ⟨hiOrd, hs⟩)
    rw [SCClkHard.mem_sepRoots] at hnotInSep
    push Not at hnotInSep
    obtain ⟨j, hjX, hji, p, hp_le⟩ := hnotInSep hiX
    set p₀ := p.bypass
    have hp₀_nd : p₀.support.Nodup := p.bypass_isPath.support_nodup
    have hp₀_le : p₀.length ≤ 3 := p.length_bypass_le_length.trans hp_le
    have hp₀_pos : 1 ≤ p₀.length := by
      by_contra h0
      have hlen0 : p₀.length = 0 := by omega
      exact hji (SimpleGraph.Walk.eq_of_length_eq_zero hlen0).symm
    obtain ⟨vj, hvj, hvj_adj⟩ := (mem_filter.1 hjX).2.2
    rw [hpath, hvis, mem_insert] at hvj
    rcases hvj with rfl | hvjm
    · -- `j` is adjacent to `termV`: `i` is within `P.GS`-distance `4` of `termV`.
      let hwalk : P.GS.Walk (termV P w) i :=
        .cons hvj_adj (p₀.reverse.map (extGToGS P _))
      have hlen : hwalk.length ≤ 4 :=
        Nat.succ_le_succ
          ((le_of_eq ((SimpleGraph.Walk.length_map (extGToGS P _) p₀.reverse).trans
            (SimpleGraph.Walk.length_reverse p₀))).trans hp₀_le)
      exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, hwalk, hlen⟩)
    · obtain ⟨m, _, rfl⟩ := mem_image.1 hvjm
      rcases le_total m k_i with hmk | hkm
      · have hfl := flagged_of_short_extPath P hrb hw p₀ hp₀_nd hp₀_pos hp₀_le hmk hki_adj hvj_adj
        have hball : i ∈ gsBall P (pivAt P w k_i) 4 :=
          mem_filter.2 ⟨mem_univ _, .cons hki_adj .nil, by simp⟩
        exact mem_union_right _ (mem_biUnion.2 ⟨k_i, hfl, hball⟩)
      · have hp₁_nd : p₀.reverse.support.Nodup := by
          rw [SimpleGraph.Walk.support_reverse]
          exact List.nodup_reverse.2 hp₀_nd
        have hp₁_pos : 1 ≤ p₀.reverse.length := by rw [SimpleGraph.Walk.length_reverse]; exact hp₀_pos
        have hp₁_le : p₀.reverse.length ≤ 3 := by rw [SimpleGraph.Walk.length_reverse]; exact hp₀_le
        have hfl := flagged_of_short_extPath P hrb hw p₀.reverse hp₁_nd hp₁_pos hp₁_le hkm
          hvj_adj hki_adj
        let hwalk : P.GS.Walk (pivAt P w m) i :=
          .cons hvj_adj (p₀.reverse.map (extGToGS P _))
        have hlen : hwalk.length ≤ 4 :=
          Nat.succ_le_succ
            ((le_of_eq ((SimpleGraph.Walk.length_map (extGToGS P _) p₀.reverse).trans
              (SimpleGraph.Walk.length_reverse p₀))).trans hp₀_le)
        have hball : i ∈ gsBall P (pivAt P w m) 4 := mem_filter.2 ⟨mem_univ _, hwalk, hlen⟩
        exact mem_union_right _ (mem_biUnion.2 ⟨m, hfl, hball⟩)
  calc (ordRoots P w \ ordSep P w).card
      ≤ (gsBall P (termV P w) 4).card +
          ((flagged P rb w).biUnion (fun k => gsBall P (pivAt P w k) 4)).card :=
        (card_le_card hsub).trans (card_union_le _ _)
    _ ≤ (d + 2) ^ 4 + ∑ k ∈ flagged P rb w, (gsBall P (pivAt P w k) 4).card :=
        Nat.add_le_add (card_gsBall_le P _ 4) card_biUnion_le
    _ ≤ (d + 2) ^ 4 + ∑ _k ∈ flagged P rb w, (d + 2) ^ 4 :=
        Nat.add_le_add_left (sum_le_sum fun k _ => card_gsBall_le P _ 4) _
    _ = (d + 2) ^ 4 * (1 + (flagged P rb w).card) := by rw [sum_const, smul_eq_mul]; ring

end fintype

end helpers

variable {d : ℕ} (hd : 2 ≤ d)
include hd

/-- **[EXC-COUNT]** (`SCInterpNodes.lean:45`, `proof/interpolation.md:91,103`). -/
theorem exc_count_proof : ExcCountStmt d := by
  refine ⟨4, (((d + 2 : ℕ) ^ 4 : ℕ) : ℝ), Nat.cast_nonneg _, ?_⟩
  intro V _ _ P Dp hDp rb hrb t w hw
  have hfl : ((flagged P rb w).card : ℝ) ≤ P.dampCharge Dp rb t w :=
    card_flagged_le_dampCharge P Dp hDp rb w hw
  have h1fl : (1 : ℝ) + (flagged P rb w).card ≤ 1 + P.dampCharge Dp rb t w := by linarith
  have hrb1 : 1 ≤ rb := by omega
  have hconst_le : d + (d + 1) * (d + 2) + (d + 1) ≤ (d + 2) ^ 4 := by
    have h1 : d + (d + 1) * (d + 2) + (d + 1) ≤ 2 * (d + 2) ^ 2 := by nlinarith
    have h2 : 2 ≤ (d + 2) ^ 2 := by nlinarith
    have h3 : 2 * (d + 2) ^ 2 ≤ (d + 2) ^ 4 := by
      calc 2 * (d + 2) ^ 2 ≤ (d + 2) ^ 2 * (d + 2) ^ 2 := Nat.mul_le_mul_right _ h2
        _ = (d + 2) ^ 4 := by ring
    exact h1.trans h3
  have hC0 : (0 : ℝ) ≤ (((d + 2 : ℕ) ^ 4 : ℕ) : ℝ) := Nat.cast_nonneg _
  constructor
  · have hnExc : nExc P w ≤ (d + 2) ^ 4 * (1 + (flagged P rb w).card) := by
      unfold nExc
      calc (∑ k : Fin t, (excSlots P w k).card) +
              (SCForest.exX P (SCGreen.barePath P w) \ ordRoots P w).card
          ≤ (d + (d + 1) * (d + 2)) * (1 + (flagged P rb w).card) +
              (d + 1) * (1 + (flagged P rb w).card) :=
            Nat.add_le_add (sum_excSlots_le P hrb1 hw) (card_exc_roots_le P hrb1 hw)
        _ = (d + (d + 1) * (d + 2) + (d + 1)) * (1 + (flagged P rb w).card) := by ring
        _ ≤ (d + 2) ^ 4 * (1 + (flagged P rb w).card) := Nat.mul_le_mul_right _ hconst_le
    calc (nExc P w : ℝ)
        ≤ ((((d + 2) ^ 4 * (1 + (flagged P rb w).card) : ℕ)) : ℝ) := by exact_mod_cast hnExc
      _ = (((d + 2 : ℕ) ^ 4 : ℕ) : ℝ) * (1 + (flagged P rb w).card) := by push_cast; ring
      _ ≤ (((d + 2 : ℕ) ^ 4 : ℕ) : ℝ) * (1 + P.dampCharge Dp rb t w) :=
          mul_le_mul_of_nonneg_left h1fl hC0
  · have hsep : (ordRoots P w \ ordSep P w).card ≤ (d + 2) ^ 4 * (1 + (flagged P rb w).card) :=
      card_ordRoots_sdiff_ordSep_le P hrb hw
    calc ((ordRoots P w \ ordSep P w).card : ℝ)
        ≤ ((((d + 2) ^ 4 * (1 + (flagged P rb w).card) : ℕ)) : ℝ) := by exact_mod_cast hsep
      _ = (((d + 2 : ℕ) ^ 4 : ℕ) : ℝ) * (1 + (flagged P rb w).card) := by push_cast; ring
      _ ≤ (((d + 2 : ℕ) ^ 4 : ℕ) : ℝ) * (1 + P.dampCharge Dp rb t w) :=
          mul_le_mul_of_nonneg_left h1fl hC0

end N
end SCInterp
end CritFPTAS
