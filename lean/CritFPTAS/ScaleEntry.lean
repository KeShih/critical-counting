import CritFPTAS.ScaleLemma1
import CritFPTAS.ScaleLocal

/-!
# HYP-M, part 3½: the first-entry / forced-inward-route coupling (scale.md §§3–4)

Sources: `proof/scale.md` lines 71–83 (§3) and 99–118 (§4), `paper/parts/balance.tex`
Lemma `lem:entry`. Design: `formalization/reports/HYPM-design.md`, "Round 5 changes".

This file holds the geometric layer shared by `entry_sum`, `eh_sum` (`ScaleAbsorb`) and
`scale_lemma2` (`ScaleLemma2`).

* **The launch ball.** At a far row (`FullR Nf`) with state `st` the forward exploration to depth
  `n = ⌊Nf/3⌋` is a regular tree (`far_regular_ball`); `Xat st q x` says that the slot path `q`
  ends at `x`. For a selected slot `j₀`, `inner st j₀ k` is the union of the depth-`k` trees of the
  other roots (`markedSet st k j₀ = inner st j₀ k`, `en_markedSet_eq`). The key static fact is
  `en_nbr_inner`: a vertex of `S` other than the launch vertex that is adjacent to a vertex of
  `inner k` lies in `inner (k+1)` (the trees are induced and only the outer layer touches the
  outside).
* **Before the first entry** (`Pre`): the walk is outside `inner B`, the launch vertex is gone, and
  every vertex of `inner (B-1)` and the launch vertex is either still present or was erased at the
  launch (`eraseTime = t`). Moves from outside `inner B` cannot touch `inner (B-1)`.
* **The forced inward route** (`Fwd`, `en_forced`): from a first entry, walking inward slot by slot
  (each slot ordered first) reaches a failure whose target was erased at the launch, within
  `B + 1` moves, with probability (weighted by any `g ≥ gmin` on live moves) at least
  `(gmin/(d!d))^{B+1}`.
* **Summation** (`en_hit_le_fail`, `en_remSum_le_pairMax`): first-entry values are bounded by
  labelled-failure values; a failure has a unique label, so the labelled-failure values of all
  launches sum to at most the two-endpoint supremum of the weight products.

The definitions `eraseTime`, `markedSet`, `hitProb`, `entryProb` were moved here from
`ScaleAbsorb` (unchanged).
-/

namespace CritFPTAS

open Finset DeletionTree

namespace DirectedProblem

variable {V : Type*} [DecidableEq V] {d : ℕ} (P : DirectedProblem V d)

/-! ## Definitions moved from `ScaleAbsorb` -/

open Classical in
/-- The departure time at which `u` left the residual set along the history (`none` if `u` never
left it). -/
noncomputable def eraseTime : ∀ {t : ℕ}, Word d t → V → Option ℕ
  | 0, _, _ => none
  | t + 1, w, u =>
    if (∃ st, P.run (Fin.tail w) = some st ∧ u ∈ st.R) ∧ (∃ st', P.run w = some st' ∧ u ∉ st'.R)
    then some t else eraseTime (Fin.tail w) u

theorem ab_eraseTime_lt : ∀ {t : ℕ} (w : Word d t) (u : V) (s : ℕ), P.eraseTime w u = some s → s < t
  | 0, _, _, _, h => by simp [eraseTime] at h
  | t + 1, w, u, s, h => by
    simp only [eraseTime] at h
    split_ifs at h
    · simp at h; omega
    · exact Nat.lt_succ_of_lt (ab_eraseTime_lt (Fin.tail w) u s h)

/-- The marked set at a launch from state `st` selecting slot `j₀`: the depth-`B` forward trees
rooted at the other targets, explored in the residual graph before the launch with the current
vertex removed (roots included even if the launch is about to erase them). -/
def markedSet (st : WalkState V) (B : ℕ) (j₀ : Fin d) : Set V :=
  {x | ∃ j : Fin d, j ≠ j₀ ∧ ∃ p : List (Fin d), p.length ≤ B ∧
    P.seen (st.R.erase st.cur) st.cur st.pred (j :: p) = .present x}

open Classical in
/-- Probability that the live walk from `w` enters the set `Mk` (current vertex in `Mk`, counting
the current row) within the next `k` rows. -/
noncomputable def hitProb (Mk : Set V) : ℕ → ∀ t : ℕ, Word d t → ℝ
  | 0, _, _ => 0
  | k + 1, t, w =>
    match P.run w with
    | none => 0
    | some st => if st.cur ∈ Mk then 1 else avgL (fun ℓ => hitProb Mk k (t + 1) (ext w ℓ))

/-- `P` of scale.md line 74: the conditional probability at a launch of a first live entry into the
marked trees, including the random launch letter. -/
noncomputable def entryProb (B : ℕ) : Fn d := fun t w =>
  match P.run w with
  | none => 0
  | some st => avgL (fun ℓ => P.hitProb (P.markedSet st B (ℓ.1 ℓ.2)) P.S.card (t + 1) (ext w ℓ))

/-! ## `eraseTime` along extensions -/

open Classical in
theorem en_eraseTime_ext {t : ℕ} (w : Word d t) (ℓ : Letter d) (u : V) :
    P.eraseTime (ext w ℓ) u =
      if (∃ st, P.run w = some st ∧ u ∈ st.R) ∧ (∃ st', P.run (ext w ℓ) = some st' ∧ u ∉ st'.R)
      then some t else P.eraseTime w u := by
  conv_lhs => rw [eraseTime]
  simp only [s1_ext_tail]

/-- A vertex already outside the residual set keeps its erase time. -/
theorem en_eraseTime_out {t : ℕ} (w : Word d t) (ℓ : Letter d) (st : WalkState V)
    (hst : P.run w = some st) (u : V) (hu : u ∉ st.R) :
    P.eraseTime (ext w ℓ) u = P.eraseTime w u := by
  rw [en_eraseTime_ext, if_neg]
  rintro ⟨⟨st₀, h₀, hu₀⟩, -⟩
  rw [hst] at h₀; cases h₀; exact hu hu₀

/-- A vertex removed by the move from `w` has erase time `t`. -/
theorem en_eraseTime_now {t : ℕ} (w : Word d t) (ℓ : Letter d) (st st' : WalkState V)
    (hst : P.run w = some st) (hst' : P.run (ext w ℓ) = some st') (u : V) (hu : u ∈ st.R)
    (hu' : u ∉ st'.R) : P.eraseTime (ext w ℓ) u = some t := by
  rw [en_eraseTime_ext, if_pos ⟨⟨st, hst, hu⟩, ⟨st', hst', hu'⟩⟩]

/-- A vertex still present after the move keeps its erase time. -/
theorem en_eraseTime_stay {t : ℕ} (w : Word d t) (ℓ : Letter d) (st' : WalkState V)
    (hst' : P.run (ext w ℓ) = some st') (u : V) (hu' : u ∈ st'.R) :
    P.eraseTime (ext w ℓ) u = P.eraseTime w u := by
  rw [en_eraseTime_ext, if_neg]
  rintro ⟨-, ⟨st₁, h₁, hu₁⟩⟩
  rw [hst'] at h₁; cases h₁; exact hu₁ hu'

open Classical in
/-- Erase time after a live move. -/
theorem en_eraseTime_live {t : ℕ} (w : Word d t) (ℓ : Letter d) (st st' : WalkState V)
    (hst : P.run w = some st) (hst' : P.run (ext w ℓ) = some st') (u : V) :
    P.eraseTime (ext w ℓ) u = if u ∈ st.R ∧ u ∉ st'.R then some t else P.eraseTime w u := by
  rw [en_eraseTime_ext]
  have e : ((∃ s, P.run w = some s ∧ u ∈ s.R) ∧ (∃ s', P.run (ext w ℓ) = some s' ∧ u ∉ s'.R)) ↔
      (u ∈ st.R ∧ u ∉ st'.R) := by
    rw [hst, hst']; simp
  simp only [e]

/-! ## The launch ball -/

/-- The slot path `q` from the launch state `st` ends at the present vertex `x`. -/
def Xat (st : WalkState V) (q : List (Fin d)) (x : V) : Prop :=
  P.seen st.R st.cur st.pred q = .present x

/-- The regular ball of radius `n` around a launch state (`far_regular_ball`), plus the residual
facts used below. -/
structure Ball (st : WalkState V) (n : ℕ) : Prop where
  pres : ∀ p : List (Fin d), p.length ≤ n → ∃ x ∈ st.R, P.Xat st p x
  inj : ∀ p p' : List (Fin d), p.length ≤ n → p'.length ≤ n → ∀ x : V,
    P.Xat st p x → P.Xat st p' x → p = p'
  sub : st.R ⊆ P.S
  cur_mem : st.cur ∈ st.R

theorem en_ball (hd : 2 ≤ d) (Nf : ℕ) {t : ℕ} (w : Word d t) (st : WalkState V)
    (hst : P.run w = some st) (hfar : (P.toTree hd).FullR Nf w) : P.Ball st (Nf / 3) := by
  obtain ⟨h1, h2⟩ := P.far_regular_ball hd Nf w st hst hfar
  have I := P.run_inv w st hst
  exact ⟨h1, h2, I.sub, I.cur_mem⟩

theorem en_Xat_nil (st : WalkState V) (x : V) : P.Xat st [] x ↔ x = st.cur := by
  simp only [Xat, seen, Seen.present.injEq]
  exact eq_comm

theorem en_Xat_seenSt (st : WalkState V) (q : List (Fin d)) (x : V) :
    P.Xat st q x ↔ ∃ y, P.seenSt st.R st.cur st.pred q = some (x, y) :=
  P.loc_seen_present_iff _ _ _ _ _

theorem en_Xat_mem (st : WalkState V) {q : List (Fin d)} {x : V} (hq : q ≠ []) (h : P.Xat st q x) :
    x ∈ st.R := by
  obtain ⟨y, hy⟩ := (P.en_Xat_seenSt st q x).1 h
  exact (P.loc_seenSt_mem _ _ _ _ _ _ hy hq).1

theorem en_Xat_mem' {st : WalkState V} {n : ℕ} (hb : P.Ball st n) {q : List (Fin d)} {x : V}
    (h : P.Xat st q x) : x ∈ st.R := by
  by_cases hq : q = []
  · subst hq; rw [P.en_Xat_nil] at h; subst h; exact hb.cur_mem
  · exact P.en_Xat_mem st hq h

theorem en_Xat_unique (st : WalkState V) {q : List (Fin d)} {x y : V} (hx : P.Xat st q x)
    (hy : P.Xat st q y) : x = y := by
  unfold Xat at hx hy; rw [hx] at hy; exact Seen.present.inj hy

/-- The last step of a present path: its parent end and the slot leading to it. -/
theorem en_Xat_last (st : WalkState V) {q : List (Fin d)} {x : V} (hq : q ≠ [])
    (h : P.Xat st q x) : ∃ z pz y, P.seenSt st.R st.cur st.pred q.dropLast = some (z, pz) ∧
      P.slots z pz (q.getLast hq) = some x ∧ x ∈ st.R ∧
      P.seenSt st.R st.cur st.pred q = some (x, y) ∧ y = some z := by
  obtain ⟨y, hy⟩ := (P.en_Xat_seenSt st q x).1 h
  have hdec : q = q.dropLast ++ [q.getLast hq] := (List.dropLast_append_getLast hq).symm
  have hy' := hy
  rw [hdec] at hy'
  obtain ⟨z, pz, hz, hs, hxR, hyz⟩ := P.loc_seenSt_last hy'
  exact ⟨z, pz, y, hz, hs, hxR, hy, hyz⟩

/-- **Neighbourhood in the ball.** A vertex of `S` adjacent to the end `x` of a nonempty path `q`
(`|q| + 1 ≤ n`) is the end of `q.dropLast` or of a one-step extension of `q`. -/
theorem en_nbr {st : WalkState V} {n : ℕ} (hb : P.Ball st n) {q : List (Fin d)} (hq : q ≠ [])
    (hqn : q.length + 1 ≤ n) {x a : V} (hx : P.Xat st q x) (ha : a ∈ P.S) (hadj : P.G.Adj x a) :
    P.Xat st q.dropLast a ∨ ∃ i : Fin d, P.Xat st (q ++ [i]) a := by
  obtain ⟨z, pz, y, hz, hs, hxR, hy, rfl⟩ := P.en_Xat_last st hq hx
  by_cases haz : a = z
  · subst haz; left; exact (P.en_Xat_seenSt st _ _).2 ⟨pz, hz⟩
  · right
    have hzx : P.G.Adj x z := (P.slot_adj z pz _ x hs).1.symm
    obtain ⟨i, hi⟩ := P.slot_cover x (some z) a ha hadj
      (fun h => haz (Option.some.inj h).symm) (fun h => by cases h)
      (fun x' hx' => by cases hx'; exact hzx)
    refine ⟨i, ?_⟩
    obtain ⟨x', -, hx'⟩ := hb.pres (q ++ [i]) (by simp; omega)
    unfold Xat at hx' ⊢
    rw [P.loc_seen_append, hy] at hx' ⊢
    simp only [nextSeen, hi] at hx' ⊢
    by_cases haR : a ∈ st.R
    · simp [haR]
    · simp [haR] at hx'

/-- The union of the depth-`k` forward trees of the roots other than `j₀`. -/
def inner (st : WalkState V) (j₀ : Fin d) (k : ℕ) : Set V :=
  {x | ∃ j : Fin d, j ≠ j₀ ∧ ∃ p : List (Fin d), p.length ≤ k ∧ P.Xat st (j :: p) x}

theorem en_inner_mono (st : WalkState V) (j₀ : Fin d) {k k' : ℕ} (h : k ≤ k') :
    P.inner st j₀ k ⊆ P.inner st j₀ k' := by
  rintro x ⟨j, hj, p, hp, hx⟩
  exact ⟨j, hj, p, by omega, hx⟩

/-- **The trees are induced.** A vertex of `S`, other than the launch vertex, adjacent to a vertex
of `inner k` lies in `inner (k+1)` (`k + 2 ≤ n`). -/
theorem en_nbr_inner {st : WalkState V} {n : ℕ} (hb : P.Ball st n) (j₀ : Fin d) {k : ℕ}
    (hk : k + 2 ≤ n) {a b : V} (hbI : b ∈ P.inner st j₀ k) (ha : a ∈ P.S) (hav : a ≠ st.cur)
    (hadj : P.G.Adj a b) : a ∈ P.inner st j₀ (k + 1) := by
  obtain ⟨j, hj, p, hp, hx⟩ := hbI
  rcases P.en_nbr hb (List.cons_ne_nil j p) (by simp; omega) hx ha hadj.symm with h | ⟨i, h⟩
  · by_cases hp0 : p = []
    · subst hp0
      simp only [List.dropLast_singleton] at h
      exact absurd ((P.en_Xat_nil st a).1 h) hav
    · rw [List.dropLast_cons_of_ne_nil hp0] at h
      exact ⟨j, hj, p.dropLast, by simp; omega, h⟩
  · exact ⟨j, hj, p ++ [i], by simp; omega, by simpa using h⟩

/-- On nonempty paths of length `≤ n` the exploration with the launch vertex removed is the same. -/
theorem en_seenSt_erase {st : WalkState V} {n : ℕ} (hb : P.Ball st n) :
    ∀ (m : ℕ) (q : List (Fin d)), q.length = m → m ≤ n →
      P.seenSt (st.R.erase st.cur) st.cur st.pred q = P.seenSt st.R st.cur st.pred q
  | 0, q, hq, _ => by
    rw [List.length_eq_zero_iff.1 hq]; rfl
  | m + 1, q, hq, hm => by
    have hq0 : q ≠ [] := by rintro rfl; simp at hq
    have hdec : q = q.dropLast ++ [q.getLast hq0] := (List.dropLast_append_getLast hq0).symm
    have hl : q.dropLast.length = m := by simp [hq]
    have ih := en_seenSt_erase hb m q.dropLast hl (by omega)
    rw [hdec, P.loc_seenSt_append, P.loc_seenSt_append, ih]
    cases h1 : P.seenSt st.R st.cur st.pred q.dropLast with
    | none => rfl
    | some xy =>
      obtain ⟨x₁, y₁⟩ := xy
      simp only [Option.bind_some]
      cases hs : P.slots x₁ y₁ (q.getLast hq0) with
      | none => rfl
      | some u =>
        simp only
        by_cases hu : u ∈ st.R
        · have hXq : P.Xat st q u := by
            rw [P.en_Xat_seenSt, hdec, P.loc_seenSt_append, h1]
            simp [hs, hu]
          have hne : u ≠ st.cur := by
            intro he
            have := hb.inj q [] (by omega) (by simp) u hXq ((P.en_Xat_nil st u).2 he)
            exact hq0 this
          simp [hu, hne]
        · simp [hu]

/-- The marked set is `inner B` (`B + 1 ≤ n`). -/
theorem en_markedSet_eq {st : WalkState V} {n : ℕ} (hb : P.Ball st n) (j₀ : Fin d) {B : ℕ}
    (hB : B + 1 ≤ n) : P.markedSet st B j₀ = P.inner st j₀ B := by
  ext x
  simp only [markedSet, inner, Set.mem_ofPred_eq]
  refine exists_congr fun j => and_congr Iff.rfl (exists_congr fun p => and_congr_right fun hp => ?_)
  rw [P.loc_seen_present_iff, P.en_seenSt_erase hb _ (j :: p) rfl (by simp; omega),
    ← P.loc_seen_present_iff]
  rfl


/-! ## Weighted labelled failures and first entries -/

/-- The move from the live history `w` with letter `ℓ` fails, and its target was erased at
departure `s` (the failure is *labelled* by `s`). -/
def FailLab {t : ℕ} (w : Word d t) (ℓ : Letter d) (s : ℕ) : Prop :=
  ¬ P.live (ext w ℓ) ∧ ∃ (st : WalkState V) (u : V), P.run w = some st ∧
    P.slots st.cur st.pred (ℓ.1 ℓ.2) = some u ∧ P.eraseTime w u = some s

theorem en_failLab_unique {t : ℕ} (w : Word d t) (ℓ : Letter d) {s s' : ℕ} (h : P.FailLab w ℓ s)
    (h' : P.FailLab w ℓ s') : s = s' := by
  obtain ⟨-, st, u, hr, hs, he⟩ := h
  obtain ⟨-, st', u', hr', hs', he'⟩ := h'
  rw [hr] at hr'; cases hr'
  rw [hs] at hs'; cases hs'
  rw [he] at he'; exact Option.some.inj he'

theorem en_failLab_lt {t : ℕ} (w : Word d t) (ℓ : Letter d) {s : ℕ} (h : P.FailLab w ℓ s) : s < t := by
  obtain ⟨-, st, u, -, -, he⟩ := h
  exact P.ab_eraseTime_lt w u s he

open Classical in
/-- `g`-weighted probability, within `k` moves, of a failure labelled `s` (the failing move itself
has weight one). -/
noncomputable def failW (g : Factor d) (s : ℕ) : ℕ → ∀ t : ℕ, Word d t → ℝ
  | 0, _, _ => 0
  | k + 1, t, w =>
    if P.live w then
      avgL (fun ℓ => if P.live (ext w ℓ) then g t w ℓ * failW g s k (t + 1) (ext w ℓ)
        else if P.FailLab w ℓ s then 1 else 0)
    else 0

open Classical in
/-- `g`-weighted probability of entering `Mk` within `k` rows (current row included). -/
noncomputable def hitW (g : Factor d) (Mk : Set V) : ℕ → ∀ t : ℕ, Word d t → ℝ
  | 0, _, _ => 0
  | k + 1, t, w =>
    match P.run w with
    | none => 0
    | some st => if st.cur ∈ Mk then 1 else avgL (fun ℓ => g t w ℓ * hitW g Mk k (t + 1) (ext w ℓ))

open Classical in
/-- Path functional of a labelled failure: if the history failed at a move from `P_τ` with label
`s`, the product `∏_{s+1 ≤ j < τ} g`; zero otherwise (frozen after the failure). -/
noncomputable def gPath (g : Factor d) (s : ℕ) : Fn d
  | 0, _ => 0
  | t + 1, w =>
    if P.live (Fin.tail w) then
      (if P.FailLab (Fin.tail w) (w 0) s then stepProd g t (Fin.tail w) (s + 1) else 0)
    else gPath g s t (Fin.tail w)

/-- The labelled-failure value of the launch at the current row: `E_ℓ failW(child)`. -/
noncomputable def yW (g : Factor d) : Fn d := fun t w =>
  avgL (fun ℓ => P.failW g t P.S.card (t + 1) (ext w ℓ))

theorem en_live_iff {t : ℕ} (w : Word d t) : P.live w ↔ ∃ st, P.run w = some st := by
  unfold live; exact Option.isSome_iff_exists

theorem en_run_none {t : ℕ} (w : Word d t) (h : ¬ P.live w) : P.run w = none := by
  cases hr : P.run w with
  | none => rfl
  | some st => exact absurd ((P.en_live_iff w).2 ⟨st, hr⟩) h

theorem en_not_live_of_le {t : ℕ} (w : Word d t) (h : P.S.card ≤ t) : ¬ P.live w := by
  intro hw
  obtain ⟨st, hst⟩ := (P.en_live_iff w).1 hw
  have I := P.run_inv w st hst
  have := Finset.card_pos.2 ⟨_, I.cur_mem⟩
  have := I.card
  omega

open Classical in
theorem en_failW_succ (g : Factor d) (s k t : ℕ) (w : Word d t) :
    P.failW g s (k + 1) t w = if P.live w then
      avgL (fun ℓ => if P.live (ext w ℓ) then g t w ℓ * P.failW g s k (t + 1) (ext w ℓ)
        else if P.FailLab w ℓ s then 1 else 0)
    else 0 := rfl

open Classical in
theorem en_gPath_succ (g : Factor d) (s : ℕ) {t : ℕ} (w : Word d t) (ℓ : Letter d) :
    P.gPath g s (t + 1) (ext w ℓ) = if P.live w then
      (if P.FailLab w ℓ s then stepProd g t w (s + 1) else 0) else P.gPath g s t w := by
  simp only [gPath, ext, Fin.tail_cons, Fin.cons_zero]

theorem en_failW_dead (g : Factor d) (s : ℕ) : ∀ (k t : ℕ) (w : Word d t), ¬ P.live w →
    P.failW g s k t w = 0
  | 0, _, _, _ => rfl
  | k + 1, t, w, h => by rw [en_failW_succ, if_neg h]

theorem en_failW_nonneg {g : Factor d} (hg : ∀ t w ℓ, 0 ≤ g t w ℓ) (s : ℕ) :
    ∀ (k t : ℕ) (w : Word d t), 0 ≤ P.failW g s k t w
  | 0, _, _ => le_rfl
  | k + 1, t, w => by
    classical
    rw [en_failW_succ]
    split_ifs
    · refine am_avgL_nonneg fun ℓ => ?_
      split_ifs
      · exact mul_nonneg (hg _ _ _) (en_failW_nonneg hg s k _ _)
      · exact zero_le_one
      · exact le_rfl
    · exact le_rfl

theorem en_failW_mono {g : Factor d} (hg : ∀ t w ℓ, 0 ≤ g t w ℓ) (s : ℕ) :
    ∀ (k t : ℕ) (w : Word d t), P.failW g s k t w ≤ P.failW g s (k + 1) t w
  | 0, t, w => P.en_failW_nonneg hg s 1 t w
  | k + 1, t, w => by
    classical
    rw [en_failW_succ, en_failW_succ]
    split_ifs with hw
    · refine am_avgL_mono fun ℓ => ?_
      split_ifs
      · exact mul_le_mul_of_nonneg_left (en_failW_mono hg s k _ _) (hg _ _ _)
      · exact le_rfl
      · exact le_rfl
    · exact le_rfl

theorem en_failW_mono' {g : Factor d} (hg : ∀ t w ℓ, 0 ≤ g t w ℓ) (s : ℕ) {k k' : ℕ} (hk : k ≤ k')
    (t : ℕ) (w : Word d t) : P.failW g s k t w ≤ P.failW g s k' t w := by
  induction hk with
  | refl => exact le_rfl
  | step _ ih => exact le_trans ih (P.en_failW_mono hg s _ t w)

/-- Fuel past `|S|` changes nothing. -/
theorem en_failW_fuel (g : Factor d) (s : ℕ) : ∀ (k t : ℕ) (w : Word d t), P.S.card ≤ t + k →
    P.failW g s (k + 1) t w = P.failW g s k t w
  | 0, t, w, h => by
    rw [en_failW_succ, if_neg (P.en_not_live_of_le w (by omega))]; rfl
  | k + 1, t, w, h => by
    classical
    rw [en_failW_succ, en_failW_succ]
    split_ifs with hw
    · congr 1; funext ℓ
      rw [en_failW_fuel g s k (t + 1) (ext w ℓ) (by omega)]
    · rfl

theorem en_failW_sat (g : Factor d) (s : ℕ) (j : ℕ) {t : ℕ} (w : Word d t) :
    P.failW g s (P.S.card + j) t w = P.failW g s P.S.card t w := by
  induction j with
  | zero => rfl
  | succ j ih => rw [← ih, ← add_assoc, P.en_failW_fuel g s _ t w (by omega)]

theorem en_gPath_nonneg {g : Factor d} (hg : ∀ t w ℓ, 0 ≤ g t w ℓ) (s : ℕ) :
    ∀ (t : ℕ) (w : Word d t), 0 ≤ P.gPath g s t w
  | 0, _ => le_rfl
  | t + 1, w => by
    classical
    simp only [gPath]
    split_ifs
    · exact s1_stepProd_nonneg hg _ _ _
    · exact le_rfl
    · exact en_gPath_nonneg hg s t _

theorem en_gPath_ext_dead (g : Factor d) (s : ℕ) {t : ℕ} (w : Word d t) (ℓ : Letter d)
    (hw : ¬ P.live w) : P.gPath g s (t + 1) (ext w ℓ) = P.gPath g s t w := by
  rw [en_gPath_succ, if_neg hw]

theorem en_condE_gPath_dead (hd : 2 ≤ d) (g : Factor d) (s : ℕ) :
    ∀ (m t : ℕ) (w : Word d t), ¬ P.live w → condE (P.gPath g s) m t w = P.gPath g s t w
  | 0, _, _, _ => rfl
  | m + 1, t, w, hw => by
    simp only [condE]
    have e : ∀ ℓ, condE (P.gPath g s) m (t + 1) (ext w ℓ) = P.gPath g s t w := fun ℓ => by
      rw [en_condE_gPath_dead hd g s m (t + 1) (ext w ℓ) (fun h => hw (P.live_of_ext w ℓ h)),
        P.en_gPath_ext_dead g s w ℓ hw]
    simp only [e, am_avgL_const hd]

theorem en_condE_nonneg {F : Fn d} (hF : ∀ t w, 0 ≤ F t w) : ∀ (k t : ℕ) (w : Word d t),
    0 ≤ condE F k t w
  | 0, t, w => hF t w
  | k + 1, _, _ => am_avgL_nonneg fun _ => en_condE_nonneg hF k _ _

/-- The labelled-failure value is dominated by the conditional expectation of the path
functional (multiplied by the product accumulated since the launch). -/
theorem en_failW_le_condE (hd : 2 ≤ d) {g : Factor d} (hg : ∀ t w ℓ, 0 ≤ g t w ℓ) (s : ℕ) :
    ∀ (k m : ℕ), k ≤ m → ∀ (t : ℕ) (w : Word d t), s + 1 ≤ t →
      stepProd g t w (s + 1) * P.failW g s k t w ≤ condE (P.gPath g s) m t w
  | 0, m, _, t, w, _ => by
    rw [show P.failW g s 0 t w = 0 from rfl, mul_zero]
    exact en_condE_nonneg (P.en_gPath_nonneg hg s) m t w
  | k + 1, m, hkm, t, w, hst => by
    classical
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    rw [en_failW_succ]
    simp only [condE]
    by_cases hw : P.live w
    · rw [if_pos hw, ← am_avgL_smul]
      refine am_avgL_mono fun ℓ => ?_
      by_cases hl : P.live (ext w ℓ)
      · rw [if_pos hl]
        have := en_failW_le_condE hd hg s k m' (by omega) (t + 1) (ext w ℓ) (by omega)
        rw [s1_stepProd_succ, if_pos (by omega)] at this
        calc stepProd g t w (s + 1) * (g t w ℓ * P.failW g s k (t + 1) (ext w ℓ))
            = stepProd g t w (s + 1) * g t w ℓ * P.failW g s k (t + 1) (ext w ℓ) := by ring
          _ ≤ _ := this
      · rw [if_neg hl, P.en_condE_gPath_dead hd g s m' (t + 1) (ext w ℓ) hl, en_gPath_succ,
          if_pos hw]
        split_ifs <;> simp
    · rw [if_neg hw, mul_zero]
      exact am_avgL_nonneg fun ℓ => en_condE_nonneg (P.en_gPath_nonneg hg s) m' _ _

theorem en_yW_le_condE (hd : 2 ≤ d) {g : Factor d} (hg : ∀ t w ℓ, 0 ≤ g t w ℓ) {s : ℕ}
    (w : Word d s) (m : ℕ) (hm : P.S.card + 1 ≤ m) :
    P.yW g s w ≤ condE (P.gPath g s) m s w := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  simp only [yW, condE]
  refine am_avgL_mono fun ℓ => ?_
  have := P.en_failW_le_condE hd hg s P.S.card m' (by omega) (s + 1) (ext w ℓ) le_rfl
  rwa [s1_stepProd_self, one_mul] at this

/-- **One label per history.** The labelled-failure functionals of all launches in `[t0, t0+k)`
sum to at most the two-endpoint supremum of the products. -/
theorem en_gPath_sum_le (g : Factor d) (t0 k : ℕ) : ∀ (t : ℕ) (w : Word d t),
    ∑ s ∈ Finset.Ico t0 (t0 + k), P.gPath g s t w ≤
      pairMaxFrom P.liveP t0 (fun t w s => stepProd g t w s) t w
  | 0, w => by
    simp only [gPath, Finset.sum_const_zero]
    exact s1_lmf_nonneg _ _ _ _ _
  | t + 1, w => by
    classical
    have hw : w = ext (Fin.tail w) (w 0) := (s1_ext_self w).symm
    have hmono : pairMaxFrom P.liveP t0 (fun t w s => stepProd g t w s) t (Fin.tail w) ≤
        pairMaxFrom P.liveP t0 (fun t w s => stepProd g t w s) (t + 1) w := by
      unfold pairMaxFrom
      conv_rhs => rw [hw]
      exact s1_lmf_le_succ _ _ _ _ _
    by_cases hl : P.live (Fin.tail w)
    · simp only [gPath, if_pos hl]
      by_cases hex : ∃ s ∈ Finset.Ico t0 (t0 + k), P.FailLab (Fin.tail w) (w 0) s
      · obtain ⟨s, hs, hfs⟩ := hex
        rw [Finset.sum_eq_single s]
        · rw [if_pos hfs]
          have hst : s < t := P.en_failLab_lt _ _ hfs
          have hs0 : t0 ≤ s := (Finset.mem_Ico.1 hs).1
          refine le_trans ?_ hmono
          unfold pairMaxFrom
          refine le_trans ?_ (s1_le_lmf _ _ _ _ (by omega) hl)
          exact s1_le_emf t0 (fun t w s => stepProd g t w s) _ (by omega) (by omega)
        · intro s' _ hs'
          rw [if_neg]
          intro hf'
          exact hs' (P.en_failLab_unique _ _ hf' hfs)
        · intro hs'; exact absurd hs hs'
      · push Not at hex
        rw [Finset.sum_eq_zero fun s hs => if_neg (hex s hs)]
        exact s1_lmf_nonneg _ _ _ _ _
    · simp only [gPath, if_neg hl]
      exact le_trans (en_gPath_sum_le g t0 k t (Fin.tail w)) hmono

/-- **Remaining sums against a path functional.** If at each live row `Y ≤ E[G_s | row]` at a
common final horizon `n`, the remaining sum of `Y` is at most `E[Σ_s G_s]`. -/
theorem en_remSum_le_condE (live : LiveP d) (Y : Fn d) (G : ℕ → Fn d)
    (hG : ∀ s t w, 0 ≤ G s t w) (n c : ℕ)
    (hY : ∀ s (w : Word d s), live s w → s + 1 + c ≤ n → Y s w ≤ condE (G s) (n - s) s w) :
    ∀ (k t : ℕ) (w : Word d t), t + k + c ≤ n →
      remSum live Y k t w ≤ condE (fun t' w' => ∑ s ∈ Finset.Ico t (t + k), G s t' w') (n - t) t w
  | 0, t, w, _ => by
    simp only [remSum, add_zero, Finset.Ico_self, Finset.sum_empty]
    rw [s1_condE_zero]
  | k + 1, t, w, hn => by
    classical
    simp only [remSum]
    split_ifs with hw
    · have h1 := hY t w hw (by omega)
      have h2 : avgL (fun ℓ => remSum live Y k (t + 1) (ext w ℓ)) ≤
          condE (fun t' w' => ∑ s ∈ Finset.Ico (t + 1) (t + 1 + k), G s t' w') (n - t) t w := by
        obtain ⟨n', hn'⟩ : ∃ n', n - t = n' + 1 := ⟨n - t - 1, by omega⟩
        rw [hn']
        simp only [condE]
        refine am_avgL_mono fun ℓ => ?_
        have := en_remSum_le_condE live Y G hG n c hY k (t + 1) (ext w ℓ) (by omega)
        rwa [show n - (t + 1) = n' by omega] at this
      have e : (fun t' w' => ∑ s ∈ Finset.Ico t (t + (k + 1)), G s t' w') =
          fun t' w' => G t t' w' + ∑ s ∈ Finset.Ico (t + 1) (t + 1 + k), G s t' w' := by
        funext t' w'
        rw [Finset.sum_eq_sum_Ico_succ_bot (by omega), show t + (k + 1) = t + 1 + k by omega]
      rw [e, s1_condE_add]
      exact add_le_add h1 h2
    · exact en_condE_nonneg (fun t' w' => Finset.sum_nonneg fun s _ => hG s t' w') _ _ _

/-- **Summation of launch values.** From any prefix, the remaining sum of the labelled-failure
values is at most the conditional expectation of the two-endpoint supremum of the products. -/
theorem en_remSum_yW_le (hd : 2 ≤ d) {g : Factor d} (hg : ∀ t w ℓ, 0 ≤ g t w ℓ) (k t0 : ℕ)
    (w0 : Word d t0) :
    remSum P.liveP (P.yW g) k t0 w0 ≤
      condE (pairMaxFrom P.liveP t0 (fun t w s => stepProd g t w s)) (k + P.S.card + 1) t0 w0 := by
  have h := en_remSum_le_condE P.liveP (P.yW g) (fun s => P.gPath g s)
    (fun s t w => P.en_gPath_nonneg hg s t w) (t0 + k + P.S.card + 1) P.S.card
    (fun s w _ hs => P.en_yW_le_condE hd hg w _ (by omega)) k t0 w0 (by omega)
  rw [show t0 + k + P.S.card + 1 - t0 = k + P.S.card + 1 by omega] at h
  exact le_trans h (s1_condE_mono t0 (fun t _ w => P.en_gPath_sum_le g t0 k t w) _ _ _ le_rfl)


/-! ## Before the first entry, and the forced inward route -/

theorem en_avgL_ge_single {f : Letter d → ℝ} (hf : ∀ ℓ, 0 ≤ f ℓ) (ℓ₀ : Letter d) :
    (((d.factorial * d : ℕ) : ℝ))⁻¹ * f ℓ₀ ≤ avgL f := by
  unfold avgL
  exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun ℓ _ => hf ℓ) (Finset.mem_univ ℓ₀))
    (by positivity)

/-- The letter that orders slot `i₀` first and selects it. -/
def firstLetter (hd : 2 ≤ d) (i₀ : Fin d) : Letter d :=
  (Equiv.swap ⟨0, by omega⟩ i₀, ⟨0, by omega⟩)

theorem en_firstLetter_sel (hd : 2 ≤ d) (i₀ : Fin d) :
    (firstLetter hd i₀).1 (firstLetter hd i₀).2 = i₀ := Equiv.swap_apply_left _ _

/-- Moving along a slot ordered first deletes only the current vertex. -/
theorem en_step_first (hd : 2 ≤ d) (st' : WalkState V) (i₀ : Fin d) (a : V)
    (hs : P.slots st'.cur st'.pred i₀ = some a) :
    P.step st' (firstLetter hd i₀) =
      if a ∈ st'.R then some ⟨st'.R.erase st'.cur, a, some st'.cur⟩ else none := by
  have hE : P.earlier st' (firstLetter hd i₀).1 (firstLetter hd i₀).2 = ∅ := by
    ext x; simp only [P.mem_earlier, Finset.notMem_empty, iff_false, not_exists, not_and]
    intro k hk; exact absurd hk (by simp [firstLetter, Fin.lt_def])
  unfold step
  rw [en_firstLetter_sel, hs]
  simp only [hE, Finset.sdiff_empty]

variable {st : WalkState V} {n : ℕ}

/-- **Before the first entry** into `inner B` after the launch at time `t` from `st` selecting
`j₀`: outside `inner B`, the launch vertex gone, and every vertex of `inner (B-1)` and the launch
vertex present or erased at the launch. -/
structure Pre (st : WalkState V) (j₀ : Fin d) (B t : ℕ) {t' : ℕ} (w' : Word d t')
    (st' : WalkState V) : Prop where
  run : P.run w' = some st'
  out : st'.cur ∉ P.inner st j₀ B
  vout : st.cur ∉ st'.R
  lab : ∀ x, (x = st.cur ∨ x ∈ P.inner st j₀ (B - 1)) →
    x ∈ st'.R ∨ (x ∉ st'.R ∧ P.eraseTime w' x = some t)

/-- **On the forced inward route**: at the end of `q`, entered from a vertex other than the end
of `q.dropLast`; every strict prefix of `q` ends at a vertex present or erased at the launch. -/
structure Fwd (st : WalkState V) (t : ℕ) {t' : ℕ} (w' : Word d t') (st' : WalkState V)
    (q : List (Fin d)) : Prop where
  run : P.run w' = some st'
  pos : P.Xat st q st'.cur
  pred : ∃ y, st'.pred = some y ∧ ¬ P.Xat st q.dropLast y
  lab : ∀ q', q' <+: q → q' ≠ q → ∀ x, P.Xat st q' x →
    x ∈ st'.R ∨ (x ∉ st'.R ∧ P.eraseTime w' x = some t)
  vout : st.cur ∉ st'.R

/-- **The forced inward route.** From a state on the route at the end of `q` (`|q| = m + 1 ≤ n`),
a failure labelled by the launch happens within `m + 1` moves with `g`-weighted probability at
least `(gmin/(d!d))^{m+1}`. -/
theorem en_forced (hd : 2 ≤ d) (hb : P.Ball st n) {g : Factor d} {gmin : ℝ}
    (hg : ∀ t w ℓ, 0 ≤ g t w ℓ) (hgmin : 0 ≤ gmin) (hgmin1 : gmin ≤ 1)
    (hglive : ∀ t (w : Word d t) ℓ, P.live w → P.live (ext w ℓ) → gmin ≤ g t w ℓ) (t : ℕ) :
    ∀ (m : ℕ) (q : List (Fin d)), q.length = m + 1 → m + 1 ≤ n →
      ∀ (t' : ℕ) (w' : Word d t') (st' : WalkState V), P.Fwd st t w' st' q →
        (gmin / ((d.factorial * d : ℕ) : ℝ)) ^ (m + 1) ≤ P.failW g t (m + 1) t' w' := by
  classical
  have hK : (0 : ℝ) < ((d.factorial * d : ℕ) : ℝ) := by
    have : 0 < d.factorial * d := Nat.mul_pos (Nat.factorial_pos d) (by omega)
    exact_mod_cast this
  set K : ℝ := ((d.factorial * d : ℕ) : ℝ) with hKdef
  have hK1 : 1 ≤ K := by
    have : 1 ≤ d.factorial * d := Nat.mul_pos (Nat.factorial_pos d) (by omega)
    rw [hKdef]; exact_mod_cast this
  set c : ℝ := gmin / K with hc
  have hc0 : 0 ≤ c := div_nonneg hgmin hK.le
  have hcK : c ≤ K⁻¹ := by
    rw [hc, div_eq_mul_inv]; exact mul_le_of_le_one_left (inv_nonneg.2 hK.le) hgmin1
  have hc1 : c ≤ 1 := le_trans hcK (inv_le_one_of_one_le₀ hK1)
  -- the common step: the parent of the current end, the slot towards it, the forced letter
  have common : ∀ (m : ℕ) (q : List (Fin d)), q.length = m + 1 → m + 1 ≤ n →
      ∀ (t' : ℕ) (w' : Word d t') (st' : WalkState V), P.Fwd st t w' st' q →
        ∃ (a : V) (i₀ : Fin d), P.Xat st q.dropLast a ∧
          P.slots st'.cur st'.pred i₀ = some a ∧ (a ∉ st'.R → P.eraseTime w' a = some t) := by
    intro m q hq hmn t' w' st' hF
    have hq0 : q ≠ [] := by rintro rfl; simp at hq
    obtain ⟨z, pz, y₀, hz, hs, -, hy₀, rfl⟩ := P.en_Xat_last st hq0 hF.pos
    have hXz : P.Xat st q.dropLast z := (P.en_Xat_seenSt st _ _).2 ⟨pz, hz⟩
    obtain ⟨y, hpred, hy⟩ := hF.pred
    have I := P.run_inv w' st' hF.run
    have hzS : z ∈ P.S := hb.sub (P.en_Xat_mem' hb hXz)
    have hadj : P.G.Adj st'.cur z := (P.slot_adj z pz _ _ hs).1.symm
    obtain ⟨i₀, hi₀⟩ := P.slot_cover st'.cur st'.pred z hzS hadj
      (by rw [hpred]; intro h; exact hy ((Option.some.inj h) ▸ hXz))
      (by rw [hpred]; intro h; cases h) I.adj
    refine ⟨z, i₀, hXz, hi₀, fun hzR => ?_⟩
    rcases hF.lab q.dropLast (List.dropLast_prefix q)
      (fun h => by have := congrArg List.length h; simp at this; omega) z hXz with h | h
    · exact absurd h hzR
    · exact h.2
  intro m
  induction m with
  | zero =>
    intro q hq hmn t' w' st' hF
    obtain ⟨a, i₀, hXa, hi₀, hlab⟩ := common 0 q hq hmn t' w' st' hF
    have hq1 : q.dropLast = [] := by
      have := congrArg List.length (rfl : q.dropLast = q.dropLast)
      simp [hq] at this ⊢; exact List.length_eq_zero_iff.1 (by simp [hq])
    rw [hq1, P.en_Xat_nil] at hXa
    subst hXa
    have hstep := P.en_step_first hd st' i₀ st.cur hi₀
    rw [if_neg hF.vout] at hstep
    have hdead : ¬ P.live (ext w' (firstLetter hd i₀)) := by
      unfold live; rw [P.run_ext, hF.run]; simp [hstep]
    have hfl : P.FailLab w' (firstLetter hd i₀) t :=
      ⟨hdead, st', st.cur, hF.run, by rw [en_firstLetter_sel]; exact hi₀, hlab hF.vout⟩
    have hw' : P.live w' := (P.en_live_iff w').2 ⟨st', hF.run⟩
    rw [en_failW_succ, if_pos hw']
    refine le_trans ?_ (en_avgL_ge_single (fun ℓ => ?_) (firstLetter hd i₀))
    · rw [if_neg hdead, if_pos hfl, mul_one, pow_one]; exact hcK
    · split_ifs
      · exact mul_nonneg (hg _ _ _) (P.en_failW_nonneg hg _ _ _ _)
      · exact zero_le_one
      · exact le_rfl
  | succ m ih =>
    intro q hq hmn t' w' st' hF
    obtain ⟨a, i₀, hXa, hi₀, hlab⟩ := common (m + 1) q hq hmn t' w' st' hF
    have hw' : P.live w' := (P.en_live_iff w').2 ⟨st', hF.run⟩
    have hstep := P.en_step_first hd st' i₀ a hi₀
    have hnn : ∀ ℓ, 0 ≤ (if P.live (ext w' ℓ) then g t' w' ℓ * P.failW g t (m + 1) (t' + 1) (ext w' ℓ)
        else if P.FailLab w' ℓ t then (1 : ℝ) else 0) := by
      intro ℓ
      split_ifs
      · exact mul_nonneg (hg _ _ _) (P.en_failW_nonneg hg _ _ _ _)
      · exact zero_le_one
      · exact le_rfl
    rw [en_failW_succ, if_pos hw']
    refine le_trans ?_ (en_avgL_ge_single hnn (firstLetter hd i₀))
    by_cases haR : a ∈ st'.R
    · rw [if_pos haR] at hstep
      have hrun₃ : P.run (ext w' (firstLetter hd i₀)) =
          some ⟨st'.R.erase st'.cur, a, some st'.cur⟩ := by
        rw [P.run_ext, hF.run]; exact hstep
      have hlive : P.live (ext w' (firstLetter hd i₀)) := (P.en_live_iff _).2 ⟨_, hrun₃⟩
      have hql : q.dropLast.length = m + 1 := by simp [hq]
      have hF₃ : P.Fwd st t (ext w' (firstLetter hd i₀)) ⟨st'.R.erase st'.cur, a, some st'.cur⟩
          q.dropLast := by
        refine ⟨hrun₃, hXa, ⟨st'.cur, rfl, fun h => ?_⟩, ?_, ?_⟩
        · have := hb.inj _ _ (by simp; omega) (by omega) _ h hF.pos
          have := congrArg List.length this; simp at this; omega
        · intro q' hq' hne x hx
          have hq'q : q' <+: q := hq'.trans (List.dropLast_prefix q)
          have hne' : q' ≠ q := by
            rintro rfl
            have := hq'.length_le; simp at this; omega
          rcases hF.lab q' hq'q hne' x hx with h | h
          · left
            refine Finset.mem_erase.2 ⟨fun hxc => ?_, h⟩
            rw [hxc] at hx
            exact hne' (hb.inj _ _ (by have := hq'q.length_le; omega) (by omega) _ hx hF.pos)
          · right
            exact ⟨fun h' => h.1 (Finset.mem_of_mem_erase h'),
              by rw [P.en_eraseTime_out w' _ st' hF.run x h.1]; exact h.2⟩
        · exact fun h => hF.vout (Finset.mem_of_mem_erase h)
      have hrec := ih q.dropLast hql (by omega) _ _ _ hF₃
      rw [if_pos hlive]
      have hgl := hglive t' w' _ hw' hlive
      calc (gmin / K) ^ (m + 1 + 1) = K⁻¹ * (gmin * (gmin / K) ^ (m + 1)) := by
            rw [pow_succ]; field_simp
        _ ≤ K⁻¹ * (g t' w' (firstLetter hd i₀) *
              P.failW g t (m + 1) (t' + 1) (ext w' (firstLetter hd i₀))) := by
            apply mul_le_mul_of_nonneg_left _ (inv_nonneg.2 hK.le)
            exact mul_le_mul hgl hrec (pow_nonneg hc0 _) (hg _ _ _)
    · rw [if_neg haR] at hstep
      have hdead : ¬ P.live (ext w' (firstLetter hd i₀)) := by
        unfold live; rw [P.run_ext, hF.run]; simp [hstep]
      have hfl : P.FailLab w' (firstLetter hd i₀) t :=
        ⟨hdead, st', a, hF.run, by rw [en_firstLetter_sel]; exact hi₀, hlab haR⟩
      rw [if_neg hdead, if_pos hfl, mul_one]
      calc (gmin / K) ^ (m + 1 + 1) ≤ (gmin / K) ^ 1 := pow_le_pow_of_le_one hc0 hc1 (by omega)
        _ ≤ K⁻¹ := by rw [pow_one]; exact hcK


/-- A move from outside `inner B` keeps every present vertex of `inner (B-1)`. -/
theorem en_keep (hb : P.Ball st n) (j₀ : Fin d) {B : ℕ} (hB1 : 1 ≤ B) (hBn : B + 1 ≤ n)
    {t' : ℕ} (w' : Word d t') (st' st'' : WalkState V) (hrun : P.run w' = some st')
    (hout : st'.cur ∉ P.inner st j₀ B) (hvout : st.cur ∉ st'.R) (ℓ : Letter d)
    (hstep : P.step st' ℓ = some st'') (x : V) (hx : x ∈ P.inner st j₀ (B - 1))
    (hxR : x ∈ st'.R) : x ∈ st''.R := by
  obtain ⟨u, -, -, rfl⟩ := P.step_eq_some hstep
  have I := P.run_inv w' st' hrun
  have hxy : x ≠ st'.cur := by
    rintro rfl; exact hout (P.en_inner_mono st j₀ (by omega) hx)
  refine Finset.mem_sdiff.2 ⟨Finset.mem_erase.2 ⟨hxy, hxR⟩, fun hE => ?_⟩
  obtain ⟨j, -, hj⟩ := P.mem_earlier.1 hE
  have hadj : P.G.Adj st'.cur x := (P.slot_adj _ _ _ _ hj).1
  have hyv : st'.cur ≠ st.cur := fun h => hvout (h ▸ I.cur_mem)
  have := P.en_nbr_inner hb j₀ (k := B - 1) (by omega) hx (I.sub I.cur_mem) hyv hadj
  rw [show B - 1 + 1 = B by omega] at this
  exact hout this

/-- The label disjunction is preserved by a move from outside `inner B`. -/
theorem en_lab_step (hb : P.Ball st n) (j₀ : Fin d) {B : ℕ} (hB1 : 1 ≤ B) (hBn : B + 1 ≤ n)
    {t t' : ℕ} (w' : Word d t') (st' st'' : WalkState V) (hrun : P.run w' = some st')
    (hout : st'.cur ∉ P.inner st j₀ B) (hvout : st.cur ∉ st'.R) (ℓ : Letter d)
    (hstep : P.step st' ℓ = some st'') (x : V) (hx : x = st.cur ∨ x ∈ P.inner st j₀ (B - 1))
    (hlab : x ∈ st'.R ∨ (x ∉ st'.R ∧ P.eraseTime w' x = some t)) :
    x ∈ st''.R ∨ (x ∉ st''.R ∧ P.eraseTime (ext w' ℓ) x = some t) := by
  have hsub : st''.R ⊆ st'.R := by
    obtain ⟨u, -, -, rfl⟩ := P.step_eq_some hstep
    exact Finset.sdiff_subset.trans (Finset.erase_subset _ _)
  rcases hlab with h | h
  · rcases hx with rfl | hx
    · exact absurd h hvout
    · exact Or.inl (P.en_keep hb j₀ hB1 hBn w' st' st'' hrun hout hvout ℓ hstep x hx h)
  · exact Or.inr ⟨fun h' => h.1 (hsub h'), by rw [P.en_eraseTime_out w' ℓ st' hrun x h.1]; exact h.2⟩

theorem en_step_sub {st' st'' : WalkState V} {ℓ : Letter d} (hstep : P.step st' ℓ = some st'') :
    st''.R ⊆ st'.R ∧ st''.pred = some st'.cur := by
  obtain ⟨u, -, -, rfl⟩ := P.step_eq_some hstep
  exact ⟨Finset.sdiff_subset.trans (Finset.erase_subset _ _), rfl⟩

/-- `Pre` is preserved by a live move that does not enter `inner B`. -/
theorem en_pre_step (hb : P.Ball st n) (j₀ : Fin d) {B : ℕ} (hB1 : 1 ≤ B) (hBn : B + 1 ≤ n)
    {t t' : ℕ} {w' : Word d t'} {st' st'' : WalkState V} (hP : P.Pre st j₀ B t w' st')
    (ℓ : Letter d) (hstep : P.step st' ℓ = some st'') (hout : st''.cur ∉ P.inner st j₀ B) :
    P.Pre st j₀ B t (ext w' ℓ) st'' := by
  refine ⟨by rw [P.run_ext, hP.run]; exact hstep, hout,
    fun h => hP.vout ((P.en_step_sub hstep).1 h), fun x hx => ?_⟩
  exact P.en_lab_step hb j₀ hB1 hBn w' st' st'' hP.run hP.out hP.vout ℓ hstep x hx (hP.lab x hx)

theorem en_prefix_cons {j : Fin d} {p q' : List (Fin d)} (h : q' <+: j :: p) (hne : q' ≠ []) :
    ∃ p', q' = j :: p' ∧ p' <+: p := by
  obtain ⟨r, hr⟩ := h
  cases q' with
  | nil => exact absurd rfl hne
  | cons a p' =>
    simp only [List.cons_append, List.cons.injEq] at hr
    exact ⟨p', by rw [hr.1], ⟨r, hr.2⟩⟩

/-- **First entry starts the forced route.** A live move from a `Pre` state into `inner B`
reaches a state on the forced inward route at the end of a path of length `≤ B + 1`. -/
theorem en_pre_entry (hb : P.Ball st n) (j₀ : Fin d) {B : ℕ} (hB1 : 1 ≤ B) (hBn : B + 1 ≤ n)
    {t t' : ℕ} {w' : Word d t'} {st' st'' : WalkState V} (hP : P.Pre st j₀ B t w' st')
    (ℓ : Letter d) (hstep : P.step st' ℓ = some st'') (hin : st''.cur ∈ P.inner st j₀ B) :
    ∃ q : List (Fin d), q.length ≤ B + 1 ∧ ∃ m, q.length = m + 1 ∧
      P.Fwd st t (ext w' ℓ) st'' q := by
  obtain ⟨j, hj, p, hp, hX⟩ := hin
  have I := P.run_inv w' st' hP.run
  refine ⟨j :: p, by simp; omega, p.length, by simp, ?_⟩
  refine ⟨by rw [P.run_ext, hP.run]; exact hstep, hX, ⟨st'.cur, (P.en_step_sub hstep).2, ?_⟩,
    ?_, fun h => hP.vout ((P.en_step_sub hstep).1 h)⟩
  · intro h
    by_cases hp0 : p = []
    · subst hp0
      simp only [List.dropLast_singleton] at h
      rw [P.en_Xat_nil] at h
      exact hP.vout (h ▸ I.cur_mem)
    · rw [List.dropLast_cons_of_ne_nil hp0] at h
      exact hP.out ⟨j, hj, p.dropLast, by simp; omega, h⟩
  · intro q' hq' hne x hx
    have hxI : x = st.cur ∨ x ∈ P.inner st j₀ (B - 1) := by
      by_cases hq0 : q' = []
      · subst hq0; exact Or.inl ((P.en_Xat_nil st x).1 hx)
      · obtain ⟨p', rfl, hp'⟩ := en_prefix_cons hq' hq0
        right
        refine ⟨j, hj, p', ?_, hx⟩
        have h1 := hp'.length_le
        have h2 : p'.length ≠ p.length := fun h => hne (by rw [hp'.eq_of_length h])
        omega
    exact P.en_lab_step hb j₀ hB1 hBn w' st' st'' hP.run hP.out hP.vout ℓ hstep x hxI (hP.lab x hxI)

/-- **The launch.** Right after a live launch move selecting `j₀`, `Pre` holds. -/
theorem en_pre_launch (hb : P.Ball st n) {B : ℕ} (hBn : B + 1 ≤ n) {t : ℕ} (w : Word d t)
    (hst : P.run w = some st) (ℓ : Letter d) (st₁ : WalkState V) (hstep : P.step st ℓ = some st₁) :
    P.Pre st (ℓ.1 ℓ.2) B t (ext w ℓ) st₁ := by
  have hrun : P.run (ext w ℓ) = some st₁ := by rw [P.run_ext, hst]; exact hstep
  obtain ⟨u, hu, huR, rfl⟩ := P.step_eq_some hstep
  refine ⟨hrun, ?_, fun h => ?_, fun x hx => ?_⟩
  · rintro ⟨j, hj, p, hp, hX⟩
    have hXu : P.Xat st [ℓ.1 ℓ.2] u := by
      unfold Xat; simp [seen, hu, huR]
    have := hb.inj _ _ (by simp; omega) (by simp; omega) _ hX hXu
    simp only [List.cons.injEq] at this
    exact hj this.1
  · simp at h
  · by_cases hx1 : x ∈ (st.R.erase st.cur) \ P.earlier st ℓ.1 ℓ.2
    · exact Or.inl hx1
    · right
      refine ⟨hx1, P.en_eraseTime_now w ℓ st _ hst hrun x ?_ hx1⟩
      rcases hx with rfl | ⟨j, -, p, -, hX⟩
      · exact hb.cur_mem
      · exact P.en_Xat_mem' hb hX

theorem en_hitW_dead (g : Factor d) (Mk : Set V) : ∀ (k t : ℕ) (w : Word d t), ¬ P.live w →
    P.hitW g Mk k t w = 0
  | 0, _, _, _ => rfl
  | k + 1, t, w, h => by
    simp only [hitW, P.en_run_none w h]

open Classical in
theorem en_hitW_succ (g : Factor d) (Mk : Set V) (k t : ℕ) (w : Word d t) (st' : WalkState V)
    (h : P.run w = some st') : P.hitW g Mk (k + 1) t w =
      if st'.cur ∈ Mk then 1 else avgL (fun ℓ => g t w ℓ * P.hitW g Mk k (t + 1) (ext w ℓ)) := by
  show (match P.run w with
    | none => 0
    | some st => if st.cur ∈ Mk then 1 else avgL (fun ℓ => g t w ℓ * P.hitW g Mk k (t + 1) (ext w ℓ))) = _
  rw [h]

theorem en_hitW_entry (g : Factor d) (Mk : Set V) (k t : ℕ) (w : Word d t) (st' : WalkState V)
    (h : P.run w = some st') (hin : st'.cur ∈ Mk) : P.hitW g Mk k t w ≤ 1 := by
  cases k with
  | zero => exact zero_le_one
  | succ k => rw [P.en_hitW_succ g Mk k t w st' h, if_pos hin]

/-- **First entry is paid by a labelled failure.** Before the first entry, the `g`-weighted
first-entry value is at most `(d!d/gmin)^{B+1}` times the `g`-weighted value of a failure labelled
by the launch. -/
theorem en_hit_le_fail (hd : 2 ≤ d) (hb : P.Ball st n) (j₀ : Fin d) {B : ℕ} (hB1 : 1 ≤ B)
    (hBn : B + 1 ≤ n) {g : Factor d} {gmin : ℝ} (hg : ∀ t w ℓ, 0 ≤ g t w ℓ) (hgmin : 0 < gmin)
    (hgmin1 : gmin ≤ 1) (hglive : ∀ t (w : Word d t) ℓ, P.live w → P.live (ext w ℓ) → gmin ≤ g t w ℓ)
    (t : ℕ) : ∀ (k t' : ℕ) (w' : Word d t') (st' : WalkState V), P.Pre st j₀ B t w' st' →
      P.hitW g (P.inner st j₀ B) k t' w' ≤
        (gmin / ((d.factorial * d : ℕ) : ℝ))⁻¹ ^ (B + 1) * P.failW g t (k + B + 1) t' w' := by
  classical
  have hK : (0 : ℝ) < ((d.factorial * d : ℕ) : ℝ) := by
    have : 0 < d.factorial * d := Nat.mul_pos (Nat.factorial_pos d) (by omega)
    exact_mod_cast this
  set c : ℝ := gmin / ((d.factorial * d : ℕ) : ℝ) with hc
  have hc0 : 0 < c := div_pos hgmin hK
  have hc1 : c ≤ 1 := by
    rw [hc, div_le_one hK]
    have : (1 : ℝ) ≤ ((d.factorial * d : ℕ) : ℝ) := by
      have : 1 ≤ d.factorial * d := Nat.mul_pos (Nat.factorial_pos d) (by omega)
      exact_mod_cast this
    linarith
  intro k
  induction k with
  | zero =>
    intro t' w' st' _
    exact mul_nonneg (by positivity) (P.en_failW_nonneg hg _ _ _ _)
  | succ k ih =>
    intro t' w' st' hP
    have hw' : P.live w' := (P.en_live_iff w').2 ⟨st', hP.run⟩
    rw [P.en_hitW_succ g _ k t' w' st' hP.run, if_neg hP.out,
      show k + 1 + B + 1 = (k + B + 1) + 1 by omega, en_failW_succ, if_pos hw', ← am_avgL_smul]
    refine am_avgL_mono fun ℓ => ?_
    by_cases hl : P.live (ext w' ℓ)
    · rw [if_pos hl]
      obtain ⟨st'', hst''⟩ := (P.en_live_iff _).1 hl
      have hstep : P.step st' ℓ = some st'' := by rw [P.run_ext, hP.run] at hst''; exact hst''
      by_cases hin : st''.cur ∈ P.inner st j₀ B
      · obtain ⟨q, hqB, m, hqm, hF⟩ := P.en_pre_entry hb j₀ hB1 hBn hP ℓ hstep hin
        have hfor := P.en_forced hd hb hg hgmin.le hgmin1 hglive t m q hqm (by omega) _ _ _ hF
        have hmono := P.en_failW_mono' hg t (k := m + 1) (k' := k + B + 1) (by omega) (t' + 1)
          (ext w' ℓ)
        have h1 : c ^ (B + 1) ≤ c ^ (m + 1) := pow_le_pow_of_le_one hc0.le hc1 (by omega)
        have h2 : 1 ≤ c⁻¹ ^ (B + 1) * P.failW g t (k + B + 1) (t' + 1) (ext w' ℓ) := by
          rw [inv_pow, ← div_eq_inv_mul, le_div_iff₀ (pow_pos hc0 _), one_mul]
          exact le_trans h1 (le_trans hfor hmono)
        have h3 := P.en_hitW_entry g _ k (t' + 1) (ext w' ℓ) st'' hst'' hin
        calc g t' w' ℓ * P.hitW g (P.inner st j₀ B) k (t' + 1) (ext w' ℓ) ≤ g t' w' ℓ * 1 :=
              mul_le_mul_of_nonneg_left h3 (hg _ _ _)
          _ ≤ g t' w' ℓ * (c⁻¹ ^ (B + 1) * P.failW g t (k + B + 1) (t' + 1) (ext w' ℓ)) :=
              mul_le_mul_of_nonneg_left h2 (hg _ _ _)
          _ = _ := by ring
      · have hP' := P.en_pre_step hb j₀ hB1 hBn hP ℓ hstep hin
        have := ih (t' + 1) (ext w' ℓ) st'' hP'
        calc g t' w' ℓ * P.hitW g (P.inner st j₀ B) k (t' + 1) (ext w' ℓ)
            ≤ g t' w' ℓ * (c⁻¹ ^ (B + 1) * P.failW g t (k + B + 1) (t' + 1) (ext w' ℓ)) :=
              mul_le_mul_of_nonneg_left this (hg _ _ _)
          _ = _ := by ring
    · rw [if_neg hl, P.en_hitW_dead g _ k _ _ hl, mul_zero]
      refine mul_nonneg (by positivity) ?_
      split_ifs <;> norm_num


/-! ## `entry_sum` -/

theorem en_hitProb_eq (Mk : Set V) : ∀ (k t : ℕ) (w : Word d t),
    P.hitProb Mk k t w = P.hitW (fun _ _ _ => 1) Mk k t w
  | 0, _, _ => rfl
  | k + 1, t, w => by
    cases hr : P.run w with
    | none => simp only [hitProb, hitW, hr]
    | some st =>
      simp only [hitProb, hitW, hr, one_mul]
      split_ifs
      · rfl
      · congr 1; funext ℓ; exact en_hitProb_eq Mk k _ _

theorem en_hitProb_le_one (hd : 2 ≤ d) (Mk : Set V) : ∀ (k t : ℕ) (w : Word d t),
    P.hitProb Mk k t w ≤ 1
  | 0, _, _ => zero_le_one
  | k + 1, t, w => by
    cases hr : P.run w with
    | none => simp only [hitProb, hr]; exact zero_le_one
    | some st =>
      simp only [hitProb, hr]
      split_ifs
      · exact le_rfl
      · exact le_trans (am_avgL_mono fun ℓ => en_hitProb_le_one hd Mk k _ _)
          (le_of_eq (am_avgL_const hd 1))

theorem en_hitProb_mono (hd : 2 ≤ d) {Mk Mk' : Set V} (h : Mk ⊆ Mk') : ∀ (k t : ℕ) (w : Word d t),
    P.hitProb Mk k t w ≤ P.hitProb Mk' k t w
  | 0, _, _ => le_rfl
  | k + 1, t, w => by
    cases hr : P.run w with
    | none => simp only [hitProb, hr]; exact le_rfl
    | some st =>
      simp only [hitProb, hr]
      by_cases h' : st.cur ∈ Mk'
      · rw [if_pos h']
        split_ifs
        · exact le_rfl
        · exact le_trans (am_avgL_mono fun ℓ => P.en_hitProb_le_one hd Mk k _ _)
            (le_of_eq (am_avgL_const hd 1))
      · rw [if_neg h', if_neg (fun hc => h' (h hc))]
        exact am_avgL_mono fun ℓ => en_hitProb_mono hd h k _ _

theorem en_stepProd_one : ∀ (t : ℕ) (w : Word d t) (s : ℕ),
    stepProd (fun _ _ _ => (1 : ℝ)) t w s = 1
  | 0, _, _ => rfl
  | t + 1, w, s => by
    simp only [stepProd]
    split_ifs
    · rw [en_stepProd_one t _ s, one_mul]
    · rfl

theorem en_markedSet_mono (st : WalkState V) {B B' : ℕ} (h : B ≤ B') (j₀ : Fin d) :
    P.markedSet st B j₀ ⊆ P.markedSet st B' j₀ := by
  rintro x ⟨j, hj, p, hp, hx⟩
  exact ⟨j, hj, p, by omega, hx⟩

/-! ## Continuations with different erased sets (`E_h`, scale.md lines 76–80) -/

/-- Two continuations of the same far launch, selecting the same slot `j₀`, that differ only in
which other roots were erased at the launch: same position, same residual set and same erase
times off the roots. -/
structure Twin (st : WalkState V) (j₀ : Fin d) {t' : ℕ} (w₁ w₂ : Word d t')
    (st₁ st₂ : WalkState V) : Prop where
  run₁ : P.run w₁ = some st₁
  run₂ : P.run w₂ = some st₂
  cur : st₁.cur = st₂.cur
  pred : st₁.pred = st₂.pred
  res : ∀ x, x ∉ P.inner st j₀ 0 → (x ∈ st₁.R ↔ x ∈ st₂.R)
  era : ∀ x, x ∉ P.inner st j₀ 0 → P.eraseTime w₁ x = P.eraseTime w₂ x
  vout : st.cur ∉ st₁.R

theorem en_cur_not_inner {st : WalkState V} {n : ℕ} (hb : P.Ball st n) (j₀ : Fin d) {k : ℕ}
    (hk : k + 1 ≤ n) : st.cur ∉ P.inner st j₀ k := by
  rintro ⟨j, -, p, hp, hX⟩
  have := hb.inj _ [] (by simp; omega) (by simp) _ hX ((P.en_Xat_nil st _).2 rfl)
  simp at this

/-- **The other roots are out of sight.** From a vertex `a ∉ inner k` (`a ∈ S`, not the launch
vertex), explorations of length `≤ k` see the same in two residual sets that agree off the roots. -/
theorem en_seen_twin {st : WalkState V} {n : ℕ} (hb : P.Ball st n) (j₀ : Fin d) {R₁ R₂ : Finset V}
    (hres : ∀ x, x ∉ P.inner st j₀ 0 → (x ∈ R₁ ↔ x ∈ R₂)) (hR₁ : R₁ ⊆ P.S) (hv : st.cur ∉ R₁) :
    ∀ (q : List (Fin d)) (k : ℕ) (a : V) (pa : Option V), q.length ≤ k → k + 1 ≤ n → a ∈ P.S →
      a ≠ st.cur → a ∉ P.inner st j₀ k → P.seen R₁ a pa q = P.seen R₂ a pa q
  | [], _, _, _, _, _, _, _, _ => rfl
  | i :: rest, k, a, pa, hq, hkn, haS, hav, haI => by
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by simp at hq; omega⟩
    simp only [seen]
    cases hs : P.slots a pa i with
    | none => rfl
    | some b =>
      have hbI : b ∉ P.inner st j₀ k' := fun hb' =>
        haI (P.en_nbr_inner hb j₀ (by omega) hb' haS hav (P.slot_adj _ _ _ _ hs).1)
      have hb0 : b ∉ P.inner st j₀ 0 := fun h => hbI (P.en_inner_mono st j₀ (Nat.zero_le _) h)
      have hiff := hres b hb0
      simp only
      by_cases h1 : b ∈ R₁
      · rw [if_pos h1, if_pos (hiff.1 h1)]
        exact en_seen_twin hb j₀ hres hR₁ hv rest k' b (some a) (by simp at hq; omega) (by omega)
          (hR₁ h1) (fun h => hv (h ▸ h1)) hbI
      · rw [if_neg h1, if_neg (fun h => h1 (hiff.2 h))]

/-- Twin states have the same liveness structure to depth `B` while outside `inner B`. -/
theorem en_twin_agree (hd : 2 ≤ d) {st : WalkState V} {n : ℕ} (hb : P.Ball st n) (j₀ : Fin d)
    {B : ℕ} (hBn : B + 1 ≤ n) {t' : ℕ} {w₁ w₂ : Word d t'} {st₁ st₂ : WalkState V}
    (hT : P.Twin st j₀ w₁ w₂ st₁ st₂) (hout : st₁.cur ∉ P.inner st j₀ B) :
    DeletionTree.Agree (P.toTree hd) (P.toTree hd) B w₁ w₂ := by
  have I := P.run_inv w₁ st₁ hT.run₁
  have hseen : ∀ q : List (Fin d), q.length ≤ B →
      P.seen st₁.R st₁.cur st₁.pred q = P.seen st₂.R st₂.cur st₂.pred q := by
    intro q hq
    rw [← hT.cur, ← hT.pred]
    exact P.en_seen_twin hb j₀ hT.res I.sub hT.vout q B st₁.cur st₁.pred hq hBn (I.sub I.cur_mem)
      (fun h => hT.vout (h ▸ I.cur_mem)) hout
  exact P.loc_agree_of_track hd P B st₁ st₂ (fun q hq => by rw [hseen q hq])
    (fun q q' hq hq' => by rw [hseen q hq, hseen q' hq']) B t' t' w₁ w₂ st₁ st₂ [] []
    hT.run₁ hT.run₂ (P.loc_track_start st₁) (P.loc_track_start st₂) (by simp) (by simp)

/-- The slot targets of a vertex outside `inner 1` are not roots. -/
theorem en_target_not_root {st : WalkState V} {n : ℕ} (hb : P.Ball st n) (j₀ : Fin d) {B : ℕ}
    (hB1 : 1 ≤ B) (hBn : B + 1 ≤ n) {a : V} (haS : a ∈ P.S) (hav : a ≠ st.cur)
    (hout : a ∉ P.inner st j₀ B) {pa : Option V} {i : Fin d} {b : V}
    (hs : P.slots a pa i = some b) : b ∉ P.inner st j₀ 0 := fun h =>
  hout (P.en_inner_mono st j₀ hB1
    (P.en_nbr_inner hb j₀ (k := 0) (by omega) h haS hav (P.slot_adj _ _ _ _ hs).1))

/-- Twin states move together. -/
theorem en_twin_step {st : WalkState V} {n : ℕ} (hb : P.Ball st n) (j₀ : Fin d) {B : ℕ}
    (hB1 : 1 ≤ B) (hBn : B + 1 ≤ n) {t' : ℕ} {w₁ w₂ : Word d t'} {st₁ st₂ : WalkState V}
    (hT : P.Twin st j₀ w₁ w₂ st₁ st₂) (hout : st₁.cur ∉ P.inner st j₀ B) (ℓ : Letter d) :
    (P.live (ext w₁ ℓ) ↔ P.live (ext w₂ ℓ)) ∧ ∀ st₁' st₂', P.run (ext w₁ ℓ) = some st₁' →
      P.run (ext w₂ ℓ) = some st₂' → P.Twin st j₀ (ext w₁ ℓ) (ext w₂ ℓ) st₁' st₂' := by
  have I := P.run_inv w₁ st₁ hT.run₁
  have haS : st₁.cur ∈ P.S := I.sub I.cur_mem
  have hav : st₁.cur ≠ st.cur := fun h => hT.vout (h ▸ I.cur_mem)
  have hr₁ : P.run (ext w₁ ℓ) = P.step st₁ ℓ := by rw [P.run_ext, hT.run₁]; rfl
  have hr₂ : P.run (ext w₂ ℓ) = P.step st₂ ℓ := by rw [P.run_ext, hT.run₂]; rfl
  have hE : P.earlier st₁ ℓ.1 ℓ.2 = P.earlier st₂ ℓ.1 ℓ.2 := by
    unfold earlier; rw [hT.cur, hT.pred]
  have hsl : P.slots st₂.cur st₂.pred (ℓ.1 ℓ.2) = P.slots st₁.cur st₁.pred (ℓ.1 ℓ.2) := by
    rw [hT.cur, hT.pred]
  have hstep : ∀ u, P.slots st₁.cur st₁.pred (ℓ.1 ℓ.2) = some u →
      (P.step st₁ ℓ = if u ∈ st₁.R then some ⟨(st₁.R.erase st₁.cur) \ P.earlier st₁ ℓ.1 ℓ.2, u,
        some st₁.cur⟩ else none) ∧
      (P.step st₂ ℓ = if u ∈ st₂.R then some ⟨(st₂.R.erase st₁.cur) \ P.earlier st₁ ℓ.1 ℓ.2, u,
        some st₁.cur⟩ else none) := by
    intro u hu
    constructor
    · unfold step; rw [hu]
    · unfold step; rw [hsl, hu, ← hE, ← hT.cur]
  cases hu : P.slots st₁.cur st₁.pred (ℓ.1 ℓ.2) with
  | none =>
    have h1 : P.step st₁ ℓ = none := by unfold step; rw [hu]
    have h2 : P.step st₂ ℓ = none := by unfold step; rw [hsl, hu]
    refine ⟨?_, fun st₁' st₂' h _ => ?_⟩
    · unfold live; rw [hr₁, hr₂, h1, h2]
    · rw [hr₁, h1] at h; cases h
  | some u =>
    have hu0 : u ∉ P.inner st j₀ 0 := P.en_target_not_root hb j₀ hB1 hBn haS hav hout hu
    have hiff := hT.res u hu0
    obtain ⟨h1, h2⟩ := hstep u hu
    refine ⟨?_, fun st₁' st₂' hs₁ hs₂ => ?_⟩
    · unfold live; rw [hr₁, hr₂, h1, h2]
      by_cases hR : u ∈ st₁.R
      · rw [if_pos hR, if_pos (hiff.1 hR)]; rfl
      · rw [if_neg hR, if_neg (fun h => hR (hiff.2 h))]
    · have hR : u ∈ st₁.R := by
        by_contra hR; rw [hr₁, h1, if_neg hR] at hs₁; cases hs₁
      have hs₁' := hs₁
      have hs₂' := hs₂
      rw [hr₁, h1, if_pos hR] at hs₁
      rw [hr₂, h2, if_pos (hiff.1 hR)] at hs₂
      cases hs₁; cases hs₂
      have hres' : ∀ x, x ∉ P.inner st j₀ 0 →
          (x ∈ (st₁.R.erase st₁.cur) \ P.earlier st₁ ℓ.1 ℓ.2 ↔
            x ∈ (st₂.R.erase st₁.cur) \ P.earlier st₁ ℓ.1 ℓ.2) := by
        intro x hx
        simp only [Finset.mem_sdiff, Finset.mem_erase, hT.res x hx]
      refine ⟨hs₁', hs₂', rfl, rfl, hres', fun x hx => ?_, ?_⟩
      · rw [P.en_eraseTime_live w₁ ℓ _ _ hT.run₁ hs₁', P.en_eraseTime_live w₂ ℓ _ _ hT.run₂ hs₂',
          hT.era x hx]
        have e : (x ∈ st₁.R ∧ x ∉ (st₁.R.erase st₁.cur) \ P.earlier st₁ ℓ.1 ℓ.2) ↔
            (x ∈ st₂.R ∧ x ∉ (st₂.R.erase st₁.cur) \ P.earlier st₁ ℓ.1 ℓ.2) := by
          rw [hT.res x hx, hres' x hx]
        simp only [e]
      · intro h; exact hT.vout (Finset.mem_of_mem_erase (Finset.mem_sdiff.1 h).1)

/-- Twin states have the same surrogate weights while outside `inner B` (`B ≥ R, M + 1`). -/
theorem en_twin_lW (hd : 2 ≤ d) {st : WalkState V} {n : ℕ} (hb : P.Ball st n) (j₀ : Fin d)
    {B : ℕ} (hBn : B + 1 ≤ n) {R M : ℕ} (hRB : R ≤ B) (hMB : M + 1 ≤ B) {t' : ℕ}
    {w₁ w₂ : Word d t'} {st₁ st₂ : WalkState V} (hT : P.Twin st j₀ w₁ w₂ st₁ st₂)
    (hout : st₁.cur ∉ P.inner st j₀ B) (ℓ : Letter d) :
    (P.toTree hd).lW R M w₁ ℓ = (P.toTree hd).lW R M w₂ ℓ :=
  (P.toTree hd).lW_agree (P.toTree hd) hRB hMB w₁ w₂ (P.en_twin_agree hd hb j₀ hBn hT hout) ℓ

/-- Twin continuations have the same `l`-weighted first-entry values. -/
theorem en_twin_hitW (hd : 2 ≤ d) {st : WalkState V} {n : ℕ} (hb : P.Ball st n) (j₀ : Fin d)
    {B : ℕ} (hB1 : 1 ≤ B) (hBn : B + 1 ≤ n) {R M : ℕ} (hRB : R ≤ B) (hMB : M + 1 ≤ B) :
    ∀ (k t' : ℕ) (w₁ w₂ : Word d t') (st₁ st₂ : WalkState V), P.Twin st j₀ w₁ w₂ st₁ st₂ →
      P.hitW ((P.toTree hd).lFac R M) (P.inner st j₀ B) k t' w₁ =
        P.hitW ((P.toTree hd).lFac R M) (P.inner st j₀ B) k t' w₂
  | 0, _, _, _, _, _, _ => rfl
  | k + 1, t', w₁, w₂, st₁, st₂, hT => by
    rw [P.en_hitW_succ _ _ k t' w₁ st₁ hT.run₁, P.en_hitW_succ _ _ k t' w₂ st₂ hT.run₂, ← hT.cur]
    by_cases hin : st₁.cur ∈ P.inner st j₀ B
    · rw [if_pos hin, if_pos hin]
    · rw [if_neg hin, if_neg hin]
      congr 1; funext ℓ
      show (P.toTree hd).lW R M w₁ ℓ * _ = (P.toTree hd).lW R M w₂ ℓ * _
      rw [P.en_twin_lW hd hb j₀ hBn hRB hMB hT hin ℓ]
      congr 1
      obtain ⟨hl, hT'⟩ := P.en_twin_step hb j₀ hB1 hBn hT hin ℓ
      by_cases h1 : P.live (ext w₁ ℓ)
      · obtain ⟨s₁, hs₁⟩ := (P.en_live_iff _).1 h1
        obtain ⟨s₂, hs₂⟩ := (P.en_live_iff _).1 (hl.1 h1)
        exact en_twin_hitW hd hb j₀ hB1 hBn hRB hMB k _ _ _ _ _ (hT' s₁ s₂ hs₁ hs₂)
      · rw [P.en_hitW_dead _ _ _ _ _ h1, P.en_hitW_dead _ _ _ _ _ (fun h => h1 (hl.2 h))]

/-- **Twins at a launch.** Two live launch moves from a far state selecting the same slot give
twin continuations. -/
theorem en_twin_launch {st : WalkState V} {t : ℕ} (w : Word d t) (hst : P.run w = some st) (ℓ₁ ℓ₂ : Letter d) (hsel : ℓ₁.1 ℓ₁.2 = ℓ₂.1 ℓ₂.2)
    (st₁ st₂ : WalkState V) (h₁ : P.step st ℓ₁ = some st₁) (h₂ : P.step st ℓ₂ = some st₂) :
    P.Twin st (ℓ₁.1 ℓ₁.2) (ext w ℓ₁) (ext w ℓ₂) st₁ st₂ := by
  have hr₁ : P.run (ext w ℓ₁) = some st₁ := by rw [P.run_ext, hst]; exact h₁
  have hr₂ : P.run (ext w ℓ₂) = some st₂ := by rw [P.run_ext, hst]; exact h₂
  obtain ⟨u₁, hu₁, -, rfl⟩ := P.step_eq_some h₁
  obtain ⟨u₂, hu₂, -, rfl⟩ := P.step_eq_some h₂
  rw [hsel, hu₂] at hu₁
  cases hu₁
  -- earlier targets that are still present are roots
  have hE : ∀ (ℓ : Letter d), ℓ.1 ℓ.2 = ℓ₂.1 ℓ₂.2 → ∀ x, x ∈ P.earlier st ℓ.1 ℓ.2 → x ∈ st.R →
      x ∈ P.inner st (ℓ₂.1 ℓ₂.2) 0 := by
    intro ℓ hℓ x hx hxR
    obtain ⟨j, hj, hjx⟩ := P.mem_earlier.1 hx
    refine ⟨ℓ.1 j, fun h => ?_, [], le_rfl, ?_⟩
    · rw [← hℓ] at h
      exact absurd (ℓ.1.injective h) (ne_of_lt hj)
    · unfold Xat; simp [seen, hjx, hxR]
  have hres : ∀ x, x ∉ P.inner st (ℓ₂.1 ℓ₂.2) 0 →
      (x ∈ (st.R.erase st.cur) \ P.earlier st ℓ₁.1 ℓ₁.2 ↔
        x ∈ (st.R.erase st.cur) \ P.earlier st ℓ₂.1 ℓ₂.2) := by
    intro x hx
    simp only [Finset.mem_sdiff, Finset.mem_erase]
    constructor
    · rintro ⟨⟨h1, h2⟩, -⟩
      exact ⟨⟨h1, h2⟩, fun h => hx (hE ℓ₂ rfl x h h2)⟩
    · rintro ⟨⟨h1, h2⟩, -⟩
      exact ⟨⟨h1, h2⟩, fun h => hx (hE ℓ₁ hsel x h h2)⟩
  rw [hsel]
  refine ⟨hr₁, hr₂, rfl, rfl, hres, fun x hx => ?_, by simp⟩
  rw [P.en_eraseTime_live w ℓ₁ _ _ hst hr₁, P.en_eraseTime_live w ℓ₂ _ _ hst hr₂]
  have e : (x ∈ st.R ∧ x ∉ (st.R.erase st.cur) \ P.earlier st ℓ₁.1 ℓ₁.2) ↔
      (x ∈ st.R ∧ x ∉ (st.R.erase st.cur) \ P.earlier st ℓ₂.1 ℓ₂.2) := by
    rw [hres x hx]
  simp only [e]

theorem en_yW_nonneg {g : Factor d} (hg : ∀ t w ℓ, 0 ≤ g t w ℓ) (t : ℕ) (w : Word d t) :
    0 ≤ P.yW g t w :=
  am_avgL_nonneg fun _ => P.en_failW_nonneg hg _ _ _ _

end DirectedProblem

/-- **ENTRY**, proof (statement of `entry_sum` in `ScaleAbsorb`): the forced inward route from a
first entry into the marked trees ends in a failure labelled by the launch, with probability at
least `(d!d)^{-(B+2)}`; a failure has one label. -/
theorem entry_sum_core {d : ℕ} (hd : 2 ≤ d) (B : ℕ) : ∃ C : ℝ, ∃ N₀ : ℕ, ∀ Nf : ℕ, N₀ ≤ Nf →
    ∀ (V : Type) [DecidableEq V] (P : DirectedProblem V d),
      UnifRem P.liveP ((P.toTree hd).onFull Nf (P.entryProb B)) C := by
  classical
  set c : ℝ := (1 : ℝ) / ((d.factorial * d : ℕ) : ℝ) with hc
  refine ⟨c⁻¹ ^ (B + 1 + 1), 3 * (B + 3), fun Nf hNf V _ P => ?_⟩
  have hK : (0 : ℝ) < ((d.factorial * d : ℕ) : ℝ) := by
    have : 0 < d.factorial * d := Nat.mul_pos (Nat.factorial_pos d) (by omega)
    exact_mod_cast this
  have hc0 : 0 < c := by positivity
  have hg : ∀ t (w : Word d t) (ℓ : Letter d), (0 : ℝ) ≤ (fun _ _ _ => (1 : ℝ)) t w ℓ :=
    fun _ _ _ => zero_le_one
  have hn : B + 1 + 1 ≤ Nf / 3 := by omega
  -- pointwise bound on live rows
  have hpt : ∀ t (w : Word d t), P.liveP t w →
      (P.toTree hd).onFull Nf (P.entryProb B) t w ≤ c⁻¹ ^ (B + 1 + 1) * P.yW (fun _ _ _ => 1) t w := by
    intro t w hw
    unfold DeletionTree.onFull
    split_ifs with hfar
    · obtain ⟨st, hst⟩ := (P.en_live_iff w).1 hw
      have hb := P.en_ball hd Nf w st hst hfar
      simp only [DirectedProblem.entryProb, hst, DirectedProblem.yW]
      rw [← am_avgL_smul]
      refine am_avgL_mono fun ℓ => ?_
      refine le_trans (P.en_hitProb_mono hd (P.en_markedSet_mono st (Nat.le_succ B) _) _ _ _) ?_
      rw [P.en_markedSet_eq hb _ (by omega), P.en_hitProb_eq]
      by_cases hl : P.live (ext w ℓ)
      · obtain ⟨st₁, hst₁⟩ := (P.en_live_iff _).1 hl
        have hstep : P.step st ℓ = some st₁ := by rw [P.run_ext, hst] at hst₁; exact hst₁
        have hpre := P.en_pre_launch hb (B := B + 1) (by omega) w hst ℓ st₁ hstep
        have h := P.en_hit_le_fail hd hb (ℓ.1 ℓ.2) (B := B + 1) (by omega) (by omega) hg one_pos
          le_rfl (fun _ _ _ _ _ => le_rfl) t P.S.card (t + 1) (ext w ℓ) st₁ hpre
        rw [show P.S.card + (B + 1) + 1 = P.S.card + (B + 2) by omega, P.en_failW_sat] at h
        exact h
      · rw [P.en_hitW_dead _ _ _ _ _ hl]
        exact mul_nonneg (by positivity) (P.en_failW_nonneg hg _ _ _ _)
    · exact mul_nonneg (by positivity) (P.en_yW_nonneg hg t w)
  intro k t0 w0
  refine le_trans (s1_remSum_mono P.liveP 0 (fun t _ w hw => hpt t w hw) k t0 w0 (Nat.zero_le _)) ?_
  rw [s1_remSum_smul]
  refine mul_le_of_le_one_right (by positivity) ?_
  refine le_trans (P.en_remSum_yW_le hd hg k t0 w0) ?_
  have h1 : ∀ t (w : Word d t), pairMaxFrom P.liveP t0
      (fun t w s => stepProd (fun _ _ _ => (1 : ℝ)) t w s) t w ≤ 1 := by
    intro t w
    unfold pairMaxFrom
    refine s1_lmf_le_const _ _ zero_le_one (fun t _ w _ => ?_) t w
    exact s1_emf_le _ _ w zero_le_one (fun s _ _ => by rw [DirectedProblem.en_stepProd_one])
  exact le_trans (s1_condE_mono t0 (fun t _ w => h1 t w) _ _ _ le_rfl)
    (le_of_eq (s1_condE_const hd 1 _ _ _))

end CritFPTAS
