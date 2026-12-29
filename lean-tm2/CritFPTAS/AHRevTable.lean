import CritFPTAS.PublicTableBall

/-!
# APPROXHYP FT-2 (nodes T1, T2): the reverse-path table (R17)

Design: `formalization/reports/APPROXHYP-design.md` §2.4 T1/T2, §3 FT-2.

Source: `proof/readout.md:17–25`:

> The public trial at **every** departure chooses a simple reverse graph path starting there,
> giving each individual path of length `1 ≤ b ≤ H` mass `q_b = c q^b d^{-b}` (R17), where `q < 1`
> is rational sufficiently close to one and `c > 0` is rational sufficiently small. The rest of the
> mass gives no query. Read its `b` earlier labels, verifying the outgoing steps leading to the
> current site. On a simple path just one trajectory at each available length passes, namely that
> consecutive suffix. … The tuple list has size `e^{O(H)}`. For an address `z` at position `j ≤ b`
> on a proposed path starting at `x`, summing over extensions bounds its tilted mass by
> `C (q e^a)^b N_j(x,z)` … Sum over `j, b` taking `a > 0` with `q e^a < 1`, proving (A2).

(The source's `q` of (R17) is written `κ` here, as in design §4.1 item 3, to avoid the clash with
`q = (d-1)/d`.)

## Definitions

* `simplePathsFrom P u b` — the simple `G[S]`-paths `[x₀, x₁, …, x_b]` with `x₀ = u` (lists of
  `b + 1` distinct vertices, consecutive ones `P.GS`-adjacent).
* `revMass P H κ c u = ∑_{1 ≤ b ≤ H} #paths_b(u) · c κ^b / d^b`, the total query mass at `u`.
* `revTable P H κ c` — one trial; at a departure from `u` (any time, incoming dart and letter) each
  simple path of length `1 ≤ b ≤ H` from `u` has mass `c κ^b / d^b` and the rest of the mass is on
  the empty tuple `[]` (no query).  **Guard:** the law is the point mass on `[]` unless
  `c, κ ≥ 0` and `revMass ≤ 1`; under the hypotheses of the theorems below the guard holds
  (`revMass_le_one`), so the table is exactly (R17).  (The guard only keeps the definition total
  and sorry-free.)
* `revJ P κ c a` — the (A2) majorant `J_{uv} = c e^a ((d+1)/d) / (1 − κ e^a) ·
  ∑_{j} (κ e^a / d)^j N'_j(u,v)`, with `N'_j(u,v)` the number of simple paths of length `j` from `u`
  to `v` (design §2.4 T1).
* `trail P w` — the vertices of a live history, current first: `[v_t, v_{t-1}, …, v_0]`;
  `revSuffix P w b` — its first `b + 1` entries (the current vertex and the vertices departed
  `1, …, b` steps ago).
* `revVerified P pred o` — the record test on the report `o` of a drawn tuple `[x₀, …, x_b]`
  (`readout.md:21`, "verifying the outgoing steps leading to the current site"): `b ≥ 1`;
  `pred = some x₁`; for `1 ≤ j ≤ b` the address `x_j` has a past type `(p_j, ℓ_j)` whose move
  goes to `x_{j-1}` (`slots x_j p_j (ℓ_j.1 ℓ_j.2) = some x_{j-1}`), and `p_j = some x_{j+1}` for
  `j < b`.  It reads only public data (the incoming dart and the trial report).

Main statements (frozen): `revMass_le_one`, `revTable_law_path`, `revTable_res`, `revTable_A2`,
`revSuffix_mem_supp`, `revTable_unique_hit`.
-/

namespace CritFPTAS.AH

open Finset

section Defs

variable {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}

/-- Simple `P.GS`-paths `[x₀, …, x_b]` from `x₀ = u` of length `b` (`b + 1` distinct vertices,
consecutive ones adjacent in `G[S]`). -/
def simplePathsFrom (P : DirectedProblem V d) (u : V) (b : ℕ) : Finset (List V) :=
  ((Finset.univ : Finset (Fin (b + 1) → V)).image List.ofFn).filter
    (fun L => L.head? = some u ∧ L.IsChain P.GS.Adj ∧ L.Nodup)

theorem length_of_mem_simplePathsFrom {P : DirectedProblem V d} {u : V} {b : ℕ} {L : List V}
    (h : L ∈ simplePathsFrom P u b) : L.length = b + 1 := by
  unfold simplePathsFrom at h
  simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and] at h
  obtain ⟨⟨f, rfl⟩, -⟩ := h
  simp

/-- The total query mass `∑_{1 ≤ b ≤ H} #paths_b(u) · c κ^b / d^b` at a departure from `u`. -/
def revMass (P : DirectedProblem V d) (H : ℕ) (κ c : ℚ) (u : V) : ℚ :=
  ∑ b ∈ Finset.Icc 1 H, ((simplePathsFrom P u b).card : ℚ) * (c * κ ^ b / (d : ℚ) ^ b)

/-- The support at a departure from `u`: the empty tuple and the simple paths of length `1..H`. -/
def revSupp (P : DirectedProblem V d) (H : ℕ) (u : V) : Finset (List V) :=
  insert [] ((Finset.Icc 1 H).biUnion (simplePathsFrom P u))

/-- The guard of the (R17) law: `c, κ ≥ 0` and total query mass at most one. -/
def revGuard (P : DirectedProblem V d) (H : ℕ) (κ c : ℚ) (u : V) : Prop :=
  0 ≤ c ∧ 0 ≤ κ ∧ revMass P H κ c u ≤ 1

instance (P : DirectedProblem V d) (H : ℕ) (κ c : ℚ) (u : V) : Decidable (revGuard P H κ c u) := by
  unfold revGuard; infer_instance

/-- The (R17) law at a departure from `u`: `c κ^b / d^b` on each simple path of length
`1 ≤ b ≤ H` (`b = |T| - 1`), the rest on `[]`; the point mass on `[]` if the guard fails. -/
def revLaw (P : DirectedProblem V d) (H : ℕ) (κ c : ℚ) (u : V) (T : List V) : ℚ :=
  if revGuard P H κ c u then
    (if T = [] then 1 - revMass P H κ c u
      else if T ∈ revSupp P H u then c * κ ^ (T.length - 1) / (d : ℚ) ^ (T.length - 1) else 0)
  else (if T = [] then 1 else 0)

private theorem nil_not_mem_biUnion (P : DirectedProblem V d) (H : ℕ) (u : V) :
    ([] : List V) ∉ (Finset.Icc 1 H).biUnion (simplePathsFrom P u) := by
  intro h
  obtain ⟨b, -, hb⟩ := Finset.mem_biUnion.1 h
  have := length_of_mem_simplePathsFrom hb
  simp at this

private theorem sum_biUnion_paths (P : DirectedProblem V d) (H : ℕ) (u : V) (f : List V → ℚ) :
    ∑ T ∈ (Finset.Icc 1 H).biUnion (simplePathsFrom P u), f T =
      ∑ b ∈ Finset.Icc 1 H, ∑ T ∈ simplePathsFrom P u b, f T := by
  rw [Finset.sum_biUnion]
  intro b₁ _ b₂ _ hne
  refine Finset.disjoint_left.2 fun T h₁ h₂ => hne ?_
  have e₁ := length_of_mem_simplePathsFrom h₁
  have e₂ := length_of_mem_simplePathsFrom h₂
  omega

/-- **The reverse-path table (R17)** (`proof/readout.md:17–21`): one trial; at a departure from `u`
(any time, incoming dart and raw letter) the law `revLaw` on `revSupp`. -/
def revTable (P : DirectedProblem V d) (H : ℕ) (κ c : ℚ) : PublicTable V d where
  k := 1
  supp := fun _ _ _ u _ => revSupp P H u
  law := fun _ _ _ u _ T => revLaw P H κ c u T
  law_nonneg := by
    intro _ _ _ u _ T
    unfold revLaw
    split_ifs with hg h1 h2
    · linarith [hg.2.2]
    · have := hg.1; have := hg.2.1; positivity
    · exact le_rfl
    · exact zero_le_one
    · exact le_rfl
  law_supp := by
    intro _ _ _ u _ T hT
    have hne : T ≠ [] := fun h => hT (h ▸ Finset.mem_insert_self _ _)
    unfold revLaw
    simp [hne, hT]
  law_sum := by
    intro _ _ _ u _
    show ∑ T ∈ revSupp P H u, revLaw P H κ c u T = 1
    unfold revSupp
    rw [Finset.sum_insert (nil_not_mem_biUnion P H u)]
    have hnil : ∀ T ∈ (Finset.Icc 1 H).biUnion (simplePathsFrom P u), T ≠ [] :=
      fun T hT h => nil_not_mem_biUnion P H u (h ▸ hT)
    by_cases hg : revGuard P H κ c u
    · have h0 : revLaw P H κ c u [] = 1 - revMass P H κ c u := by simp [revLaw, hg]
      rw [h0, sum_biUnion_paths]
      have key : ∀ b ∈ Finset.Icc 1 H, ∑ T ∈ simplePathsFrom P u b, revLaw P H κ c u T =
          ((simplePathsFrom P u b).card : ℚ) * (c * κ ^ b / (d : ℚ) ^ b) := by
        intro b hb
        rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun T hT => ?_
        have hlen := length_of_mem_simplePathsFrom hT
        have hne : T ≠ [] := by intro h; simp [h] at hlen
        have hmem : T ∈ revSupp P H u :=
          Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨b, hb, hT⟩)
        simp [revLaw, hg, hne, hmem, hlen]
      rw [Finset.sum_congr rfl key]
      unfold revMass
      ring
    · have h0 : revLaw P H κ c u [] = 1 := by simp [revLaw, hg]
      rw [h0, Finset.sum_eq_zero, add_zero]
      intro T hT
      simp [revLaw, hg, hnil T hT]

/-- The (A2) majorant of the reverse-path table (design §2.4 T1):
`J_{uv} = c e^a ((d+1)/d) / (1 − κ e^a) · ∑_{j ≤ |V|} (κ e^a / d)^j N'_j(u,v)`, where `N'_j(u,v)`
counts the simple `G[S]`-paths of length `j` from `u` to `v`. -/
noncomputable def revJ (P : DirectedProblem V d) (κ c a : ℝ) (u v : V) : ℝ :=
  c * Real.exp a * (((d : ℝ) + 1) / d) / (1 - κ * Real.exp a) *
    ∑ j ∈ Finset.range (Fintype.card V + 1), (κ * Real.exp a / d) ^ j *
      (((simplePathsFrom P u j).filter (fun L => L.getLast? = some v)).card : ℝ)

end Defs

section Trail

variable {V : Type*} [DecidableEq V] {d : ℕ}

/-- The vertices of a history, current first: on a live history of length `t`,
`trail P w = [v_t, v_{t-1}, …, v_0]` with `v_0` the root and `v_t` the current vertex (`[]` past
the first failure). -/
def trail (P : DirectedProblem V d) : ∀ {t : ℕ}, Word d t → List V
  | 0, _ => [P.root]
  | _ + 1, w =>
    match P.run w with
    | some st => st.cur :: trail P (Fin.tail w)
    | none => []

/-- The reversed suffix of length `b`: the current vertex and the vertices departed `1, …, b`
steps ago (`proof/readout.md:21`, "that consecutive suffix"). -/
def revSuffix (P : DirectedProblem V d) {t : ℕ} (w : Word d t) (b : ℕ) : List V :=
  (trail P w).take (b + 1)

/-- **The record test of (R17)** (`proof/readout.md:21`: "Read its `b` earlier labels, verifying
the outgoing steps leading to the current site"), on the incoming dart `pred` and the report `o`
of a drawn tuple `[x₀, …, x_b]`: `b ≥ 1`, `pred = some x₁`, and for `1 ≤ j ≤ b` the address `x_j`
has a past type `(p_j, ℓ_j)` with `slots x_j p_j (ℓ_j.1 ℓ_j.2) = some x_{j-1}`, and
`p_j = some x_{j+1}` for `j < b`. -/
def revVerified (P : DirectedProblem V d) (pred : Option V) (o : TrialReport V d) : Prop :=
  2 ≤ o.length ∧ pred = (o[1]?).map Prod.fst ∧
    ∀ (j : ℕ) (hj : j < o.length), 1 ≤ j →
      ∃ m : MoveType V d, (o[j]'hj).2 = some m ∧
        P.slots (o[j]'hj).1 m.1 (m.2.1 m.2.2) = (o[j - 1]?).map Prod.fst ∧
        (j + 1 < o.length → m.1 = (o[j + 1]?).map Prod.fst)

end Trail


/-! ### Helpers: the trail of a live history -/

section TrailSpec

variable {V : Type*} [DecidableEq V] {d : ℕ}

theorem trail_succ_of_run (P : DirectedProblem V d) {t : ℕ} (w : Word d (t + 1)) {st : WalkState V}
    (h : P.run w = some st) : trail P w = st.cur :: trail P (Fin.tail w) := by
  simp only [trail, h]

/-- The invariants of the trail of a live history. -/
theorem trail_spec (P : DirectedProblem V d) : ∀ {t : ℕ} (w : Word d t) (st : WalkState V)
    (L : List V), P.run w = some st → trail P w = L →
    L.length = t + 1 ∧ L.head? = some st.cur ∧ st.pred = L[1]? ∧
    (∀ x ∈ L.tail, x ∉ st.R) ∧ L.Nodup ∧ L.IsChain P.GS.Adj ∧
    (∀ (j : ℕ) (hj : j < L.length), 1 ≤ j →
      ∃ ℓ : Letter d, P.pastType w L[j] = some (L[j + 1]?, ℓ) ∧
        P.slots L[j] L[j + 1]? (ℓ.1 ℓ.2) = some L[j - 1])
  | 0, w, st, L, h, hL => by
    simp only [DirectedProblem.run, Option.some.injEq] at h
    subst h
    simp only [trail] at hL
    subst hL
    refine ⟨rfl, rfl, rfl, by simp, by simp, by simp, ?_⟩
    intro j hj h1
    simp at hj
    omega
  | t + 1, w, st, L, h, hL => by
    have hw : P.run w = (P.run (Fin.tail w)).bind (fun st => P.step st (w 0)) := rfl
    have h' := h
    rw [hw] at h'
    obtain ⟨st0, h0, hs⟩ := Option.bind_eq_some_iff.1 h'
    obtain ⟨u, hu, huR, hst⟩ := P.step_eq_some hs
    obtain ⟨hlen, hhead, hpred, htail, hnd, hch, hpast⟩ :=
      trail_spec P (Fin.tail w) st0 (trail P (Fin.tail w)) h0 rfl
    have hL' := trail_succ_of_run P w h
    rw [hL] at hL'
    subst hL'
    set L0 := trail P (Fin.tail w) with hL0
    have hL0ne : L0 ≠ [] := by intro h; rw [h] at hlen; simp at hlen
    have hL0cons : L0 = st0.cur :: L0.tail := by
      rcases hl : L0 with _ | ⟨a, l⟩
      · exact absurd hl hL0ne
      · rw [hl] at hhead; simp at hhead; simp [hhead]
    have hcur : st.cur = u := by rw [hst]
    have hstpred : st.pred = some st0.cur := by rw [hst]
    have hstR : st.R = (st0.R.erase st0.cur) \ P.earlier st0 (w 0).1 (w 0).2 := by rw [hst]
    have I0 := P.run_inv (Fin.tail w) st0 h0
    have hune : u ≠ st0.cur := (P.G.ne_of_adj (P.slot_adj _ _ _ _ hu).1).symm
    have hunot : u ∉ L0 := by
      rw [hL0cons]
      intro hm
      rcases List.mem_cons.1 hm with h1 | h1
      · exact hune h1
      · exact htail u h1 huR
    refine ⟨by simp [hlen], by simp [hcur], ?_, ?_, ?_, ?_, ?_⟩
    · rw [hstpred]
      rw [hL0cons]; simp
    · intro x hx
      simp only [List.tail_cons] at hx
      rw [hstR]
      rw [hL0cons] at hx
      rcases List.mem_cons.1 hx with rfl | hx
      · simp
      · intro hxR
        exact htail x hx (Finset.mem_of_mem_erase (Finset.mem_sdiff.1 hxR).1)
    · rw [hcur]; exact List.nodup_cons.2 ⟨hunot, hnd⟩
    · rw [List.isChain_cons]
      refine ⟨fun y hy => ?_, hch⟩
      rw [hhead] at hy
      cases hy
      exact P.run_pred_GS_adj w st h st0.cur hstpred
    · intro j hj h1
      rcases Nat.lt_or_ge j 2 with hj2 | hj2
      · -- j = 1: the last departure
        obtain rfl : j = 1 := by omega
        refine ⟨w 0, ?_, ?_⟩
        · have e1 : (st.cur :: L0)[1] = st0.cur := by
            simp only [List.getElem_cons_succ]
            have := hhead
            rw [List.head?_eq_getElem?] at this
            exact Option.some.inj ((List.getElem?_eq_getElem _).symm.trans this)
          rw [e1]
          simp only [DirectedProblem.pastType, h0, if_true]
          simp only [List.getElem?_cons_succ]
          rw [← hpred]
        · have e1 : (st.cur :: L0)[1] = st0.cur := by
            simp only [List.getElem_cons_succ]
            have := hhead
            rw [List.head?_eq_getElem?] at this
            exact Option.some.inj ((List.getElem?_eq_getElem _).symm.trans this)
          rw [e1]
          simp only [List.getElem?_cons_succ, Nat.sub_self, List.getElem_cons_zero]
          rw [← hpred, hcur]
          exact hu
      · -- j ≥ 2: an earlier departure
        obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
        have hj' : j' < L0.length := by simp at hj; omega
        obtain ⟨ℓ, hp, hsl⟩ := hpast j' hj' (by omega)
        have hne : L0[j'] ≠ st0.cur := by
          intro he
          have h0' : L0[0]'(by omega) = st0.cur := by
            have := hhead
            rw [List.head?_eq_getElem?] at this
            exact Option.some.inj ((List.getElem?_eq_getElem _).symm.trans this)
          have := (List.Nodup.getElem_inj_iff hnd).1 (he.trans h0'.symm)
          omega
        refine ⟨ℓ, ?_, ?_⟩
        · simp only [List.getElem_cons_succ, List.getElem?_cons_succ]
          simp only [DirectedProblem.pastType, h0]
          rw [if_neg (Ne.symm hne)]
          exact hp
        · simp only [List.getElem_cons_succ, List.getElem?_cons_succ, Nat.add_sub_cancel]
          have : j' - 1 + 1 = j' := by omega
          rw [show (st.cur :: L0)[j'] = L0[j' - 1] by
            rw [show (st.cur :: L0)[j'] = (st.cur :: L0)[j' - 1 + 1] by congr 1; omega]
            simp]
          exact hsl

end TrailSpec


section PathsMem

variable {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}

theorem mem_simplePathsFrom {P : DirectedProblem V d} {u : V} {b : ℕ} {L : List V} :
    L ∈ simplePathsFrom P u b ↔
      L.length = b + 1 ∧ L.head? = some u ∧ L.IsChain P.GS.Adj ∧ L.Nodup := by
  unfold simplePathsFrom
  simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨f, rfl⟩, h⟩
    exact ⟨by simp, h⟩
  · rintro ⟨hlen, h⟩
    refine ⟨⟨fun i => L[(i : ℕ)]'(by rw [hlen]; exact i.2), ?_⟩, h⟩
    apply List.ext_getElem
    · simp [hlen]
    · intro n h1 h2
      rw [List.getElem_ofFn]


/-- The extensions of `L₀` to simple paths of length `b` from `u`. -/
def extPaths (P : DirectedProblem V d) (u : V) (L₀ : List V) (b : ℕ) : Finset (List V) :=
  (simplePathsFrom P u b).filter (fun L => L.take L₀.length = L₀)

theorem take_mem_simplePathsFrom {P : DirectedProblem V d} {u : V} {b : ℕ} {L : List V}
    (hL : L ∈ simplePathsFrom P u b) {j : ℕ} (hj : j ≤ b) :
    L.take (j + 1) ∈ simplePathsFrom P u j := by
  rw [mem_simplePathsFrom] at hL ⊢
  obtain ⟨hlen, hhead, hch, hnd⟩ := hL
  refine ⟨by rw [List.length_take, hlen]; omega, ?_, hch.take _,
    hnd.sublist (List.take_sublist _ _)⟩
  rw [List.head?_take]; simp [hhead]

theorem extPaths_self_card {P : DirectedProblem V d} {u : V} {j : ℕ} {L₀ : List V}
    (h₀ : L₀ ∈ simplePathsFrom P u j) : (extPaths P u L₀ j).card ≤ 1 := by
  rw [Finset.card_le_one]
  have e₀ := length_of_mem_simplePathsFrom h₀
  have key : ∀ L ∈ extPaths P u L₀ j, L = L₀ := by
    intro L hL
    simp only [extPaths, Finset.mem_filter] at hL
    have e := length_of_mem_simplePathsFrom hL.1
    rw [← hL.2, List.take_of_length_le (by omega)]
  intro L₁ h₁ L₂ h₂
  rw [key L₁ h₁, key L₂ h₂]

theorem extPaths_succ_subset (P : DirectedProblem V d) (u : V) {L₀ : List V} {j b : ℕ}
    (hj : L₀.length = j + 1) (hjb : j ≤ b) :
    extPaths P u L₀ (b + 1) ⊆ (extPaths P u L₀ b).biUnion (fun L₁ =>
      ((P.GS.neighborFinset (L₁.getLast?.getD u)) \ L₁.toFinset).image (fun y => L₁ ++ [y])) := by
  intro L hL
  simp only [extPaths, Finset.mem_filter] at hL
  obtain ⟨hLp, htake⟩ := hL
  have hlen := length_of_mem_simplePathsFrom hLp
  have hLp' := hLp
  rw [mem_simplePathsFrom] at hLp'
  obtain ⟨-, hhead, hch, hnd⟩ := hLp'
  have hb1 : b + 1 < L.length := by omega
  have hsplit : L.take (b + 1) ++ [L[b + 1]] = L := by
    conv_rhs => rw [← List.take_append_drop (b + 1) L]
    congr 1
    rw [List.drop_eq_getElem_cons hb1, List.drop_of_length_le (by omega)]
  rw [Finset.mem_biUnion]
  refine ⟨L.take (b + 1), ?_, ?_⟩
  · simp only [extPaths, Finset.mem_filter]
    refine ⟨take_mem_simplePathsFrom hLp (by omega), ?_⟩
    rw [List.take_take, hj, min_eq_left (by omega), ← hj]
    exact htake
  · rw [Finset.mem_image]
    refine ⟨L[b + 1], ?_, hsplit⟩
    rw [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset]
    constructor
    · have hl : (L.take (b + 1)).getLast? = some L[b] := by
        rw [List.getLast?_take]
        simp [List.getElem?_eq_getElem (show b < L.length by omega)]
      rw [hl, Option.getD_some]
      exact hch.getElem b hb1
    · rw [List.mem_toFinset]
      intro hm
      rw [← hsplit, List.nodup_append] at hnd
      exact hnd.2.2 _ hm _ (List.mem_singleton_self _) rfl

theorem extPaths_card_succ (P : DirectedProblem V d) (u : V) {L₀ : List V} {j b : ℕ}
    (h₀ : L₀ ∈ simplePathsFrom P u j) (hjb : j ≤ b) :
    (extPaths P u L₀ (b + 1)).card ≤ (if b = 0 then d + 1 else d) * (extPaths P u L₀ b).card := by
  have hj := length_of_mem_simplePathsFrom h₀
  refine (Finset.card_le_card (extPaths_succ_subset P u hj hjb)).trans ?_
  refine Finset.card_biUnion_le.trans ?_
  rw [mul_comm, ← smul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun L₁ hL₁ => ?_
  refine Finset.card_image_le.trans ?_
  have hdeg : (P.GS.neighborFinset (L₁.getLast?.getD u)).card ≤ d + 1 := by
    rw [SimpleGraph.card_neighborFinset_eq_degree]; exact P.GS_degree_le _
  split_ifs with hb
  · exact (Finset.card_le_card Finset.sdiff_subset).trans hdeg
  · simp only [extPaths, Finset.mem_filter] at hL₁
    have hlen := length_of_mem_simplePathsFrom hL₁.1
    have hch := (mem_simplePathsFrom.1 hL₁.1).2.2.1
    have hb' : b - 1 + 1 < L₁.length := by omega
    have hl : L₁.getLast? = some L₁[b] := by
      rw [List.getLast?_eq_getElem?]
      simp [hlen]
    have hadj : P.GS.Adj (L₁.getLast?.getD u) L₁[b - 1] := by
      rw [hl, Option.getD_some]
      have := hch.getElem (b - 1) hb'
      have e : L₁[b - 1 + 1] = L₁[b] := by congr 1; omega
      rw [e] at this
      exact this.symm
    have hsub : P.GS.neighborFinset (L₁.getLast?.getD u) \ L₁.toFinset ⊆
        (P.GS.neighborFinset (L₁.getLast?.getD u)).erase L₁[b - 1] := by
      intro y hy
      rw [Finset.mem_sdiff, List.mem_toFinset] at hy
      refine Finset.mem_erase.2 ⟨?_, hy.1⟩
      rintro rfl
      exact hy.2 (List.getElem_mem _)
    refine (Finset.card_le_card hsub).trans ?_
    rw [Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset _ _ _).2 hadj)]
    omega

theorem extPaths_card_le (P : DirectedProblem V d) (u : V) {L₀ : List V} {j : ℕ}
    (h₀ : L₀ ∈ simplePathsFrom P u j) :
    ∀ b, j ≤ b → d * (extPaths P u L₀ b).card ≤ (d + 1) * d ^ (b - j) := by
  intro b hb
  induction b, hb using Nat.le_induction with
  | base =>
    have := extPaths_self_card h₀
    simp only [Nat.sub_self, pow_zero, mul_one]
    nlinarith
  | succ b hjb ih =>
    have hs := extPaths_card_succ P u h₀ hjb
    split_ifs at hs with hb0
    · subst hb0
      have hj0 : j = 0 := by omega
      subst hj0
      have := extPaths_self_card h₀
      simp only [Nat.sub_zero, zero_add, pow_one]
      calc d * (extPaths P u L₀ 1).card ≤ d * ((d + 1) * (extPaths P u L₀ 0).card) :=
            Nat.mul_le_mul_left _ hs
        _ ≤ d * ((d + 1) * 1) := by gcongr
        _ = (d + 1) * d := by ring
    · calc d * (extPaths P u L₀ (b + 1)).card ≤ d * (d * (extPaths P u L₀ b).card) :=
            Nat.mul_le_mul_left _ hs
        _ ≤ d * ((d + 1) * d ^ (b - j)) := Nat.mul_le_mul_left _ ih
        _ = (d + 1) * d ^ (b + 1 - j) := by
          rw [show b + 1 - j = (b - j) + 1 by omega, pow_succ]; ring

theorem card_simplePathsFrom_le (P : DirectedProblem V d) (u : V) (b : ℕ) :
    d * (simplePathsFrom P u b).card ≤ (d + 1) * d ^ b := by
  have h₀ : [u] ∈ simplePathsFrom P u 0 := by
    rw [mem_simplePathsFrom]; simp
  have hsub : simplePathsFrom P u b ⊆ extPaths P u [u] b := by
    intro L hL
    simp only [extPaths, Finset.mem_filter]
    refine ⟨hL, ?_⟩
    obtain ⟨hlen, hhead, -, -⟩ := mem_simplePathsFrom.1 hL
    rcases L with _ | ⟨x, L⟩
    · simp at hlen
    · simp at hhead; simp [hhead]
  have := extPaths_card_le P u h₀ b (Nat.zero_le _)
  rw [Nat.sub_zero] at this
  exact (Nat.mul_le_mul_left _ (Finset.card_le_card hsub)).trans this

theorem card_paths_mem_le (P : DirectedProblem V d) (u v : V) (b : ℕ) :
    d * ((simplePathsFrom P u b).filter (fun L => v ∈ L)).card ≤
      ∑ j ∈ range (b + 1), ((simplePathsFrom P u j).filter (fun L => L.getLast? = some v)).card *
        ((d + 1) * d ^ (b - j)) := by
  have hsub : (simplePathsFrom P u b).filter (fun L => v ∈ L) ⊆ (range (b + 1)).biUnion (fun j =>
      ((simplePathsFrom P u j).filter (fun L => L.getLast? = some v)).biUnion
        (fun L₀ => extPaths P u L₀ b)) := by
    intro L hL
    rw [Finset.mem_filter] at hL
    obtain ⟨hLp, hv⟩ := hL
    have hlen := length_of_mem_simplePathsFrom hLp
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hv
    rw [Finset.mem_biUnion]
    refine ⟨i, Finset.mem_range.2 (by omega), ?_⟩
    rw [Finset.mem_biUnion]
    refine ⟨L.take (i + 1), ?_, ?_⟩
    · rw [Finset.mem_filter]
      refine ⟨take_mem_simplePathsFrom hLp (by omega), ?_⟩
      rw [List.getLast?_take]
      simp [List.getElem?_eq_getElem hi]
    · simp only [extPaths, Finset.mem_filter]
      refine ⟨hLp, ?_⟩
      rw [List.length_take, min_eq_left (by omega)]
  refine (Nat.mul_le_mul_left _ ((Finset.card_le_card hsub).trans Finset.card_biUnion_le)).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj => ?_
  refine (Nat.mul_le_mul_left _ Finset.card_biUnion_le).trans ?_
  rw [Finset.mul_sum, Finset.card_eq_sum_ones, Finset.sum_mul, one_mul]
  refine Finset.sum_le_sum fun L₀ hL₀ => ?_
  exact extPaths_card_le P u (Finset.mem_filter.1 hL₀).1 b (by simpa [Nat.lt_succ_iff] using hj)

theorem card_paths_last_le (P : DirectedProblem V d) (u v : V) (j : ℕ) :
    ((simplePathsFrom P u j).filter (fun L => L.getLast? = some v)).card ≤
      ((simplePathsFrom P v j).filter (fun L => L.getLast? = some u)).card := by
  refine Finset.card_le_card_of_injOn List.reverse ?_ (fun _ _ _ _ h => List.reverse_injective h)
  intro L hL
  simp only [Finset.mem_coe, Finset.mem_filter] at hL ⊢
  obtain ⟨hLp, hl⟩ := hL
  obtain ⟨hlen, hhead, hch, hnd⟩ := mem_simplePathsFrom.1 hLp
  refine ⟨mem_simplePathsFrom.2 ⟨by simp [hlen], by rw [List.head?_reverse, hl], ?_,
    List.nodup_reverse.2 hnd⟩, by rw [List.getLast?_reverse, hhead]⟩
  rw [List.isChain_reverse]
  exact hch.imp fun a b h => h.symm

theorem sum_card_last (P : DirectedProblem V d) (u : V) (j : ℕ) :
    ∑ v, ((simplePathsFrom P u j).filter (fun L => L.getLast? = some v)).card =
      (simplePathsFrom P u j).card := by
  rw [Finset.card_eq_sum_card_fiberwise (f := fun L => L.getLast?.getD u) (t := Finset.univ)
    (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _))]
  refine Finset.sum_congr rfl fun v _ => ?_
  congr 1
  refine Finset.filter_congr fun L hL => ?_
  have hlen := length_of_mem_simplePathsFrom hL
  rcases h : L.getLast? with _ | x
  · rw [List.getLast?_eq_none_iff] at h; subst h; simp at hlen
  · simp [eq_comm]

theorem simplePathsFrom_eq_empty (P : DirectedProblem V d) (u : V) {j : ℕ}
    (hj : Fintype.card V ≤ j) : simplePathsFrom P u j = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro L hL
  obtain ⟨hlen, -, -, hnd⟩ := mem_simplePathsFrom.1 hL
  have := hnd.length_le_card
  omega


theorem extPaths_card_le_pow (P : DirectedProblem V d) (u : V) {L₀ : List V} {j : ℕ}
    (h₀ : L₀ ∈ simplePathsFrom P u j) :
    ∀ b, j ≤ b → (extPaths P u L₀ b).card ≤ (d + 1) ^ (b - j) := by
  intro b hb
  induction b, hb using Nat.le_induction with
  | base => simpa using extPaths_self_card h₀
  | succ b hjb ih =>
    have hs := extPaths_card_succ P u h₀ hjb
    have hc : (if b = 0 then d + 1 else d) ≤ d + 1 := by split_ifs <;> omega
    calc (extPaths P u L₀ (b + 1)).card ≤ (d + 1) * (extPaths P u L₀ b).card :=
          hs.trans (Nat.mul_le_mul_right _ hc)
      _ ≤ (d + 1) * (d + 1) ^ (b - j) := Nat.mul_le_mul_left _ ih
      _ = (d + 1) ^ (b + 1 - j) := by
        rw [show b + 1 - j = (b - j) + 1 by omega, pow_succ]; ring

theorem simplePathsFrom_subset_ext (P : DirectedProblem V d) (u : V) (b : ℕ) :
    simplePathsFrom P u b ⊆ extPaths P u [u] b := by
  intro L hL
  simp only [extPaths, Finset.mem_filter]
  refine ⟨hL, ?_⟩
  obtain ⟨hlen, hhead, -, -⟩ := mem_simplePathsFrom.1 hL
  rcases L with _ | ⟨x, L⟩
  · simp at hlen
  · simp at hhead; simp [hhead]

theorem singleton_mem_simplePathsFrom (P : DirectedProblem V d) (u : V) :
    [u] ∈ simplePathsFrom P u 0 := by
  rw [mem_simplePathsFrom]; simp

theorem card_simplePathsFrom_le_pow (P : DirectedProblem V d) (u : V) (b : ℕ) :
    (simplePathsFrom P u b).card ≤ (d + 1) ^ b := by
  have := extPaths_card_le_pow P u (singleton_mem_simplePathsFrom P u) b (Nat.zero_le _)
  rw [Nat.sub_zero] at this
  exact (Finset.card_le_card (simplePathsFrom_subset_ext P u b)).trans this


/-! ### Helpers: geometric sums -/

theorem sum_Icc_pow_mul_one_sub {R : Type*} [CommRing R] (r : R) (H : ℕ) :
    (∑ b ∈ Finset.Icc 1 H, r ^ b) * (1 - r) = r - r ^ (H + 1) := by
  induction H with
  | zero => simp
  | succ H ih =>
    rw [Finset.sum_Icc_succ_top (by omega), add_mul, ih]
    ring

theorem geom_sum_le_inv_one_sub {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) (n : ℕ) :
    ∑ k ∈ Finset.range n, r ^ k ≤ 1 / (1 - r) := by
  rw [le_div_iff₀ (by linarith)]
  have := geom_sum_mul r n
  nlinarith [pow_nonneg h0 n]

theorem one_add_sum_Icc_pow_le (d H : ℕ) :
    1 + ∑ b ∈ Finset.Icc 1 H, (d + 1) ^ b ≤ (d + 2) ^ H := by
  induction H with
  | zero => simp
  | succ H ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ← add_assoc, pow_succ (d + 2)]
    have : (d + 1) ^ (H + 1) ≤ (d + 2) ^ H * (d + 1) := by
      rw [pow_succ]; exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _)
    nlinarith


/-! ### Helpers: bit sizes of the (R17) law -/

/-- `q · D` is an integer. -/
def RevIntMul (q : ℚ) (D : ℕ) : Prop := ∃ n : ℤ, q * D = n

theorem RevIntMul.sum {ι : Type*} (s : Finset ι) (f : ι → ℚ) (D : ℕ)
    (h : ∀ i ∈ s, RevIntMul (f i) D) : RevIntMul (∑ i ∈ s, f i) D := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert a s ha ih =>
    obtain ⟨n, hn⟩ := h a (Finset.mem_insert_self _ _)
    obtain ⟨m, hm⟩ := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    exact ⟨n + m, by rw [Finset.sum_insert ha, add_mul, hn, hm]; push_cast; ring⟩

theorem rev_bits_of_intMul {q : ℚ} {D : ℕ} (hD : 0 < D) (h : RevIntMul q D) (h0 : 0 ≤ q)
    (h1 : q ≤ 1) : q.num.natAbs ≤ D ∧ q.den ≤ D := by
  obtain ⟨n, hn⟩ := h
  have hq : q = Rat.divInt n D := by
    rw [Rat.divInt_eq_div, eq_div_iff (by exact_mod_cast hD.ne')]
    exact_mod_cast hn
  have hden : q.den ≤ D := by
    have := Rat.den_dvd n D
    rw [← hq] at this
    exact Nat.le_of_dvd hD (by exact_mod_cast this)
  refine ⟨?_, hden⟩
  have hnum0 : 0 ≤ q.num := Rat.num_nonneg.2 h0
  have hle : (q.num : ℚ) ≤ q.den := by
    rw [← Rat.mul_den_eq_num]
    calc q * q.den ≤ 1 * q.den := by gcongr
      _ = q.den := one_mul _
  have : q.num ≤ q.den := by exact_mod_cast hle
  omega

/-- The common denominator of the (R17) law entries: `den c · den κ^H · max(d,1)^H`. -/
def revDen (d H : ℕ) (κ c : ℚ) : ℕ := c.den * κ.den ^ H * (max d 1) ^ H

theorem revDen_pos (d H : ℕ) (κ c : ℚ) : 0 < revDen d H κ c := by
  unfold revDen
  have := c.den_pos; have := κ.den_pos
  have : 0 < max d 1 := lt_max_of_lt_right one_pos
  positivity

theorem revDen_le (d H : ℕ) (κ c : ℚ) :
    revDen d H κ c ≤ 2 ^ ((c.den + κ.den * max d 1) * (H + 1)) := by
  unfold revDen
  set B := c.den + κ.den * max d 1
  calc c.den * κ.den ^ H * (max d 1) ^ H = c.den * (κ.den * max d 1) ^ H := by rw [mul_pow, mul_assoc]
    _ ≤ B * B ^ H := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) _)
    _ = B ^ (H + 1) := by rw [pow_succ, mul_comm]
    _ ≤ (2 ^ B) ^ (H + 1) := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
    _ = 2 ^ (B * (H + 1)) := by rw [← pow_mul]

theorem pathMass_intMul (d H : ℕ) (κ c : ℚ) {b : ℕ} (hb : b ≤ H) :
    RevIntMul (c * κ ^ b / (d : ℚ) ^ b) (revDen d H κ c) := by
  by_cases h0 : d = 0 ∧ b ≠ 0
  · refine ⟨0, ?_⟩
    rw [h0.1, Nat.cast_zero, zero_pow h0.2, div_zero, zero_mul, Int.cast_zero]
  · set dd := max d 1 with hdd
    have hdd0 : (dd : ℚ) ≠ 0 := by
      have : 0 < dd := lt_max_of_lt_right one_pos
      exact_mod_cast this.ne'
    have hpow : (d : ℚ) ^ b = (dd : ℚ) ^ b := by
      by_cases hd : d = 0
      · have hb0 : b = 0 := by tauto
        simp [hb0]
      · rw [hdd, max_eq_left (by omega)]
    obtain ⟨m, rfl⟩ : ∃ m, H = b + m := ⟨H - b, by omega⟩
    refine ⟨c.num * κ.num ^ b * (κ.den : ℤ) ^ m * (dd : ℤ) ^ m, ?_⟩
    unfold revDen
    rw [← hdd, hpow]
    push_cast
    rw [← Rat.mul_den_eq_num c, ← Rat.mul_den_eq_num κ]
    field_simp
    ring

theorem revLaw_intMul (P : DirectedProblem V d) (H : ℕ) (κ c : ℚ) (u : V) (T : List V) :
    RevIntMul (revLaw P H κ c u T) (revDen d H κ c) := by
  unfold revLaw
  split_ifs with hg hT hS hT'
  · -- `1 - revMass`
    have h1 : RevIntMul 1 (revDen d H κ c) := ⟨revDen d H κ c, by simp⟩
    have hm : RevIntMul (revMass P H κ c u) (revDen d H κ c) := by
      unfold revMass
      refine RevIntMul.sum _ _ _ fun b hb => ?_
      obtain ⟨n, hn⟩ := pathMass_intMul d H κ c (Finset.mem_Icc.1 hb).2
      exact ⟨(simplePathsFrom P u b).card * n, by rw [mul_assoc, hn]; push_cast; ring⟩
    obtain ⟨n₁, h₁⟩ := h1
    obtain ⟨n₂, h₂⟩ := hm
    exact ⟨n₁ - n₂, by rw [sub_mul, h₁, h₂]; push_cast; ring⟩
  · apply pathMass_intMul
    unfold revSupp at hS
    rcases Finset.mem_insert.1 hS with h | h
    · exact absurd h hT
    · obtain ⟨b, hb, hTb⟩ := Finset.mem_biUnion.1 h
      rw [length_of_mem_simplePathsFrom hTb]
      have := (Finset.mem_Icc.1 hb).2
      omega
  · exact ⟨0, by simp⟩
  · exact ⟨revDen d H κ c, by simp⟩
  · exact ⟨0, by simp⟩

theorem revLaw_le_one (P : DirectedProblem V d) (H : ℕ) (κ c : ℚ) (t : ℕ) (p : Option V)
    (u : V) (ℓ : Letter d) (T : List V) : revLaw P H κ c u T ≤ 1 := by
  have hs := (revTable P H κ c).law_sum ⟨0, one_pos⟩ t p u ℓ
  have hn := (revTable P H κ c).law_nonneg ⟨0, one_pos⟩ t p u ℓ
  have hz := (revTable P H κ c).law_supp ⟨0, one_pos⟩ t p u ℓ T
  change ∑ T ∈ revSupp P H u, revLaw P H κ c u T = 1 at hs
  change ∀ T, 0 ≤ revLaw P H κ c u T at hn
  change T ∉ revSupp P H u → revLaw P H κ c u T = 0 at hz
  by_cases hT : T ∈ revSupp P H u
  · rw [← hs]; exact Finset.single_le_sum (fun T _ => hn T) hT
  · rw [hz hT]; exact zero_le_one


theorem pairwiseDisjoint_simplePathsFrom (P : DirectedProblem V d) (u : V) (s : Finset ℕ) :
    (s : Set ℕ).PairwiseDisjoint (simplePathsFrom P u) := by
  intro b₁ _ b₂ _ hne
  refine Finset.disjoint_left.2 fun T h₁ h₂ => hne ?_
  have e₁ := length_of_mem_simplePathsFrom h₁
  have e₂ := length_of_mem_simplePathsFrom h₂
  omega

omit [DecidableEq V] in
theorem sum_range_le_sum_range_card {g : ℕ → ℝ} (hg0 : ∀ j, 0 ≤ g j)
    (hgz : ∀ j, Fintype.card V ≤ j → g j = 0) (n : ℕ) :
    ∑ j ∈ Finset.range n, g j ≤ ∑ j ∈ Finset.range (Fintype.card V + 1), g j := by
  rw [← Finset.sum_filter_of_ne (p := fun j => j < Fintype.card V + 1)]
  · refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun j _ _ => hg0 j
    intro j hj
    rw [Finset.mem_filter] at hj
    exact Finset.mem_range.2 hj.2
  · intro j _ hj
    by_contra h
    exact hj (hgz j (by omega))

end PathsMem

section Theorems

variable {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}

/-- **The (R17) mass condition** (`proof/readout.md:19–20`, "`c > 0` sufficiently small"; design
§2.4 T1): if `0 < κ < 1` and `c (d+1) κ ≤ d (1 − κ)`, the total query mass is at most one, since
there are at most `(d+1) d^{b-1}` simple paths of length `b` (`GS_degree_le`). -/
theorem revMass_le_one (hd : 2 ≤ d) {κ c : ℚ} (hκ : 0 < κ ∧ κ < 1)
    (hc : 0 < c ∧ c * ((d : ℚ) + 1) * κ ≤ (d : ℚ) * (1 - κ))
    (P : DirectedProblem V d) (H : ℕ) (u : V) : revMass P H κ c u ≤ 1 := by
  have hd0 : (0 : ℚ) < d := by exact_mod_cast (show 0 < d by omega)
  unfold revMass
  have hb : ∀ b ∈ Finset.Icc 1 H, ((simplePathsFrom P u b).card : ℚ) * (c * κ ^ b / (d : ℚ) ^ b) ≤
      c * κ ^ b * (((d : ℚ) + 1) / d) := by
    intro b _
    have h' : (d : ℚ) * ((simplePathsFrom P u b).card : ℚ) ≤ ((d : ℚ) + 1) * (d : ℚ) ^ b := by
      exact_mod_cast card_simplePathsFrom_le P u b
    have hdb : (0 : ℚ) < (d : ℚ) ^ b := pow_pos hd0 b
    rw [show ((simplePathsFrom P u b).card : ℚ) * (c * κ ^ b / (d : ℚ) ^ b) =
      c * κ ^ b * (((simplePathsFrom P u b).card : ℚ) / (d : ℚ) ^ b) by ring]
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg hc.1.le (pow_nonneg hκ.1.le b))
    rw [div_le_div_iff₀ hdb hd0]
    linarith
  refine (Finset.sum_le_sum hb).trans ?_
  rw [← Finset.sum_mul, ← Finset.mul_sum]
  have hg := sum_Icc_pow_mul_one_sub κ H
  set S := ∑ b ∈ Finset.Icc 1 H, κ ^ b
  have hS : 0 ≤ S := Finset.sum_nonneg fun b _ => pow_nonneg hκ.1.le b
  have hpow : 0 ≤ κ ^ (H + 1) := pow_nonneg hκ.1.le _
  have h1 : 0 < 1 - κ := by linarith [hκ.2]
  have key : ((d : ℚ) + 1) * c * S ≤ d := by
    have : ((d : ℚ) + 1) * c * S * (1 - κ) ≤ d * (1 - κ) := by
      rw [mul_assoc, hg]
      have : 0 ≤ ((d : ℚ) + 1) * c := mul_nonneg (by positivity) hc.1.le
      nlinarith [hc.2]
    exact le_of_mul_le_mul_right this h1
  rw [mul_div_assoc', div_le_one hd0]
  linarith

/-- **(R17) masses** (`proof/readout.md:17–19`): under the mass condition, each simple path of
length `1 ≤ b ≤ H` from the current vertex `u` is drawn with probability exactly `c κ^b / d^b`
(at every time, incoming dart and raw letter). -/
theorem revTable_law_path (hd : 2 ≤ d) {κ c : ℚ} (hκ : 0 < κ ∧ κ < 1)
    (hc : 0 < c ∧ c * ((d : ℚ) + 1) * κ ≤ (d : ℚ) * (1 - κ))
    (P : DirectedProblem V d) (H : ℕ) {u : V} {b : ℕ} {L : List V} (hb : 1 ≤ b) (hbH : b ≤ H)
    (hL : L ∈ simplePathsFrom P u b) (i : Fin (revTable P H κ c).k) (t : ℕ) (p : Option V)
    (ℓ : Letter d) :
    (revTable P H κ c).law i t p u ℓ L = c * κ ^ b / (d : ℚ) ^ b := by
  have hg : revGuard P H κ c u := ⟨hc.1.le, hκ.1.le, revMass_le_one hd hκ hc P H u⟩
  have hlen := length_of_mem_simplePathsFrom hL
  have hne : L ≠ [] := by intro h; simp [h] at hlen
  have hmem : L ∈ revSupp P H u :=
    Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨b, Finset.mem_Icc.2 ⟨hb, hbH⟩, hL⟩)
  show revLaw P H κ c u L = _
  simp [revLaw, hg, hne, hmem, hlen]

/-- **Resources of (R17)** (`proof/readout.md:23`, "The tuple list has size `e^{O(H)}`"; design
§2.4 T1): one trial, tuples of length at most `H + 1`, at most `(d+2)^{H+1}` tuples per support, and
law entries of `O(H)` bits, with the bit constant `B₀` fixed before the graph and `H` (it depends
only on `d`, `κ`, `c`). -/
theorem revTable_res (κ c : ℚ) :
    ∃ B₀ : ℕ, ∀ {W : Type} [Fintype W] [DecidableEq W] (P : DirectedProblem W d) (H : ℕ),
      (revTable P H κ c).k = 1 ∧ (revTable P H κ c).TupleLenLE (H + 1) ∧
      (revTable P H κ c).SuppCardLE ((d + 2) ^ (H + 1)) ∧
      (revTable P H κ c).LawBitsLE (B₀ * (H + 1)) := by
  refine ⟨c.den + κ.den * max d 1, fun {W} _ _ P H => ⟨rfl, ?_, ?_, ?_⟩⟩
  · intro i t p u ℓ T hT
    change T ∈ revSupp P H u at hT
    rcases Finset.mem_insert.1 hT with rfl | h
    · simp
    · obtain ⟨b, hb, hTb⟩ := Finset.mem_biUnion.1 h
      rw [length_of_mem_simplePathsFrom hTb]
      have := (Finset.mem_Icc.1 hb).2
      omega
  · intro i t p u ℓ
    change (revSupp P H u).card ≤ _
    unfold revSupp
    refine (Finset.card_insert_le _ _).trans ?_
    refine (Nat.add_le_add_right Finset.card_biUnion_le 1).trans ?_
    have h1 : ∑ b ∈ Finset.Icc 1 H, (simplePathsFrom P u b).card ≤
        ∑ b ∈ Finset.Icc 1 H, (d + 1) ^ b :=
      Finset.sum_le_sum fun b _ => card_simplePathsFrom_le_pow P u b
    have h2 := one_add_sum_Icc_pow_le d H
    have h3 : (d + 2) ^ H ≤ (d + 2) ^ (H + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  · intro i t p u ℓ T
    change (revLaw P H κ c u T).num.natAbs ≤ _ ∧ (revLaw P H κ c u T).den ≤ _
    have hn : 0 ≤ revLaw P H κ c u T := (revTable P H κ c).law_nonneg i t p u ℓ T
    obtain ⟨h1, h2⟩ := rev_bits_of_intMul (revDen_pos d H κ c) (revLaw_intMul P H κ c u T) hn
      (revLaw_le_one P H κ c t p u ℓ T)
    have h3 := revDen_le d H κ c
    exact ⟨h1.trans h3, h2.trans h3⟩

/-- **(A2) for (R17)** (`proof/readout.md:23–25`; design §2.4 T1): for `κ e^a < 1` the reverse-path
table satisfies (A2) with exponent `a` and the majorant `revJ`, whose row and column sums are at
most `c e^a ((d+1)/d)² / (1 − κ e^a)²` (column sums by reversal of paths). -/
theorem revTable_A2 (hd : 2 ≤ d) {κ c : ℚ} (hκ : 0 < κ ∧ κ < 1)
    (hc : 0 < c ∧ c * ((d : ℚ) + 1) * κ ≤ (d : ℚ) * (1 - κ))
    (P : DirectedProblem V d) (H : ℕ) {a : ℝ} (hκa : (κ : ℝ) * Real.exp a < 1) :
    (revTable P H κ c).A2 a (revJ P κ c a) ∧
      RowColBounded (revJ P κ c a)
        ((c : ℝ) * Real.exp a * (((d : ℝ) + 1) / d) ^ 2 / (1 - κ * Real.exp a) ^ 2) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hκ0 : (0 : ℝ) ≤ κ := by exact_mod_cast hκ.1.le
  have hc0 : (0 : ℝ) ≤ c := by exact_mod_cast hc.1.le
  have hE : 0 < Real.exp a := Real.exp_pos a
  set r : ℝ := (κ : ℝ) * Real.exp a with hr
  have hr0 : 0 ≤ r := mul_nonneg hκ0 hE.le
  have h1r : 0 < 1 - r := by linarith
  set N : V → V → ℕ → ℕ := fun u v j =>
    ((simplePathsFrom P u j).filter (fun L => L.getLast? = some v)).card with hN
  set C₁ : ℝ := (c : ℝ) * Real.exp a * (((d : ℝ) + 1) / d) with hC₁
  have hC₁0 : 0 ≤ C₁ := mul_nonneg (mul_nonneg hc0 hE.le) (by positivity)
  have hJ : ∀ u v, revJ P κ c a u v =
      C₁ / (1 - r) * ∑ j ∈ Finset.range (Fintype.card V + 1), (r / d) ^ j * (N u v j : ℝ) :=
    fun u v => rfl
  have hJ0 : ∀ u v, 0 ≤ revJ P κ c a u v := by
    intro u v
    rw [hJ]
    exact mul_nonneg (div_nonneg hC₁0 h1r.le)
      (Finset.sum_nonneg fun j _ => mul_nonneg (pow_nonneg (div_nonneg hr0 hd0.le) j) (by positivity))
  have hNz : ∀ u v j, Fintype.card V ≤ j → N u v j = 0 := by
    intro u v j hj
    simp only [hN, simplePathsFrom_eq_empty P u hj, Finset.filter_empty, Finset.card_empty]
  have hrow : ∀ u, ∑ v, revJ P κ c a u v ≤
      (c : ℝ) * Real.exp a * (((d : ℝ) + 1) / d) ^ 2 / (1 - r) ^ 2 := by
    intro u
    simp_rw [hJ]
    rw [← Finset.mul_sum, Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    have hs : ∀ j, ∑ v, (N u v j : ℝ) = ((simplePathsFrom P u j).card : ℝ) := by
      intro j; exact_mod_cast sum_card_last P u j
    simp_rw [hs]
    have hb : ∀ j, (r / d) ^ j * ((simplePathsFrom P u j).card : ℝ) ≤ (((d : ℝ) + 1) / d) * r ^ j := by
      intro j
      have h' : (d : ℝ) * ((simplePathsFrom P u j).card : ℝ) ≤ ((d : ℝ) + 1) * (d : ℝ) ^ j := by
        exact_mod_cast card_simplePathsFrom_le P u j
      have hdj : (0 : ℝ) < (d : ℝ) ^ j := pow_pos hd0 j
      rw [div_pow, show r ^ j / (d : ℝ) ^ j * ((simplePathsFrom P u j).card : ℝ) =
        r ^ j * (((simplePathsFrom P u j).card : ℝ) / (d : ℝ) ^ j) by ring, mul_comm _ (r ^ j)]
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg hr0 j)
      rw [div_le_div_iff₀ hdj hd0]
      linarith
    calc C₁ / (1 - r) * ∑ j ∈ Finset.range (Fintype.card V + 1),
          (r / d) ^ j * ((simplePathsFrom P u j).card : ℝ)
        ≤ C₁ / (1 - r) * ∑ j ∈ Finset.range (Fintype.card V + 1), (((d : ℝ) + 1) / d) * r ^ j :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => hb j) (div_nonneg hC₁0 h1r.le)
      _ = C₁ / (1 - r) * ((((d : ℝ) + 1) / d) * ∑ j ∈ Finset.range (Fintype.card V + 1), r ^ j) := by
          rw [Finset.mul_sum (s := Finset.range (Fintype.card V + 1)) (f := fun j => r ^ j)]
      _ ≤ C₁ / (1 - r) * ((((d : ℝ) + 1) / d) * (1 / (1 - r))) := by
          apply mul_le_mul_of_nonneg_left _ (div_nonneg hC₁0 h1r.le)
          exact mul_le_mul_of_nonneg_left (geom_sum_le_inv_one_sub hr0 (by linarith) _)
            (by positivity)
      _ = (c : ℝ) * Real.exp a * (((d : ℝ) + 1) / d) ^ 2 / (1 - r) ^ 2 := by
          rw [hC₁]; field_simp
  refine ⟨fun t p u ℓ v => ?_, hJ0, hrow, fun v => ?_⟩
  · -- (A2)
    show ∑ i : Fin 1, ∑ T ∈ revSupp P H u, ((revLaw P H κ c u T : ℚ) : ℝ) *
      Real.exp (a * (T.length : ℝ)) * (if v ∈ T then (1 : ℝ) else 0) ≤ revJ P κ c a u v
    rw [Fin.sum_univ_one]
    unfold revSupp
    rw [Finset.sum_insert (nil_not_mem_biUnion P H u)]
    simp only [List.not_mem_nil, if_false, mul_zero, zero_add]
    rw [Finset.sum_biUnion (pairwiseDisjoint_simplePathsFrom P u _)]
    have hterm : ∀ b ∈ Finset.Icc 1 H, ∑ T ∈ simplePathsFrom P u b, ((revLaw P H κ c u T : ℚ) : ℝ) *
        Real.exp (a * (T.length : ℝ)) * (if v ∈ T then (1 : ℝ) else 0) ≤
        C₁ * ∑ j ∈ Finset.range (b + 1), (N u v j : ℝ) * ((r / d) ^ j * r ^ (b - j)) := by
      intro b hb
      obtain ⟨hb1, hbH⟩ := Finset.mem_Icc.1 hb
      set K : ℝ := (c : ℝ) * (κ : ℝ) ^ b / (d : ℝ) ^ b * Real.exp (a * ((b : ℝ) + 1)) with hK
      have hK0 : 0 ≤ K := mul_nonneg (div_nonneg (mul_nonneg hc0 (pow_nonneg hκ0 b))
        (pow_nonneg hd0.le b)) (Real.exp_pos _).le
      have e : ∀ T ∈ simplePathsFrom P u b, ((revLaw P H κ c u T : ℚ) : ℝ) *
          Real.exp (a * (T.length : ℝ)) * (if v ∈ T then (1 : ℝ) else 0) =
          K * (if v ∈ T then (1 : ℝ) else 0) := by
        intro T hT
        have hl := revTable_law_path hd hκ hc P H hb1 hbH hT ⟨0, one_pos⟩ t p ℓ
        change revLaw P H κ c u T = _ at hl
        rw [hl, length_of_mem_simplePathsFrom hT, hK]
        push_cast
        ring
      rw [Finset.sum_congr rfl e, ← Finset.mul_sum, Finset.sum_boole]
      have hcount : (d : ℝ) * ((((simplePathsFrom P u b).filter (fun L => v ∈ L)).card : ℕ) : ℝ) ≤
          ∑ j ∈ Finset.range (b + 1), (N u v j : ℝ) * (((d : ℝ) + 1) * (d : ℝ) ^ (b - j)) := by
        exact_mod_cast card_paths_mem_le P u v b
      calc K * ((((simplePathsFrom P u b).filter (fun L => v ∈ L)).card : ℕ) : ℝ)
          = K / d * ((d : ℝ) * ((((simplePathsFrom P u b).filter (fun L => v ∈ L)).card : ℕ) : ℝ)) := by
            field_simp
        _ ≤ K / d * ∑ j ∈ Finset.range (b + 1), (N u v j : ℝ) * (((d : ℝ) + 1) * (d : ℝ) ^ (b - j)) :=
            mul_le_mul_of_nonneg_left hcount (div_nonneg hK0 hd0.le)
        _ = C₁ * ∑ j ∈ Finset.range (b + 1), (N u v j : ℝ) * ((r / d) ^ j * r ^ (b - j)) := by
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j hj => ?_
            obtain ⟨m, rfl⟩ : ∃ m, b = j + m := ⟨b - j, by have := Finset.mem_range.1 hj; omega⟩
            rw [Nat.add_sub_cancel_left, hK, hC₁, hr]
            have hexp : Real.exp (a * (((j + m : ℕ) : ℝ) + 1)) =
                Real.exp a * Real.exp a ^ j * Real.exp a ^ m := by
              rw [mul_add, mul_one, Real.exp_add, mul_comm a, Real.exp_nat_mul, pow_add]; ring
            rw [hexp, div_pow, mul_pow]
            field_simp
            ring
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← Finset.mul_sum]
    have hnn : ∀ b j, 0 ≤ (N u v j : ℝ) * ((r / d) ^ j * r ^ (b - j)) := fun b j =>
      mul_nonneg (by positivity) (mul_nonneg (pow_nonneg (div_nonneg hr0 hd0.le) j) (pow_nonneg hr0 _))
    have hsub : ∑ b ∈ Finset.Icc 1 H, ∑ j ∈ Finset.range (b + 1), (N u v j : ℝ) * ((r / d) ^ j * r ^ (b - j))
        ≤ ∑ b ∈ Finset.range (H + 1), ∑ j ∈ Finset.range (b + 1),
            (N u v j : ℝ) * ((r / d) ^ j * r ^ (b - j)) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun b _ _ => Finset.sum_nonneg fun j _ => hnn b j
      intro b hb
      exact Finset.mem_range.2 (by have := (Finset.mem_Icc.1 hb).2; omega)
    rw [Finset.sum_range_diag_flip (H + 1)
      (fun j k => (N u v j : ℝ) * ((r / d) ^ j * r ^ k))] at hsub
    have hgeo : ∀ j, ∑ k ∈ Finset.range (H + 1 - j), (N u v j : ℝ) * ((r / d) ^ j * r ^ k) ≤
        (r / d) ^ j * (N u v j : ℝ) / (1 - r) := by
      intro j
      simp_rw [← mul_assoc]
      rw [← Finset.mul_sum]
      have := geom_sum_le_inv_one_sub hr0 (by linarith) (H + 1 - j)
      have h0 : 0 ≤ (N u v j : ℝ) * (r / d) ^ j :=
        mul_nonneg (by positivity) (pow_nonneg (div_nonneg hr0 hd0.le) j)
      calc (N u v j : ℝ) * (r / d) ^ j * ∑ k ∈ Finset.range (H + 1 - j), r ^ k
          ≤ (N u v j : ℝ) * (r / d) ^ j * (1 / (1 - r)) := mul_le_mul_of_nonneg_left this h0
        _ = (r / d) ^ j * (N u v j : ℝ) / (1 - r) := by ring
    have hext : ∑ j ∈ Finset.range (H + 1), (r / d) ^ j * (N u v j : ℝ) / (1 - r) ≤
        ∑ j ∈ Finset.range (Fintype.card V + 1), (r / d) ^ j * (N u v j : ℝ) / (1 - r) := by
      refine sum_range_le_sum_range_card (V := V) (fun j => div_nonneg (mul_nonneg
        (pow_nonneg (div_nonneg hr0 hd0.le) j) (by positivity)) h1r.le) (fun j hj => ?_) _
      rw [hNz u v j hj]; simp
    rw [hJ]
    calc C₁ * ∑ b ∈ Finset.Icc 1 H, ∑ j ∈ Finset.range (b + 1), (N u v j : ℝ) * ((r / d) ^ j * r ^ (b - j))
        ≤ C₁ * ∑ j ∈ Finset.range (H + 1), (r / d) ^ j * (N u v j : ℝ) / (1 - r) :=
          mul_le_mul_of_nonneg_left (hsub.trans (Finset.sum_le_sum fun j _ => hgeo j)) hC₁0
      _ ≤ C₁ * ∑ j ∈ Finset.range (Fintype.card V + 1), (r / d) ^ j * (N u v j : ℝ) / (1 - r) :=
          mul_le_mul_of_nonneg_left hext hC₁0
      _ = C₁ / (1 - r) * ∑ j ∈ Finset.range (Fintype.card V + 1), (r / d) ^ j * (N u v j : ℝ) := by
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          ring
  · -- column sums, by reversal of paths
    refine le_trans (Finset.sum_le_sum fun u _ => ?_) (hrow v)
    rw [hJ, hJ]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) (div_nonneg hC₁0 h1r.le)
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (div_nonneg hr0 hd0.le) j)
    exact_mod_cast card_paths_last_le P u v j

/-- **The actual suffix is a supported tuple** (design §3 FT-2, "the spec agent must also prove
`revSuffix w b ∈ supp`"): on a live history of length `t`, for `1 ≤ b ≤ min t H` the reversed
suffix of length `b` is a simple `G[S]`-path from the current vertex, drawn by (R17). -/
theorem revSuffix_mem_supp (P : DirectedProblem V d) (H : ℕ) (κ c : ℚ) {t : ℕ} (w : Word d t)
    {st : WalkState V} (hst : P.run w = some st) {b : ℕ} (hb : 1 ≤ b) (hbt : b ≤ min t H) :
    revSuffix P w b ∈ simplePathsFrom P st.cur b ∧
      ∀ (i : Fin (revTable P H κ c).k) (ℓ : Letter d),
        revSuffix P w b ∈ (revTable P H κ c).supp i t st.pred st.cur ℓ := by
  obtain ⟨hlen, hhead, -, -, hnd, hch, -⟩ := trail_spec P w st (trail P w) hst rfl
  have hb' : b ≤ t := (le_min_iff.1 hbt).1
  have hmem : revSuffix P w b ∈ simplePathsFrom P st.cur b := by
    rw [mem_simplePathsFrom]
    unfold revSuffix
    refine ⟨by rw [List.length_take, hlen]; omega, ?_, hch.take _,
      hnd.sublist (List.take_sublist _ _)⟩
    rw [List.head?_take]
    simp [hhead]
  refine ⟨hmem, fun i ℓ => ?_⟩
  show revSuffix P w b ∈ revSupp P H st.cur
  exact Finset.mem_insert_of_mem
    (Finset.mem_biUnion.2 ⟨b, Finset.mem_Icc.2 ⟨hb, (le_min_iff.1 hbt).2⟩, hmem⟩)

/-- **Unique verification (T2)** (`proof/readout.md:21`, "On a simple path just one trajectory at
each available length passes, namely that consecutive suffix"; design §2.4 T2): on a live history
of length `t`, a tuple `T` supported by (R17) at the current departure passes the record test on
its report iff it is the reversed suffix of some length `1 ≤ b ≤ min t H`.  (Hence a hit of length
`b` has probability exactly `c κ^b / d^b`, by `revTable_law_path`; none passes for `b > t`.) -/
theorem revTable_unique_hit (P : DirectedProblem V d) (H : ℕ) (κ c : ℚ) {t : ℕ} (w : Word d t)
    {st : WalkState V} (hst : P.run w = some st) (i : Fin (revTable P H κ c).k) (ℓ : Letter d)
    (T : List V) (hT : T ∈ (revTable P H κ c).supp i t st.pred st.cur ℓ) :
    revVerified P st.pred (P.report w (fun _ : Fin 1 => T) 0) ↔
      ∃ b, 1 ≤ b ∧ b ≤ min t H ∧ T = revSuffix P w b := by
  obtain ⟨hlen, hhead, hpred, -, -, -, hpast⟩ := trail_spec P w st (trail P w) hst rfl
  set L := trail P w with hLdef
  have hrs : ∀ b, revSuffix P w b = L.take (b + 1) := fun b => rfl
  have ho : P.report w (fun _ : Fin 1 => T) 0 = T.map (fun a => (a, P.pastType w a)) := rfl
  rw [ho]
  constructor
  · rintro ⟨h2, hp, hver⟩
    rw [List.length_map] at h2
    have hT' : T ∈ revSupp P H st.cur := hT
    have hTne : T ≠ [] := by intro h; rw [h] at h2; simp at h2
    obtain ⟨b, hbIcc, hTb⟩ : ∃ b ∈ Finset.Icc 1 H, T ∈ simplePathsFrom P st.cur b := by
      unfold revSupp at hT'
      rcases Finset.mem_insert.1 hT' with h | h
      · exact absurd h hTne
      · exact Finset.mem_biUnion.1 h
    rw [mem_simplePathsFrom] at hTb
    obtain ⟨hTlen, hThead, -, -⟩ := hTb
    obtain ⟨hb1, hbH⟩ := Finset.mem_Icc.1 hbIcc
    have hp' : st.pred = T[1]? := by
      rw [hp, List.getElem?_map, Option.map_map]
      cases T[1]? <;> rfl
    have key : ∀ j, j ≤ b → j < L.length ∧ T[j]? = L[j]? := by
      intro j
      induction j with
      | zero =>
        intro _
        refine ⟨by omega, ?_⟩
        rw [← List.head?_eq_getElem?, ← List.head?_eq_getElem?, hThead, hhead]
      | succ j ih =>
        intro hj
        obtain ⟨hjL, hTj⟩ := ih (by omega)
        rcases Nat.eq_zero_or_pos j with rfl | hjpos
        · have e : L[1]? = T[1]? := hpred.symm.trans hp'
          have hT1 : 1 < T.length := by omega
          have e' := e
          rw [List.getElem?_eq_getElem hT1] at e'
          obtain ⟨h1L, -⟩ := List.getElem?_eq_some_iff.1 e'
          exact ⟨h1L, e.symm⟩
        · have hjT : j < T.length := by omega
          obtain ⟨m, hm2, -, hm1⟩ := hver j (by rw [List.length_map]; exact hjT) hjpos
          have hTL : T[j] = L[j] := by
            rw [List.getElem?_eq_getElem hjT, List.getElem?_eq_getElem hjL] at hTj
            exact Option.some.inj hTj
          obtain ⟨ℓ, hpt, -⟩ := hpast j hjL hjpos
          simp only [List.getElem_map] at hm2
          rw [hTL, hpt] at hm2
          have hm1' := hm1 (by rw [List.length_map]; omega)
          rw [← Option.some.inj hm2] at hm1'
          simp only [List.getElem?_map, Option.map_map] at hm1'
          have e : L[j + 1]? = T[j + 1]? := by
            rw [hm1']; cases T[j + 1]? <;> rfl
          have hT1 : j + 1 < T.length := by omega
          have e' := e
          rw [List.getElem?_eq_getElem hT1] at e'
          obtain ⟨h1L, -⟩ := List.getElem?_eq_some_iff.1 e'
          exact ⟨h1L, e.symm⟩
    have hbt : b ≤ t := by have := (key b le_rfl).1; omega
    refine ⟨b, hb1, le_min hbt hbH, ?_⟩
    rw [hrs]
    apply List.ext_getElem?
    intro n
    rw [List.getElem?_take]
    split_ifs with hn
    · exact (key n (by omega)).2
    · rw [List.getElem?_eq_none]; omega
  · rintro ⟨b, hb1, hbt, rfl⟩
    have hbt' : b ≤ t := (le_min_iff.1 hbt).1
    rw [hrs]
    have hlt : b + 1 ≤ L.length := by omega
    refine ⟨by simp; omega, ?_, ?_⟩
    · rw [hpred, List.getElem?_map, Option.map_map, List.getElem?_take, if_pos (by omega)]
      cases L[1]? <;> rfl
    · intro j hj h1
      simp only [List.length_map, List.length_take] at hj
      have hjL : j < L.length := by omega
      obtain ⟨ℓ, hpt, hsl⟩ := hpast j hjL h1
      refine ⟨(L[j + 1]?, ℓ), ?_, ?_, ?_⟩
      · simp only [List.getElem_map, List.getElem_take]
        exact hpt
      · simp only [List.getElem_map, List.getElem_take, List.getElem?_map, Option.map_map,
          List.getElem?_take]
        have hj1 : j - 1 < b + 1 := by have := min_le_left (b + 1) L.length; omega
        rw [if_pos hj1, List.getElem?_eq_getElem (show j - 1 < L.length by omega)]
        rw [hsl]; rfl
      · intro hj1
        simp only [List.getElem?_map, Option.map_map, List.getElem?_take]
        rw [if_pos (by simp at hj1; omega)]
        cases L[j + 1]? <;> rfl

end Theorems

end CritFPTAS.AH
