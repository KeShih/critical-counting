import CritFPTAS.SCPhi4Valid
import CritFPTAS.d6phi3Final
import CritFPTAS.SCB25Defs

/-!
# D6 round 4: proved helpers, the counterexample family and the run-wall witnesses (`d6phi4Defs`,
sorry-free)

Obligation `d6phi4`.  Design log: `reports/SCPHI4-design.md`.  Imports the v4 definitions, the
(root, sorry-free) d6phi3 assembly and the (root, sorry-free) `SCB25Defs` (for `SCB25.permBare`, the
permanent set used by `RD4L.In4` and by the T14 counterexample).  Everything here is **proved**.

* §1 the v4 lists: `optForm4_eq_optForm3`, `optFormI4_eq_optFormI`;
* §2 pads of v4 placements: `pad_nonempty4`, `pvalid4_pads`;
* §3 the arrow bridge v4 `arr2_view4` (port of the root node `arr2_view`, which uses `WF2` clauses 1
  and 9 only; those clauses are unchanged in `WF4`);
* §4 the counterexample family of COMP-T14 (copied from scratch `comp-T14/Combined.lean`, namespace
  `CompT14I`, which is not importable): the directed path `0 → ⋯ → N` with `d − 1` dummy slots,
  the constant word, and its full obstruction for `SCB25.permBare` and `permD`;
* §5 the end-sentinel run wall: well-formedness v4, the wall core v4, v4 validity, the run generator
  `GnRun` and its universe, uniqueness of the wall core on a fully obstructed path;
* §6 the trivial value bundle `valsOne` (pattern of the root `RD4L.vals_witness_proof`).

Reused (exact names): `convRows_of_noOut`, `mem_rowsOf` (d6phi3Defs); `N2.ArrView.view_out_of_mem`,
`exists_row_of_rx`, `exists_rx_of_row`, `rcv_of_edge`, `edge_of_rcv` (root `d6phi2N_arr2_view`);
`SCB25.permBare`, `missBare`, `mem_permBare_ends`, `mem_permBare_of_miss`; `ends_mem_PermOf`;
`DirectedProblem`, `finals`, `exec`, `pot`.
-/

namespace CritFPTAS.SC.Phi

open Finset

variable {d : ℕ}

/-! ## 1. The formal optional lists are unchanged -/

open Classical in
/-- **The formal optional list is unchanged by v4** (**proved**): optional items consist of
directional records, which are not walls, and on non-walls `univ4 = univ2`. -/
theorem optForm4_eq_optForm3 (K : PhiConst2) (Gn : UnivGen d) (t : ℕ) :
    optForm4 K Gn t = optForm3 K Gn t := by
  ext C
  unfold optForm4 optForm3
  simp only [mem_filter, mem_powerset]
  constructor
  · rintro ⟨hU, hS, hC⟩
    refine ⟨fun I hI => ?_, hS, hC⟩
    have hne : I.base.tkind ≠ OKind.wall := by rw [hS.1 I hI]; decide
    exact (mem_univ4_iff_of_ne_wall hne).mp (hU hI)
  · rintro ⟨hU, hS, hC⟩
    refine ⟨fun I hI => ?_, hS, hC⟩
    have hne : I.base.tkind ≠ OKind.wall := by rw [hS.1 I hI]; decide
    exact (mem_univ4_iff_of_ne_wall hne).mpr (hU hI)

/-- 𝒪^form is unchanged by v4 (**proved**). -/
theorem optFormI4_eq_optFormI (K : PhiConst2) (Gn : UnivGen d) (t : ℕ)
    (filt : IRec2 d → IRec2 d → Prop) : optFormI4 K Gn t filt = optFormI K Gn t filt := by
  unfold optFormI4 optFormI
  rw [optForm4_eq_optForm3]

/-! ## 2. Pads of v4 placements -/

/-- A record with `first ≤ last` has a nonempty padded span (**proved**). -/
theorem pad_nonempty4 {K : PhiConst2} {I : IRec2 d} (h : I.base.first ≤ I.base.last) :
    (I.base.pad K.toV1).Nonempty := by
  refine ⟨I.base.first - ell0, ?_⟩
  unfold IRec.pad padIv
  simp only [mem_Icc]
  unfold ell0
  omega

/-- **The pads of a v4-valid placement** (**proved**): with `first ≤ last` on every record, `R` and `D`
are disjoint and all padded spans of `R ∪ D` are pairwise disjoint ((V1) and (L2)). -/
theorem pvalid4_pads {K : PhiConst2} {filt : IRec2 d → IRec2 d → Prop} {Pi : Finset ℕ}
    {R D : Finset (IRec2 d)} (hfl : ∀ I ∈ R ∪ D, I.base.first ≤ I.base.last)
    (hv : PValidR4 K id id filt Pi R D) :
    Disjoint R D ∧ ((R ∪ D : Finset (IRec2 d)) : Set (IRec2 d)).PairwiseDisjoint
      (fun I => I.base.pad K.toV1) := by
  classical
  have hR := hv.1.1.1
  have hD := hv.2.1
  have hRD : ∀ a ∈ D, ∀ i ∈ R, Disjoint (a.base.pad K.toV1) (i.base.pad K.toV1) := by
    intro a ha i hi
    have h := hv.2.2 a ha
    by_contra hc
    exact h (Or.inr ⟨i, hi, Or.inl hc⟩)
  refine ⟨Finset.disjoint_left.mpr fun I hIR hID => ?_, ?_⟩
  · have h := hRD I hID I hIR
    obtain ⟨x, hx⟩ := pad_nonempty4 (K := K) (hfl I (Finset.mem_union_left _ hIR))
    exact Finset.disjoint_left.mp h hx hx
  · intro I hI J hJ hne
    simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe] at hI hJ
    rcases hI with hI | hI <;> rcases hJ with hJ | hJ
    · exact hR I hI J hJ hne
    · exact (hRD J hJ I hI).symm
    · exact hRD I hI J hJ
    · exact hD hI hJ hne

/-! ## 3. The arrow bridge v4 -/

/-- **The arrow bridge v4** (**proved**; port of the root `arr2_view`, `d6phi2N_arr2_view.lean`,
with `WF4` in place of `WF2`: only clauses 1 (alignment) and 9 (`RowCouple`) are used, and they are
unchanged).  In a valid placement of v4-well-formed records, a record arrow to a non-wall record is
exactly a view arrow between their rows. -/
theorem arr2_view4 {ι : Type*} (K : PhiConst2) (t : ℕ) (π : ι → IRec2 d)
    (filt : IRec2 d → IRec2 d → Prop) (R : Finset ι) (hv : ValidR2 K π filt R)
    (hwf : ∀ i ∈ R, WF4 K t (π i)) {i j : ι} (hi : i ∈ R) (hj : j ∈ R)
    (hJ : (π j).base.tkind ≠ OKind.wall) :
    arr2 (π i) (π j) ↔ ∃ a ∈ (π i).rids, ∃ b ∈ (π j).rids,
      (arrowView (rowsOf π R)).edge (Sum.inl a) (Sum.inl b) := by
  constructor
  · intro harr
    obtain ⟨hlen, -, -, -, -, -, -, -, hcpl, -⟩ := hwf i hi
    unfold arr2 IRec.tgts at harr
    rw [List.mem_toFinset, List.mem_filterMap] at harr
    obtain ⟨r, hr, hrt⟩ := harr
    obtain ⟨x, hx, hq⟩ := N2.ArrView.exists_rx_of_row hlen hr
    obtain ⟨hnone, -, -, -, -, hrcv, -⟩ := hcpl (r, x) hq
    have hview := N2.ArrView.view_out_of_mem hv hi hx
    have hn : x.out ≠ OutK.none := by
      intro h
      have h' : r.tgt = none := hnone.mp h
      rw [hrt] at h'
      cases h'
    obtain ⟨-, -, -, -, -, -, -, -, -, h10, h11, h12, -⟩ := hv
    have hw : x.out ≠ OutK.wall := fun h => hJ ((h12 i hi (r, x) hq j hj hrt).mp h)
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (hrcv hn hw)
    obtain ⟨j', hj', hbj', htj'⟩ := h11 i hi (r, x) hq b hb
    have hjj : j' = j := by
      apply h10 j' hj' j hj
      rw [hrt] at htj'
      exact (Option.some.inj htj').symm
    subst hjj
    refine ⟨x.rid, ?_, b, hbj', ?_⟩
    · unfold IRec2.rids
      exact List.mem_map.mpr ⟨x, hx, rfl⟩
    · unfold Probe2A2.ArrowData.edge
      rw [hview]
      exact N2.ArrView.edge_of_rcv hn hw hb
  · rintro ⟨a, ha, b, hb, he⟩
    have hlen := (hwf i hi).1
    unfold IRec2.rids at ha
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
    unfold Probe2A2.ArrowData.edge at he
    rw [N2.ArrView.view_out_of_mem hv hi hx] at he
    have hrcv := N2.ArrView.rcv_of_edge he
    obtain ⟨r, hr, hq⟩ := N2.ArrView.exists_row_of_rx hlen hx
    obtain ⟨-, -, -, -, -, -, -, h8, -, -, h11, -, -⟩ := hv
    obtain ⟨j', hj', hbj', htj'⟩ := h11 i hi (r, x) hq b hrcv
    have hjj : j' = j := by
      by_contra hne
      exact Finset.disjoint_left.mp (h8 j' hj' j hj hne) (List.mem_toFinset.mpr hbj')
        (List.mem_toFinset.mpr hb)
    subst hjj
    unfold arr2 IRec.tgts
    rw [List.mem_toFinset, List.mem_filterMap]
    exact ⟨r, hr, htj'⟩

/-! ## 4. The counterexample family of COMP-T14 (copy of scratch `CompT14I`) -/

namespace Path4

variable (N : ℕ)

/-- The path graph on `0, 1, …, N`. -/
def pathG : SimpleGraph (Fin (N + 1)) where
  Adj a b := a.val + 1 = b.val ∨ b.val + 1 = a.val
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun a h => by rcases h with h | h <;> omega⟩

instance pathG_dec : DecidableRel (pathG N).Adj := fun a b =>
  inferInstanceAs (Decidable (a.val + 1 = b.val ∨ b.val + 1 = a.val))

/-- The forward neighbour. -/
def fwd (v : Fin (N + 1)) : Option (Fin (N + 1)) :=
  if h : v.val + 1 < N + 1 then some ⟨v.val + 1, h⟩ else none

/-- The backward neighbour. -/
def bwd (v : Fin (N + 1)) : Option (Fin (N + 1)) :=
  if h : 1 ≤ v.val then some ⟨v.val - 1, by omega⟩ else none

/-- The unique forward slot: the neighbour other than the arrival vertex (the root's only one). -/
def nxt (v : Fin (N + 1)) : Option (Fin (N + 1)) → Option (Fin (N + 1))
  | none => if v.val = 0 then fwd N v else none
  | some x => if x.val + 1 = v.val then fwd N v else if v.val + 1 = x.val then bwd N v else none

theorem nxt_adj {v u : Fin (N + 1)} {p : Option (Fin (N + 1))} (h : nxt N v p = some u) :
    (pathG N).Adj v u ∧ p ≠ some u := by
  rcases p with _ | x
  · simp only [nxt, fwd] at h
    split_ifs at h with h1 h2
    · cases h
      exact ⟨Or.inl rfl, by simp⟩
  · simp only [nxt, fwd, bwd] at h
    split_ifs at h with h1 h2 h3 h4
    · cases h
      refine ⟨Or.inl rfl, ?_⟩
      intro he
      have := congrArg (fun o => o.map Fin.val) he
      simp at this
      omega
    · cases h
      refine ⟨Or.inr (by simp; omega), ?_⟩
      intro he
      have := congrArg (fun o => o.map Fin.val) he
      simp at this
      omega

/-- **The counterexample family** (COMP-T14 §2.1 C): the directed path problem on `0 → 1 → ⋯ → N`
with one real slot (index `0`) and `d − 1` dummy slots at every vertex, `S = univ`, root `0`. -/
def pathP (d : ℕ) (hd : 0 < d) : DirectedProblem (Fin (N + 1)) d where
  G := pathG N
  decAdj := pathG_dec N
  S := univ
  root := 0
  root_mem := mem_univ _
  slots := fun v p j => if j.val = 0 then nxt N v p else none
  slot_adj := by
    intro v p j u h
    split_ifs at h with hj
    exact nxt_adj N h
  slot_inj := by
    intro v p j k u hj hk
    split_ifs at hj hk with h1 h2
    exact Fin.ext (by omega)
  slot_cover := by
    intro v p u _ hadj hpu hroot hpred
    refine ⟨⟨0, by omega⟩, ?_⟩
    simp only [if_true]
    rcases p with _ | x
    · have hv : v = 0 := hroot rfl
      subst hv
      have hu : u.val = 1 := by
        rcases hadj with h | h
        · simpa using h.symm
        · simp at h
      simp only [nxt, fwd]
      rw [if_pos (by simp), dif_pos (by have := u.isLt; simp; omega)]
      congr 1
      exact Fin.ext (by simp [hu])
    · have hx := hpred x rfl
      have hne : x ≠ u := fun h => hpu (by rw [h])
      have hne' : x.val ≠ u.val := fun h => hne (Fin.ext h)
      simp only [nxt, fwd, bwd]
      rcases hx with hx | hx <;> rcases hadj with hu | hu
      · omega
      · rw [if_neg (by omega), if_pos (by omega), dif_pos (by omega)]
        congr 1
        exact Fin.ext (by simp; omega)
      · rw [if_pos (by omega), dif_pos (by have := u.isLt; omega)]
        congr 1
        exact Fin.ext (by simp; omega)
      · omega

/-- The constant letter `(id, 0)`: the chosen slot is slot `0`, with no earlier slot. -/
def ell (d : ℕ) (hd : 0 < d) : Letter d := (1, ⟨0, hd⟩)

/-- **The constant word** of the counterexample family. -/
def wC (d t : ℕ) (hd : 0 < d) : Word d t := fun _ => ell d hd

/-- The counterexample family is fully obstructed for `SCB25.permBare`: `[0, t] ⊆ Π` (every interior
pivot has a dummy slot, `d ≥ 2`; scratch `CompT14I.fullObs_wC` with the end `0` added). -/
theorem fullObs_permBare (d : ℕ) (hd2 : 2 ≤ d) (hd : 0 < d) (t : ℕ) :
    Icc 0 t ⊆ SCB25.permBare (pathP N d hd) (wC d t hd) := by
  classical
  intro i hi
  rcases Finset.mem_Icc.mp hi with ⟨h1, h2⟩
  by_cases hi0 : i = 0
  · subst hi0
    exact (SCB25.mem_permBare_ends _ _).1
  by_cases hit : i = t
  · subst hit
    exact (SCB25.mem_permBare_ends _ _).2
  · apply SCB25.mem_permBare_of_miss
    unfold SCB25.missBare
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ⟨⟨1, by omega⟩, ?_⟩⟩
    simp [pathP]

/-- The counterexample family is fully obstructed for the D6 permanent set `permD` (**proved**). -/
theorem fullObs_permD (d : ℕ) (hd2 : 2 ≤ d) (hd : 0 < d) (t : ℕ) :
    Icc 0 t ⊆ permD (pathP N d hd) (wC d t hd) := by
  classical
  intro i hi
  rcases Finset.mem_Icc.mp hi with ⟨h1, h2⟩
  by_cases hi0 : i = 0
  · subst hi0
    exact (ends_mem_PermOf _ _ _ _).1
  by_cases hit : i = t
  · subst hit
    exact (ends_mem_PermOf _ _ _ _).2
  · unfold permD PermOf
    refine mem_union_left _ (mem_union_right _ ?_)
    unfold missD
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ⟨⟨1, by omega⟩, ?_⟩⟩
    simp [pathP]

end Path4

/-! ## 4′. Permanent sets lie on the path -/

/-- `PermOf` lies in the path positions `[0, t]` when the missing-slot set does (**proved**). -/
theorem PermOf_subset_range {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : ℕ → V) {miss : Finset ℕ} {t : ℕ} (h : miss ⊆ range (t + 1)) :
    PermOf G v miss t ⊆ range (t + 1) := by
  intro x hx
  unfold PermOf at hx
  rcases mem_union.mp hx with hx | hx
  · rcases mem_union.mp hx with hx | hx
    · rcases mem_insert.mp hx with rfl | hx
      · exact mem_range.mpr (by omega)
      · rw [mem_singleton.mp hx]; exact mem_range.mpr (by omega)
    · exact h hx
  · exact (mem_filter.mp hx).1

theorem permD_subset_range {V : Type} [Fintype V] [DecidableEq V] (P : DirectedProblem V d) {t : ℕ}
    (w : Word d t) : permD P w ⊆ range (t + 1) := by
  apply PermOf_subset_range
  intro x hx
  have := mem_Icc.mp (Finset.filter_subset _ _ hx)
  exact mem_range.mpr (by omega)

theorem permBare_subset_range {V : Type} [Fintype V] [DecidableEq V] (P : DirectedProblem V d)
    {t : ℕ} (w : Word d t) : SCB25.permBare P w ⊆ range (t + 1) := by
  classical
  apply PermOf_subset_range
  intro x hx
  unfold SCB25.missBare at hx
  have := mem_Icc.mp (Finset.mem_filter.mp hx).1
  exact mem_range.mpr (by omega)

theorem zero_mem_permD {V : Type} [Fintype V] [DecidableEq V] (P : DirectedProblem V d) {t : ℕ}
    (w : Word d t) : 0 ∈ permD P w := (ends_mem_PermOf _ _ _ _).1

/-- At `t = 0` the permanent set is `{0}` (**proved**). -/
theorem permD_zero {V : Type} [Fintype V] [DecidableEq V] (P : DirectedProblem V d)
    (w : Word d 0) : permD P w = {0} := by
  apply Finset.Subset.antisymm
  · intro x hx
    have := mem_range.mp (permD_subset_range P w hx)
    rw [mem_singleton]; omega
  · rw [singleton_subset_iff]; exact zero_mem_permD P w

theorem permBare_zero {V : Type} [Fintype V] [DecidableEq V] (P : DirectedProblem V d)
    (w : Word d 0) : SCB25.permBare P w = {0} := by
  apply Finset.Subset.antisymm
  · intro x hx
    have := mem_range.mp (permBare_subset_range P w hx)
    rw [mem_singleton]; omega
  · rw [singleton_subset_iff]; exact (SCB25.mem_permBare_ends P w).1

/-! ## 5. The end-sentinel run wall -/

section Run

variable {K : PhiConst2} {hd : 0 < d} {t : ℕ} {δ : ℕ × ℕ × ℕ}

@[simp] theorem wallRun_tkind : (wallRun hd t δ).base.tkind = OKind.wall := rfl
@[simp] theorem wallRun_first : (wallRun hd t δ).base.first = 0 := rfl
@[simp] theorem wallRun_last : (wallRun hd t δ).base.last = t := rfl
@[simp] theorem wallRun_udeg : (wallRun hd t δ).base.udeg = δ := rfl
@[simp] theorem wallRun_term_s : (wallRun hd t δ).base.term.s = 0 := rfl
@[simp] theorem wallRun_term_e : (wallRun hd t δ).base.term.e = t := rfl

theorem wallRun_implicit : (wallRun hd t δ).base.implicitShape = false := by
  simp [IRec.implicitShape, wallRun]

/-- The padded span of the run wall is `[0, t + g − 1]` (**proved**). -/
theorem pad_wallRun : (wallRun hd t δ).base.pad K.toV1 = Icc 0 (t + K.g - 1) := by
  simp [IRec.pad, padIv, ell0, wallRun, IRec.first, IRec.last, recRun, PhiConst2.toV1]

/-- The cost of the run wall is `|δ| + 1` (κ1 = `|δ|`, κ3 = `μ + ℓ₀ − first = 1`) (**proved**). -/
theorem cost_wallRun : (wallRun hd t δ).base.cost K.toV1 = δ.1 + δ.2.1 + δ.2.2 + 1 := by
  simp [IRec.cost, wallRun, IRec.lCont, recRun, ell0, IRec.first]

/-- The `t = 0` sentinel has cost `1` (FIX-4) (**proved**). -/
theorem cost_sentW0 : (sentW0 hd).base.cost K.toV1 = 1 := by
  unfold sentW0
  rw [cost_wallRun]
  rfl

theorem wallRun_wins : (wallRun hd t δ).base.wins = ∅ := by simp [IRec.wins, wallRun]
theorem wallRun_tgts : (wallRun hd t δ).base.tgts = ∅ := by simp [IRec.tgts, wallRun]
theorem wallRun_forb : (wallRun hd t δ).base.forb = ∅ := by simp [IRec.forb, wallRun]

/-- **The run wall is v4-well-formed** (**proved**; needs `g ≥ 1`). -/
theorem wf4_wallRun (hg : 1 ≤ K.g) : WF4 K t (wallRun hd t δ) := by
  refine ⟨rfl, Or.inr rfl, Nat.zero_le _, by simp [wallRun], Nat.zero_le _, by simp [wallRun],
    ?_, ?_, by simp [wallRun], by simp [wallRun]⟩
  · intro h; rw [wallRun_implicit] at h; cases h
  · unfold SuppOK4
    rw [if_pos wallRun_tkind, pad_wallRun, wallRun_wins, wallRun_tgts]
    refine ⟨fun x hx => ?_, by simp⟩
    have := (mem_Icc.mp hx).2
    exact mem_range.mpr (by omega)

/-- **v3 cannot record the run wall** (`WF2` clause 2: `ℓ₀ ≤ first = 0` fails) (**proved**). -/
theorem not_wf2_wallRun : ¬ WF2 K t (wallRun hd t δ) := by
  intro h
  have := h.2.1
  simp [ell0] at this

/-- **The run wall passes the wall core v4** against any permanent set on the path that contains the
end `0` (**proved**). -/
theorem wallCore4_wallRun {Pi : Finset ℕ} (h0 : 0 ∈ Pi) (hPi : Pi ⊆ range (t + 1)) :
    WallCore4 K Pi (wallRun hd t δ) := by
  refine ⟨Nat.zero_le _, ⟨0, h0, le_rfl, Nat.zero_le _⟩, fun o _ h => ?_, fun o ho h => ?_,
    by simp [wallRun], fun o _ h => ?_⟩
  · simp at h
  · have := mem_range.mp (hPi ho)
    simp only [wallRun_term_e] at h
    omega
  · simp only [wallRun_first, wallRun_term_s] at h
    omega

/-- The empty placement is v4-valid (**proved**). -/
theorem pvalidR4_empty (filt : IRec2 d → IRec2 d → Prop) (Pi : Finset ℕ) :
    PValidR4 K id id filt Pi (∅ : Finset (IRec2 d)) (∅ : Finset (IRec2 d)) := by
  refine ⟨⟨⟨by simp, by simp, by simp, by simp, by simp, by simp, by simp, by simp, by simp, by simp,
    by simp, by simp, ?_⟩, by simp [SelfNarrow], by simp [ObsTests4]⟩, by simp, by simp⟩
  exact convRows_of_noOut fun x hx => by
    rw [mem_rowsOf] at hx
    obtain ⟨i, hi, -⟩ := hx
    simp at hi

/-- **The run wall alone is a v4-valid placement** against any permanent set on the path containing
`0`, for every filter that passes it (**proved**). -/
theorem pvalidR4_wallRun {Pi : Finset ℕ} (h0 : 0 ∈ Pi) (hPi : Pi ⊆ range (t + 1))
    (filt : IRec2 d → IRec2 d → Prop) (hf : filt (wallRun hd t δ) (wallRun hd t δ)) :
    PValidR4 K id id filt Pi {wallRun hd t δ} (∅ : Finset (IRec2 d)) := by
  have hW : ∀ i ∈ ({wallRun hd t δ} : Finset (IRec2 d)), i = wallRun hd t δ :=
    fun i hi => mem_singleton.mp hi
  refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩, by simp, by simp⟩
  · intro i hi j hj hij
    exact absurd ((hW i hi).trans (hW j hj).symm) hij
  · intro i hi j hj
    rw [hW i hi]
    simp only [id, wallRun_forb]
    exact disjoint_empty_right _
  · intro i hi r hr
    rw [hW i hi] at hr
    simp [wallRun] at hr
  · intro i hi a ha
    rw [hW i hi] at ha
    simp only [id, wallRun_tgts] at ha
    simp at ha
  · intro i hi h
    rw [hW i hi] at h
    simp only [id, wallRun_implicit] at h
    cases h
  · intro i hi j hj _
    rw [hW i hi, hW j hj]
    exact hf
  · intro i hi
    rw [hW i hi]
    simp [IRec2.rids, wallRun]
  · intro i hi j hj hij
    exact absurd ((hW i hi).trans (hW j hj).symm) hij
  · intro i hi j hj hij
    exact absurd ((hW i hi).trans (hW j hj).symm) hij
  · intro i hi j hj _
    exact (hW i hi).trans (hW j hj).symm
  · intro i hi q hq
    rw [hW i hi] at hq
    simp [wallRun] at hq
  · intro i hi q hq
    rw [hW i hi] at hq
    simp [wallRun] at hq
  · exact convRows_of_noOut fun x hx => by
      rw [mem_rowsOf] at hx
      obtain ⟨i, hi, hx⟩ := hx
      rw [hW i hi] at hx
      simp [wallRun] at hx
  · intro i hi q hq
    rw [hW i hi] at hq
    simp [wallRun] at hq
  · intro i hi
    rw [hW i hi]
    exact ⟨fun h => absurd rfl h, fun _ => wallCore4_wallRun h0 hPi⟩

/-- **The run generator** (a witness generator): the single original configuration `[.ob 0 t []]`,
decorated by the run wall with `u`-degree `δ`. -/
def GnRun (hd : 0 < d) (t : ℕ) (δ : ℕ × ℕ × ℕ) : UnivGen d :=
  ⟨{srcRun t}, fun _ => {wallRun hd t δ}⟩

/-- The obstacle-only configuration is its own final (no free word, potential `0`) (**proved**). -/
theorem srcRun_mem_finals (g t : ℕ) : some (srcRun (d := d) t) ∈ finals g (srcRun t) := by
  unfold finals
  simp [pot, srcRun, Item.free, Item.unf, exec]

/-- The run wall has generator provenance (**proved**). -/
theorem provGen_wallRun : ProvGen K (GnRun hd t δ) (wallRun hd t δ) := by
  refine ⟨srcRun t, mem_singleton_self _, srcRun t, srcRun_mem_finals K.g t, ?_⟩
  refine ⟨by simp [IRec.kDeg, wallRun, recRun], [], [], [], by simp, rfl, rfl, Or.inr ?_⟩
  exact ⟨0, t, [], rfl, rfl, rfl, rfl, Or.inr rfl⟩

/-- **The run wall is in the v4 universe of the run generator** (**proved**; needs `g ≥ 1`). -/
theorem mem_univ4_GnRun (hg : 1 ≤ K.g) : wallRun hd t δ ∈ univ4 K (GnRun hd t δ) t := by
  classical
  unfold univ4
  rw [mem_filter]
  refine ⟨?_, provGen_wallRun, wf4_wallRun hg⟩
  refine mem_biUnion.mpr ⟨srcRun t, mem_singleton_self _, mem_biUnion.mpr ⟨srcRun t, ?_, ?_⟩⟩
  · exact List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨_, srcRun_mem_finals K.g t, rfl⟩)
  · exact mem_singleton_self _

/-- The v4 universe of the run generator is exactly the run wall (**proved**; needs `g ≥ 1`). -/
theorem univ4_GnRun (hg : 1 ≤ K.g) : univ4 K (GnRun hd t δ) t = {wallRun hd t δ} := by
  classical
  apply Finset.Subset.antisymm
  · intro I hI
    unfold univ4 at hI
    rcases mem_biUnion.mp (mem_filter.mp hI).1 with ⟨_, _, hsrc⟩
    rcases mem_biUnion.mp hsrc with ⟨_, _, hf⟩
    exact hf
  · rw [singleton_subset_iff]
    exact mem_univ4_GnRun hg

/-- **FIX-4 (Z3) is satisfiable**: the run generator at `t = 0` with `δ = 0` meets `Z3Gen`
(**proved**). -/
theorem z3Gen_GnRun (hg : 1 ≤ K.g) : Z3Gen K (GnRun hd 0 (0, 0, 0)) hd :=
  univ4_GnRun hg

end Run

/-- **On a fully obstructed path the only wall core v4 is the whole path** (**proved**): if
`[0, t] ⊆ Π`, a v4-well-formed wall passing `WallCore4` has core `[0, t]`. -/
theorem wallCore4_full {K : PhiConst2} (hg : 1 ≤ K.g) {t : ℕ} {Pi : Finset ℕ}
    (hPi : Icc 0 t ⊆ Pi) {I : IRec2 d} (hwf : WF4 K t I) (hc : WallCore4 K Pi I) :
    I.base.term.s = 0 ∧ I.base.term.e = t := by
  have hle : I.base.term.e ≤ t := hwf.last_le hg
  obtain ⟨hse, -, hl, hr, -, -⟩ := hc
  constructor
  · by_contra hs
    exact hl (I.base.term.s - 1) (hPi (mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩)) ⟨by omega, by omega⟩
  · by_contra he
    exact hr (I.base.term.e + 1) (hPi (mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩)) ⟨by omega, by omega⟩

/-- **At most one recorded piece of a v4-valid placement overhangs the terminal** (**proved**;
COMP-T14 §3 RD4 row and §8 risk 3, site clipping): an overhanging padded span contains `t` (its last
specified position is `≤ t`), so two of them meet, against (V1). -/
theorem overhang_unique4 {K : PhiConst2} (hg : 1 ≤ K.g) {t : ℕ} {filt : IRec2 d → IRec2 d → Prop}
    {Pi : Finset ℕ} {R : Finset (IRec2 d)} (hwf : ∀ I ∈ R, WF4 K t I) (hv : ValidR4 K id filt Pi R)
    {I J : IRec2 d} (hI : I ∈ R) (hJ : J ∈ R) (hIo : ¬ I.base.pad K.toV1 ⊆ range (t + 1))
    (hJo : ¬ J.base.pad K.toV1 ⊆ range (t + 1)) : I = J := by
  have key : ∀ L ∈ R, ¬ L.base.pad K.toV1 ⊆ range (t + 1) → t ∈ L.base.pad K.toV1 := by
    intro L hL hLo
    have hle := (hwf L hL).last_le hg
    have hfl := (hwf L hL).2.2.1
    obtain ⟨x, hx, hxt⟩ := Finset.not_subset.mp hLo
    have hxt' : t < x := by rw [mem_range] at hxt; omega
    unfold IRec.pad padIv at hx ⊢
    rw [mem_Icc] at hx ⊢
    unfold ell0 at hx ⊢
    omega
  by_contra hne
  exact Finset.disjoint_left.mp (hv.1.1 I hI J hJ hne) (key I hI hIo) (key J hJ hJo)

/-! ## 6. The trivial value bundle -/

/-- **The trivial value bundle** (pattern of the root `RD4L.vals_witness_proof`): all word and row
factors `1`, no runs, no (A20) multiplicity, every filter passes, all codes `0`. -/
noncomputable def valsOne (m t : ℕ) (Hd Tag V : Type) : Vals3.Vals d m t Hd Tag V where
  base :=
    { Beta := Unit
      βLaw := fun _ => 1
      wordVal := fun _ _ _ _ _ => 1
      rowVal := fun _ _ _ _ _ _ => 1
      uZ := fun _ _ _ _ => 0
      rdEnc := fun _ _ _ => 0
      emEnc := fun _ _ _ => 0
      dem := fun _ _ _ _ => 0
      oth := fun _ _ _ _ => 0
      filt := fun _ _ _ _ => True
      foreP := fun _ _ _ => 1
      WenvP := fun _ _ _ _ => 0
      BslP := fun _ _ _ => 1
      lP := fun _ _ _ => 0
      coefDP := fun _ _ _ => 0
      coefSP := fun _ _ _ _ => 0 }
  coefW := fun _ _ _ _ => 1
  multW := fun _ _ _ _ _ => 1
  runs := fun _ _ => []
  spin := fun _ => ∅

end CritFPTAS.SC.Phi
