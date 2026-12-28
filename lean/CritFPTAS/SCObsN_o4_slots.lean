import CritFPTAS.SCObsDefsPlan

/-!
# SC-OBS (obligation `scobs`): node `o4_slots` (node file, sorry-free)

Round-1 parallel proving plan (report `formalization/reports/SCOBS-design.md` §11, §12.o4_slots).
Frozen statement: `SCObsSubNodes.lean:77` (`CritFPTAS.SCObs.o4_slots : O4SlotsStmt`), proposition
`O4SlotsStmt` in the sorry-free `SCObsDefsPlan.lean:273`. May assume: none.

Source (observations.md §2: "Use the ordered recursion from (C5)"; report §4.3 O4-PATH): the
ordered paths `u → j` of `SCGen.opaths` are the live slot words of the ordered-deletion tree whose
node vertex is `j`, and the product of the node occupancies along a path is the product of `opOcc`
over the nonempty prefixes of its word.

Proof. Generalise the fuel: for every `N` and every node `(T, i)` that is alive (`i ∈ T`) and
whose descendants all have at most `d` slots (`o4_slots_Good`),
`Σ_{Γ ∈ opathsN N T i j} ∏_{h} p^{T_h}(v_h) = F_N(T, i)`, with
`F_N(T, i) = Σ_{n<N} Σ_{|f|=n} [f hits j] ∏_{m<n} opOcc(f↾(m+1))` (`o4_slots_fuel`).  No fuel
monotonicity is needed: both sides carry the same fuel `N`, and the statement is the case
`N = |R| + 1`.  Both sides satisfy the same one-step recursion over the kids
`kids (T − i) (ord T i)` (`o4_slots_F_succ`, by splitting a word as `k :: t`, `Fin.cons`):
`F_{N+1}(T, i) = Σ_{p ∈ kids} (1 − vac_p) F_N(p) + [i = j]`, and for `i = j` the kid terms vanish
(a kid's set misses `i`, and descents stay inside their root set, `SCGen.opState_inv`).  At most
`d` kids exist at every node (`SCGen.opState_len_le` at the root, inherited by the kids), so the
sum over `k : Fin d` is the full list sum (`o4_slots_sum_pad`).  Finally `hcOcc = 1 − vacf` at
`b ≥ 0` on alive nodes (`o4_slots_hcOcc_eq`: `SCClock.hcOcc_eq`, `SCGen.Zf_delete`).

Main theorem `CritFPTAS.SCObs.N.o4_slots` (§11.2 convention); `N.o4_slots_proof` is the same
theorem under the name requested by the prover task. Both have type `O4SlotsStmt` (verbatim).
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace CritFPTAS.SCObs.N

open Finset SimpleGraph SCClock

section o4slots

variable {V : Type*} [DecidableEq V] {H : SimpleGraph V} [DecidableRel H.Adj]

/-! ### Words: splitting off the first letter, padding a short list -/

/-- Sums over words of length `n + 1` split off the first letter (pattern
`CritFPTAS.list_prod_ofFn_sum`, `AHHit.lean`). -/
theorem o4_slots_sum_succ {d n : ℕ} (Φ : (Fin (n + 1) → Fin d) → ℝ) :
    ∑ f : Fin (n + 1) → Fin d, Φ f = ∑ k : Fin d, ∑ t : Fin n → Fin d, Φ (Fin.cons k t) := by
  rw [← (Fin.consEquiv fun _ : Fin (n + 1) => Fin d).sum_comp, Fintype.sum_prod_type]
  rfl

/-- Padding a short list by zeros (the sum version of `SCGen.prod_fin_pad`). -/
theorem o4_slots_sum_pad {α : Type*} (g : α → ℝ) (L : List α) {k : ℕ} (hk : L.length ≤ k) :
    ∑ i : Fin k, ((L[(i : ℕ)]?).map g).getD 0 = (L.map g).sum := by
  induction L generalizing k with
  | nil => simp
  | cons a L ih =>
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by simp at hk; omega⟩
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, List.getElem?_cons_zero, Fin.val_succ, List.getElem?_cons_succ,
      List.map_cons, List.sum_cons]
    rw [ih (by simp at hk; omega)]
    rfl

/-! ### The ordered-deletion tree one slot down -/

/-- One slot down from the root. -/
theorem o4_slots_opState_cons {d : ℕ} (ord : Finset V → V → List V) (T : Finset V) (i : V)
    (k : Fin d) (γ : List (Fin d)) :
    SCGen.opState ord (T, i) (k :: γ) =
      ((SCGen.kids (T.erase i) (ord T i))[(k : ℕ)]?).bind (fun p => SCGen.opState ord p γ) := by
  simp only [SCGen.opState]
  cases (SCGen.kids (T.erase i) (ord T i))[(k : ℕ)]? <;> rfl

theorem o4_slots_opHit_nil {d : ℕ} (ord : Finset V → V → List V) (T : Finset V) (i j : V) :
    opHit ord T i ([] : List (Fin d)) j ↔ i = j := by
  simp [opHit, SCGen.opState]

theorem o4_slots_opHit_cons {d : ℕ} (ord : Finset V → V → List V) (T : Finset V) (i : V)
    (k : Fin d) (γ : List (Fin d)) (j : V) :
    opHit ord T i (k :: γ) j ↔ ∃ p, (SCGen.kids (T.erase i) (ord T i))[(k : ℕ)]? = some p ∧
      opHit ord p.1 p.2 γ j := by
  unfold opHit
  rw [o4_slots_opState_cons]
  constructor
  · rintro ⟨q, hq, hqj⟩
    obtain ⟨p, hp, hpq⟩ := Option.bind_eq_some_iff.1 hq
    exact ⟨p, hp, q, hpq, hqj⟩
  · rintro ⟨p, hp, q, hpq, hqj⟩
    exact ⟨q, Option.bind_eq_some_iff.2 ⟨p, hp, hpq⟩, hqj⟩

theorem o4_slots_opOcc_nil {d : ℕ} (b : V → ℝ) (ord : Finset V → V → List V) (T : Finset V)
    (i : V) : opOcc H b ord T i ([] : List (Fin d)) = 1 - SCGen.vacf H b T i := by
  simp [opOcc, SCGen.opZ, SCGen.opState]

theorem o4_slots_opOcc_cons {d : ℕ} (b : V → ℝ) (ord : Finset V → V → List V) (T : Finset V)
    (i : V) (k : Fin d) (γ : List (Fin d)) {p : Finset V × V}
    (hc : (SCGen.kids (T.erase i) (ord T i))[(k : ℕ)]? = some p) :
    opOcc H b ord T i (k :: γ) = opOcc H b ord p.1 p.2 γ := by
  unfold opOcc SCGen.opZ
  rw [o4_slots_opState_cons, hc, Option.bind_some]

/-- A node whose set misses `j` never reaches `j` (descents stay inside the root set). -/
theorem o4_slots_not_hit {d : ℕ} {ord : Finset V → V → List V} (hord : SCGen.IsSlotOrder H ord)
    {T : Finset V} {i j : V} (hi : i ∈ T) (hj : j ∉ T) (γ : List (Fin d)) :
    ¬ opHit ord T i γ j := by
  rintro ⟨q, hq, rfl⟩
  obtain ⟨h1, h2⟩ := SCGen.opState_inv hord γ (T, i) q hi hq
  exact hj (h2 h1)

/-! ### The induction invariant -/

/-- The invariant of the fuel induction: the node `(T, i)` is alive and every node of the
ordered-deletion tree below it (itself included) has at most `d` slots. -/
def o4_slots_Good (ord : Finset V → V → List V) (d : ℕ) (T : Finset V) (i : V) : Prop :=
  i ∈ T ∧ ∀ (γ : List (Fin d)) (q : Finset V × V), SCGen.opState ord (T, i) γ = some q →
    (ord q.1 q.2).length ≤ d

theorem o4_slots_good_len {d : ℕ} {ord : Finset V → V → List V} {T : Finset V} {i : V}
    (hG : o4_slots_Good ord d T i) : (SCGen.kids (T.erase i) (ord T i)).length ≤ d := by
  rw [SCGen.length_kids]
  exact hG.2 [] (T, i) rfl

/-- The invariant passes to every kid. -/
theorem o4_slots_good_kid {d : ℕ} {ord : Finset V → V → List V} (hord : SCGen.IsSlotOrder H ord)
    {T : Finset V} {i : V} (hG : o4_slots_Good ord d T i) {p : Finset V × V}
    (hp : p ∈ SCGen.kids (T.erase i) (ord T i)) : o4_slots_Good ord d p.1 p.2 := by
  obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 hp
  have hlt : n < d := lt_of_lt_of_le (List.getElem?_eq_some_iff.1 hn).1 (o4_slots_good_len hG)
  refine ⟨SCGen.kids_root_mem (fun x hx => ?_) (hord T i).1 hp, fun γ q hq => ?_⟩
  · have := ((hord T i).2 x).1 hx
    exact mem_erase.2 ⟨this.2.1, this.1⟩
  · refine hG.2 ((⟨n, hlt⟩ : Fin d) :: γ) q ?_
    rw [o4_slots_opState_cons]
    simp only [hn, Option.bind_some]
    exact hq

/-- `hcOcc = 1 − vacf` on an alive node at real activities `b ≥ 0`. -/
theorem o4_slots_hcOcc_eq {b : V → ℝ} (hb : ∀ v, 0 ≤ b v) {T : Finset V} {v : V} (hv : v ∈ T) :
    hcOcc H b T v = 1 - SCGen.vacf H b T v := by
  have hZ : SCGen.Zf H b T ≠ 0 := (lt_of_lt_of_le one_pos (SCGen.one_le_Zf hb T)).ne'
  have e : ∀ S, SCClock.Zw H b S = SCGen.Zf H b S := fun _ => rfl
  rw [hcOcc_eq hb hv, e, e, SCGen.vacf, eq_sub_iff_add_eq, ← add_div,
    div_eq_one_iff_eq hZ, SCGen.Zf_delete b hv]
  ring

/-! ### The right side as a recursion over the kids -/

open Classical in
/-- The weight of the word `f` from the node `(T, i)`: the product of the occupancies of its
nonempty prefixes if it hits `j`, else `0` (the summand of `O4SlotsStmt`). -/
def o4_slots_X (H : SimpleGraph V) [DecidableRel H.Adj] (b : V → ℝ)
    (ord : Finset V → V → List V) (T : Finset V) (i j : V) {d n : ℕ} (f : Fin n → Fin d) : ℝ :=
  if opHit ord T i (List.ofFn f) j then
    ∏ m ∈ range n, opOcc H b ord T i ((List.ofFn f).take (m + 1)) else 0

/-- The right side of `O4SlotsStmt` at the node `(T, i)` and fuel `N`. -/
def o4_slots_F (H : SimpleGraph V) [DecidableRel H.Adj] (b : V → ℝ)
    (ord : Finset V → V → List V) (T : Finset V) (i j : V) (d N : ℕ) : ℝ :=
  ∑ n ∈ range N, ∑ f : Fin n → Fin d, o4_slots_X H b ord T i j f

theorem o4_slots_X_cons (b : V → ℝ) (ord : Finset V → V → List V) (T : Finset V) (i j : V)
    {d n : ℕ} (k : Fin d) (t : Fin n → Fin d) :
    o4_slots_X H b ord T i j (Fin.cons k t : Fin (n + 1) → Fin d) =
      (((SCGen.kids (T.erase i) (ord T i))[(k : ℕ)]?).map
        (fun p => (1 - SCGen.vacf H b p.1 p.2) * o4_slots_X H b ord p.1 p.2 j t)).getD 0 := by
  unfold o4_slots_X
  rw [List.ofFn_cons]
  cases hc : (SCGen.kids (T.erase i) (ord T i))[(k : ℕ)]? with
  | none =>
    rw [if_neg]
    · rfl
    · rw [o4_slots_opHit_cons, hc]; simp
  | some p =>
    have hhit : opHit ord T i (k :: List.ofFn t) j ↔ opHit ord p.1 p.2 (List.ofFn t) j := by
      rw [o4_slots_opHit_cons, hc]; simp
    simp only [Option.map_some, Option.getD_some]
    by_cases h : opHit ord p.1 p.2 (List.ofFn t) j
    · rw [if_pos (hhit.2 h), if_pos h, Finset.prod_range_succ']
      have h0 : opOcc H b ord T i ((k :: List.ofFn t).take (0 + 1)) =
          1 - SCGen.vacf H b p.1 p.2 := by
        rw [List.take_succ_cons, List.take_zero, o4_slots_opOcc_cons b ord T i k [] hc,
          o4_slots_opOcc_nil]
      have hs : ∀ m : ℕ, opOcc H b ord T i ((k :: List.ofFn t).take (m + 1 + 1)) =
          opOcc H b ord p.1 p.2 ((List.ofFn t).take (m + 1)) := fun m => by
        rw [List.take_succ_cons, o4_slots_opOcc_cons b ord T i k _ hc]
      rw [h0]
      simp_rw [hs]
      ring
    · rw [if_neg (fun h' => h (hhit.1 h')), if_neg h, mul_zero]

/-- The one-step recursion of the right side over the kids. -/
theorem o4_slots_F_succ (b : V → ℝ) (ord : Finset V → V → List V) (T : Finset V) (i j : V)
    {d : ℕ} (hlen : (SCGen.kids (T.erase i) (ord T i)).length ≤ d) (N : ℕ) :
    o4_slots_F H b ord T i j d (N + 1) =
      ((SCGen.kids (T.erase i) (ord T i)).map
        (fun p => (1 - SCGen.vacf H b p.1 p.2) * o4_slots_F H b ord p.1 p.2 j d N)).sum +
      (if i = j then 1 else 0) := by
  unfold o4_slots_F
  rw [Finset.sum_range_succ']
  congr 1
  · simp_rw [o4_slots_sum_succ, o4_slots_X_cons]
    rw [Finset.sum_comm, ← o4_slots_sum_pad _ _ hlen]
    refine Finset.sum_congr rfl fun k _ => ?_
    cases (SCGen.kids (T.erase i) (ord T i))[(k : ℕ)]? with
    | none => simp
    | some p => simp [Finset.mul_sum]
  · simp [o4_slots_X, o4_slots_opHit_nil]

/-! ### The fuel induction -/

/-- **O4-SLOTS at fuel `N`** from any node satisfying the invariant. -/
theorem o4_slots_fuel {b : V → ℝ} (hb : ∀ v, 0 ≤ b v) {ord : Finset V → V → List V}
    (hord : SCGen.IsSlotOrder H ord) (j : V) {d : ℕ} (N : ℕ) :
    ∀ (T : Finset V) (i : V), o4_slots_Good ord d T i →
      ((SCGen.opathsN ord N T i j).map
          (fun Γ => (Γ.map (fun p => hcOcc H b p.1 p.2)).prod)).sum =
        o4_slots_F H b ord T i j d N := by
  induction N with
  | zero => intro T i _; simp [SCGen.opathsN, o4_slots_F]
  | succ N ih =>
    intro T i hG
    rw [o4_slots_F_succ b ord T i j (o4_slots_good_len hG), SCGen.opathsN]
    by_cases hij : i = j
    · rw [if_pos hij, if_pos hij]
      have h0 : ((SCGen.kids (T.erase i) (ord T i)).map
          (fun p => (1 - SCGen.vacf H b p.1 p.2) * o4_slots_F H b ord p.1 p.2 j d N)).sum = 0 := by
        refine List.sum_eq_zero fun x hx => ?_
        obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
        have hpi : p.2 ∈ p.1 := (o4_slots_good_kid hord hG hp).1
        have hj : j ∉ p.1 := fun h => (mem_erase.1 ((SCGen.mem_kids hp).1 h)).1 hij.symm
        have hF : o4_slots_F H b ord p.1 p.2 j d N = 0 := by
          unfold o4_slots_F
          refine Finset.sum_eq_zero fun n _ => Finset.sum_eq_zero fun f _ => ?_
          unfold o4_slots_X
          rw [if_neg (o4_slots_not_hit hord hpi hj _)]
        rw [hF, mul_zero]
      rw [h0]
      simp
    · rw [if_neg hij, if_neg hij, add_zero, SCGen.sum_map_flatMap]
      congr 1
      refine List.map_congr_left fun p hp => ?_
      have hGp := o4_slots_good_kid hord hG hp
      rw [List.map_map]
      have e : ((fun Γ : List (Finset V × V) => (Γ.map (fun q => hcOcc H b q.1 q.2)).prod) ∘
          (fun γ => p :: γ)) =
          (fun γ => hcOcc H b p.1 p.2 * (γ.map (fun q => hcOcc H b q.1 q.2)).prod) := by
        funext γ
        simp
      rw [e, List.sum_map_mul_left, ih p.1 p.2 hGp, o4_slots_hcOcc_eq hb hGp.1]

end o4slots

/-! ### The node -/

/-- **O4-SLOTS** (observations.md §2: "Use the ordered recursion from (C5)"; report §4.3
O4-PATH): ordered paths of `SCGen.opaths` are the live slot words of the ordered-deletion tree, and
the product of the node occupancies along a path is the product of `opOcc` over the nonempty
prefixes of its word. -/
theorem o4_slots : O4SlotsStmt := by
  intro d V _ _ H _ hdeg b hb ord hord R u hu hroot j
  exact o4_slots_fuel hb hord j (R.card + 1) R u
    ⟨hu, fun γ q hq => SCGen.opState_len_le hord hdeg R u hroot γ q hq⟩

/-- The same theorem under the name requested by the prover task. -/
theorem o4_slots_proof : O4SlotsStmt := o4_slots

end CritFPTAS.SCObs.N
