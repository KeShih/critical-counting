import CritFPTAS.AHReadTable
import CritFPTAS.AHHit

/-!
# APPROXHYP milestone M2: the table side of the readout on `readTable` (M0 handoff items)

Design: `formalization/reports/AHM2-design.md` §3 (nodes LABK, REVHIT); `APPROXHYP-design.md`
§6.6.2 handoff item 3 ("a label kernel for the whole `readTable` … It needs
`LabKernel.ofLabeled (reqLabeled …)` on the request trials, a one-point label on the other
trials, and the dummy copies (transport by `dummyTable_append_*`)").

Sources:

* `proof/packets.md:15`: "If the tuples have identical address lists, take the conditional mixture
  for the string given the list. The matrices can use this mixture, or separate the trial outcomes by
  public labels."
* `proof/packets.md:3`: "Treat the terminal as having a dummy departure. For `t>0`, it can be
  processed immediately after the last real departure at the same step, using a fresh block of
  trials, obtaining its site and incoming edge from that letter. In strict-past queries at this
  point supply the last real departure directly."
* `proof/readout.md:17–21` (R17): "The public trial at **every** departure chooses a simple reverse
  graph path starting there, giving each individual path of length `1 ≤ b ≤ H` mass
  `q_b = c q^b d^{-b}` … Read its `b` earlier labels, verifying the outgoing steps leading to the
  current site. On a simple path just one trajectory at each available length passes, namely that
  consecutive suffix."

## The trials of `readTable` (`AHReadTable`; `readTable_k = 12`)

`readTable = readBase ⊕ dummyTable readBase`, `readBase = rev ⊕ req ⊕ req ⊕ req ⊕ req ⊕ ballRead`
(left-nested `PublicTable.append`): index `0` is the reverse trial (R17), `1, …, 4` the four request
copies (one per kind, design §4.1 item 5), `5` the deterministic read; `6, …, 11` are the dummy
copies of `0, …, 5` (`dummyTable` keeps the trial index).

## Definitions (all sorry-free)

* `rdRevIdx`, `rdDumRevIdx`, `rdReqIdx`, `rdDumReqIdx` — the trial indices above.
* `revHitBase`, `revHitDummy`, `revHits` — the **hit length** of the reverse trial at every
  chronological time `τ ∈ [0, t]` (`τ = t` the terminal dummy): `b ≥ 1` iff the drawn tuple passes
  the record test `revVerified` of (R17) and has `b + 1` entries (`0` = no hit), clamped to `H`.
  By `revTable_unique_hit` / `dummyRev_unique_hit` (T2/T7, formal) a hit of length `b` is exactly a
  draw of the actual reversed suffix of length `b`.
* `revHitLaw` — the law `q_b = c κ^b d^{-b}` (`1 ≤ b ≤ min(τ, H)`) of the hit length at time `τ`.
* `readLabKernel` — **the readTable-wide label kernel**: the label of a joint draw is the tuple of
  the `8` request strings (`4` base copies, `4` dummy copies); its conditional law given the drawn
  address lists is the product of the conditional laws `condW (reqLabeled P B Q)` of the
  pushforward (`AHReqTable`), at the dummy departure context for the dummy copies (`dummyTable`:
  time `t+1`, arrival `some c`, site `dummyTarget p c ℓ`), and the point mass on the empty string
  when the dummy has no terminal.  The other trials carry no label.

The node statements about these objects (REVHIT, LABK) are in `AHRDNodes.lean`.
-/

namespace CritFPTAS.AH

open Finset

section TableSide

variable {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}

/-- The base reverse trial (R17) of `readTable` (index `0`). -/
def rdRevIdx (P : DirectedProblem V d) (H : ℕ) (κ c : ℚ) (B Q r₁ : ℕ) :
    Fin (readTable P H κ c B Q r₁).k :=
  ⟨0, by rw [readTable_k]; omega⟩

/-- The dummy copy of the reverse trial (index `6`). -/
def rdDumRevIdx (P : DirectedProblem V d) (H : ℕ) (κ c : ℚ) (B Q r₁ : ℕ) :
    Fin (readTable P H κ c B Q r₁).k :=
  ⟨6, by rw [readTable_k]; omega⟩

/-- The base request copy `i` (indices `1, …, 4`). -/
def rdReqIdx (P : DirectedProblem V d) (H : ℕ) (κ c : ℚ) (B Q r₁ : ℕ) (i : Fin 4) :
    Fin (readTable P H κ c B Q r₁).k :=
  ⟨1 + i, by rw [readTable_k]; omega⟩

/-- The dummy request copy `i` (indices `7, …, 10`). -/
def rdDumReqIdx (P : DirectedProblem V d) (H : ℕ) (κ c : ℚ) (B Q r₁ : ℕ) (i : Fin 4) :
    Fin (readTable P H κ c B Q r₁).k :=
  ⟨7 + i, by rw [readTable_k]; omega⟩

open Classical in
/-- The hit length of the base reverse trial at the departure with word index `j` (`j = 0` the most
recent): `|T| − 1` if the drawn tuple `T` passes the record test of (R17) at that departure, else
`0` (and `0` at a dead history). -/
noncomputable def revHitBase (P : DirectedProblem V d) (H : ℕ) (κ c : ℚ) (B Q r₁ : ℕ) {t : ℕ}
    (w : Word d t) (D : Fin t → Fin (readTable P H κ c B Q r₁).k → List V) (j : Fin t) : ℕ :=
  match P.run (stepHist t w j).2 with
  | some st =>
    if revVerified P st.pred (P.report (stepHist t w j).2 (D j) (rdRevIdx P H κ c B Q r₁))
    then (D j (rdRevIdx P H κ c B Q r₁)).length - 1 else 0
  | none => 0

open Classical in
/-- The hit length of the dummy reverse trial, read at the last real departure (word index `0`)
with the terminal's incoming dart `some cur` and the report patched with the last move type
(`proof/packets.md:3`, "supply the last real departure directly"; `AHDummy.dummyRev_unique_hit`).
`0` at level `0` (no departure). -/
noncomputable def revHitDummy (P : DirectedProblem V d) (H : ℕ) (κ c : ℚ) (B Q r₁ : ℕ) :
    {t : ℕ} → Word d t → (Fin t → Fin (readTable P H κ c B Q r₁).k → List V) → ℕ
  | 0, _, _ => 0
  | t + 1, w, D =>
    match P.run (stepHist (t + 1) w 0).2 with
    | some st =>
      if revVerified P (some st.cur) (patchReport st.pred st.cur (w 0)
          (P.report (stepHist (t + 1) w 0).2 (D 0) (rdDumRevIdx P H κ c B Q r₁)))
      then (D 0 (rdDumRevIdx P H κ c B Q r₁)).length - 1 else 0
    | none => 0

/-- **The hit lengths of the reverse trials** at the chronological times `τ ∈ [0, t]`: the base
trial of the departure `τ` (word index `t − 1 − τ`) for `τ < t`, the dummy trial for the terminal
`τ = t`; clamped to `[0, H]`. -/
noncomputable def revHits (P : DirectedProblem V d) (H : ℕ) (κ c : ℚ) (B Q r₁ : ℕ) {t : ℕ}
    (w : Word d t) (D : Fin t → Fin (readTable P H κ c B Q r₁).k → List V) :
    Fin (t + 1) → Fin (H + 1) :=
  fun τ => ⟨min (if h : (τ : ℕ) < t then revHitBase P H κ c B Q r₁ w D (Fin.rev ⟨τ, h⟩)
    else revHitDummy P H κ c B Q r₁ w D) H, Nat.lt_succ_of_le (min_le_right _ _)⟩

end TableSide

/-- The (R17) mass of one reverse path of length `b`: `q_b = c κ^b d^{-b}`. -/
noncomputable def qRev (d : ℕ) (κ c : ℚ) (b : ℕ) : ℝ := (c : ℝ) * (κ : ℝ) ^ b / (d : ℝ) ^ b

/-- **The law of the hit length** at the chronological time `τ` (`proof/readout.md:21`; T2): a hit
of length `b` has probability `q_b` for `1 ≤ b ≤ min(τ, H)` and `0` beyond; no hit (`b = 0`) has
the remaining mass. -/
noncomputable def revHitLaw (d H : ℕ) (κ c : ℚ) (τ : ℕ) (b : Fin (H + 1)) : ℝ :=
  if (b : ℕ) = 0 then 1 - ∑ b' ∈ Finset.Icc 1 (min τ H), qRev d κ c b'
  else if (b : ℕ) ≤ τ then qRev d κ c b else 0

/-! ## The readTable-wide label kernel -/

/-- The empty request string (the label of an empty or absent request trial). -/
def reqLab0 (Q d : ℕ) : ReqLab Q d := ⟨0, fun i => Fin.elim0 i⟩

section LabelKernel

variable {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}

/-- The conditional weight of the string `x` given the drawn list `T` at a base request trial
(the conditional mixture of `proof/packets.md:15`; `AHReqTable.condW`). -/
noncomputable def rdReqW (P : DirectedProblem V d) (B Q t : ℕ) (p : Option V) (c : V)
    (ℓ : Letter d) (T : List V) (x : ReqLab Q d) : ℝ :=
  condW (reqLabeled P B Q) t p c ℓ (fun _ => T) (fun _ => x)

open Classical in
/-- The conditional weight of the string `x` given the drawn list `T` at a dummy request trial: the
base weight at the terminal departure context (`dummyTable`), and the point mass on the empty
string if there is no terminal. -/
noncomputable def rdDumReqW (P : DirectedProblem V d) (B Q t : ℕ) (p : Option V) (c : V)
    (ℓ : Letter d) (T : List V) (x : ReqLab Q d) : ℝ :=
  match dummyTarget P p c ℓ with
  | some u => condW (reqLabeled P B Q) (t + 1) (some c) u ℓ (fun _ => T) (fun _ => x)
  | none => if x = reqLab0 Q d then 1 else 0

/-- The per-trial conditional label weights of the `8` request trials (`4` base, `4` dummy). -/
noncomputable def rdLabW (P : DirectedProblem V d) (H : ℕ) (κ c : ℚ) (B Q r₁ : ℕ) (t : ℕ)
    (p : Option V) (c' : V) (ℓ : Letter d) (T : Fin (readTable P H κ c B Q r₁).k → List V) :
    Fin (4 + 4) → ReqLab Q d → ℝ :=
  Fin.addCases (fun i => rdReqW P B Q t p c' ℓ (T (rdReqIdx P H κ c B Q r₁ i)))
    (fun i => rdDumReqW P B Q t p c' ℓ (T (rdDumReqIdx P H κ c B Q r₁ i)))

/-- A product of sub-probability vectors is a sub-probability vector. -/
theorem sum_prod_le_one {n : ℕ} {L : Type*} [Fintype L] (g : Fin n → L → ℝ)
    (h0 : ∀ i l, 0 ≤ g i l) (h1 : ∀ i, ∑ l, g i l ≤ 1) :
    ∑ x : Fin n → L, ∏ i, g i (x i) ≤ 1 := by
  rw [← Fintype.prod_sum (fun i l => g i l)]
  exact Finset.prod_le_one₀ (fun i _ => Finset.sum_nonneg fun l _ => h0 i l) (fun i _ => h1 i)

theorem rdReqW_nonneg (P : DirectedProblem V d) (B Q t : ℕ) (p : Option V) (c : V)
    (ℓ : Letter d) (T : List V) (x : ReqLab Q d) : 0 ≤ rdReqW P B Q t p c ℓ T x :=
  condW_nonneg _ _ _ _ _ _ _

theorem sum_rdReqW_le (P : DirectedProblem V d) (B Q t : ℕ) (p : Option V) (c : V)
    (ℓ : Letter d) (T : List V) : ∑ x, rdReqW P B Q t p c ℓ T x ≤ 1 := by
  have h := sum_condW_le (reqLabeled P B Q) t p c ℓ (fun _ => T)
  have e : ∑ x : Fin (reqLabeled P B Q).k → (reqLabeled P B Q).Lab,
      condW (reqLabeled P B Q) t p c ℓ (fun _ => T) x =
      ∑ x : ReqLab Q d, condW (reqLabeled P B Q) t p c ℓ (fun _ => T) (fun _ => x) :=
    Fintype.sum_equiv (Equiv.funUnique (Fin 1) (ReqLab Q d)) _ _ (fun x => by
      congr 1
      funext i
      exact congrArg x (Subsingleton.elim i default))
  rw [e] at h
  exact h

theorem rdDumReqW_nonneg (P : DirectedProblem V d) (B Q t : ℕ) (p : Option V) (c : V)
    (ℓ : Letter d) (T : List V) (x : ReqLab Q d) : 0 ≤ rdDumReqW P B Q t p c ℓ T x := by
  unfold rdDumReqW
  split
  · exact condW_nonneg _ _ _ _ _ _ _
  · split_ifs <;> norm_num

theorem sum_rdDumReqW_le (P : DirectedProblem V d) (B Q t : ℕ) (p : Option V) (c : V)
    (ℓ : Letter d) (T : List V) : ∑ x, rdDumReqW P B Q t p c ℓ T x ≤ 1 := by
  unfold rdDumReqW
  split
  · exact sum_rdReqW_le P B Q (t + 1) _ _ ℓ T
  · rw [Finset.sum_ite_eq']
    simp

/-- **The readTable-wide label kernel** (LABK; `proof/packets.md:15`; design §6.6.2 handoff 3):
the step label is the tuple of the `8` request strings; given the joint draw `T`, its law is the
product of the conditional string laws of the request trials (`condW` of the pushforward
`reqLabeled`; dummy copies at the terminal context).  Dead departures draw the empty strings. -/
noncomputable def readLabKernel (P : DirectedProblem V d) (H : ℕ) (κ c : ℚ) (B Q r₁ : ℕ) :
    LabKernel V d (readTable P H κ c B Q r₁).k where
  Lab := Fin (4 + 4) → ReqLab Q d
  x₀ := fun _ => reqLab0 Q d
  cw := fun t p c' ℓ T x => ∏ i, rdLabW P H κ c B Q r₁ t p c' ℓ T i (x i)
  cw_nonneg := by
    intro t p c' ℓ T x
    refine Finset.prod_nonneg fun i _ => ?_
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simp only [rdLabW, Fin.addCases_left]
      exact rdReqW_nonneg _ _ _ _ _ _ _ _ _
    · simp only [rdLabW, Fin.addCases_right]
      exact rdDumReqW_nonneg _ _ _ _ _ _ _ _ _
  cw_sum_le := by
    intro t p c' ℓ T
    refine sum_prod_le_one _ (fun i l => ?_) (fun i => ?_)
    · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · simp only [rdLabW, Fin.addCases_left]
        exact rdReqW_nonneg _ _ _ _ _ _ _ _ _
      · simp only [rdLabW, Fin.addCases_right]
        exact rdDumReqW_nonneg _ _ _ _ _ _ _ _ _
    · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · simp only [rdLabW, Fin.addCases_left]
        exact sum_rdReqW_le _ _ _ _ _ _ _ _
      · simp only [rdLabW, Fin.addCases_right]
        exact sum_rdDumReqW_le _ _ _ _ _ _ _ _

end LabelKernel

end CritFPTAS.AH
