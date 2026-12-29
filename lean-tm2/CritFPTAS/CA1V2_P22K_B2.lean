import CritFPTAS.CA1V2_P22K_I

/-!
# CA-1 v2, P22K. PieceB: depth bound and contraction modulo the retained ideal

Target: `P22.K.PieceB` (CA1V2_P22K_I.lean:162), the schedule side `P22.sweepComparison`.
Truth assessment and log: scratch/p7k-status/P22-B2.md.

Kimi's reduction (`altKimi.ContractionInputs`, CA1V2_P22_alt_kimi_Contraction.lean:155) asks for
(B1) the low-grade depth bound and (B2) the *exact* identity `Σ untruncated = demandSum`.
The exact identity is not a consequence of the design: auxiliary writes exist only as pieces of
labels of length at most `cutL`, while `Dictionary.charge` is the untruncated product of the
single-cell sweeps (`flags`, `openWeight`, `late`). The sweep comparison needs (B2) only modulo
`rd5i_I (H p x - signCost T)`, which is the form proved downstream.

This file restates `altKimi.untruncated` and the depth field verbatim (the Kimi modules are under
edit), and proves:

* `total_eq_clip`, `overdepth_mem`: the clipped schedule value and the over-depth residual;
* `sweep_of_mod`: `Depth` (B1) and `Contracts` (B2 modulo the ideal) give `sweepComparison`;
* `contracts_of_exact`: the exact identity implies `Contracts`;
* `pieceB_of_B1_mod : PieceB1 → PieceB2 → PieceB`.

Named hypotheses: `Depth` (B1, verbatim second field of `ContractionInputs`) and `Contracts`.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P22.K.B2
open Finset AH AH.N ReadoutAsm CA2 SC.Phi
open D10 (Trial Code)
set_option maxHeartbeats 600000
set_option maxRecDepth 4096

variable {d m : ℕ} {L : Plan d} {p : Par} {x : Instc d}

open Classical in
/-- The schedule value before the global spelling cutoff. Verbatim copy of
`altKimi.untruncated` (CA1V2_P22_alt_kimi_Contraction.lean:28). -/
def untr (T : D11.Signs L p x) (es : List (Run.Event L p x)) : RPol :=
  if Run.survives es T ∧ ∀ a ∈ es, a.Valid then
    MvPolynomial.C (Run.cells es (D11.blank L p x)) *
      AH.setE1 (es.map fun a => a.term.pol).prod
  else 0

/-- (B1) at one trace: verbatim the second field of `altKimi.ContractionInputs`. -/
def Depth (Q : Quadrature d m) (w : Word d x.t) (ρ : Fin x.t → Fin m)
    (u : Trace.Base L p x) (T : D11.Signs L p x) : Prop :=
  ∀ es ∈ Run.schedules Q L p x w ρ u,
    Run.survives es T → (∀ a ∈ es, a.Valid) →
    Run.cells es (D11.blank L p x) ≠ 0 →
    AH.setE1 (es.map fun a => a.term.pol).prod ∉
      rd5i_I (H p x - D11.signCost L p x T) →
    (es.map Run.Event.length).sum ≤ depth L p x

/-- (B2) as stated in `altKimi.ContractionInputs`: the exact contraction identity. -/
def Exact (Q : Quadrature d m) (w : Word d x.t) (ρ : Fin x.t → Fin m)
    (u : Trace.Base L p x) (T : D11.Signs L p x) : Prop :=
  ((Run.schedules Q L p x w ρ u).map (untr T)).sum = RecordSum.demandSum Q L p x w ρ u T

/-- (B2) modulo the retained ideal: the form used by the sweep comparison. -/
def Contracts (Q : Quadrature d m) (w : Word d x.t) (ρ : Fin x.t → Fin m)
    (u : Trace.Base L p x) (T : D11.Signs L p x) : Prop :=
  ((Run.schedules Q L p x w ρ u).map (untr T)).sum - RecordSum.demandSum Q L p x w ρ u T ∈
    rd5i_I (H p x - D11.signCost L p x T)

theorem contracts_of_exact {Q : Quadrature d m} {w : Word d x.t} {ρ : Fin x.t → Fin m}
    {u : Trace.Base L p x} {T : D11.Signs L p x} (h : Exact Q w ρ u T) : Contracts Q w ρ u T := by
  unfold Contracts
  rw [h, sub_self]
  exact zero_mem _

/-- `Run.total` is the depth-clipped untruncated value. -/
theorem total_eq_clip (T : D11.Signs L p x) (es : List (Run.Event L p x)) :
    Run.total es T = if (es.map Run.Event.length).sum ≤ depth L p x then untr T es else 0 := by
  classical
  unfold Run.total untr Run.permitted
  by_cases hl : (es.map Run.Event.length).sum ≤ depth L p x
  · rw [if_pos hl]
    by_cases hs : Run.survives es T
    · by_cases hv : ∀ a ∈ es, a.Valid
      · simp [hs, hl]
      · simp [hs, hv]
    · simp [hs]
  · rw [if_neg hl]
    simp [hl]

/-- An over-depth schedule value lies in the retained ideal under (B1). -/
theorem overdepth_mem {Q : Quadrature d m} {w : Word d x.t} {ρ : Fin x.t → Fin m}
    {u : Trace.Base L p x} {T : D11.Signs L p x} (hD : Depth Q w ρ u T)
    (es : List (Run.Event L p x)) (he : es ∈ Run.schedules Q L p x w ρ u)
    (hl : depth L p x < (es.map Run.Event.length).sum) :
    untr T es ∈ rd5i_I (H p x - D11.signCost L p x T) := by
  classical
  unfold untr
  split
  · rename_i hs
    by_cases hc : Run.cells es (D11.blank L p x) = 0
    · simp [hc]
    by_cases hp : AH.setE1 (es.map fun a => a.term.pol).prod ∈
        rd5i_I (H p x - D11.signCost L p x T)
    · exact Ideal.mul_mem_left _ _ hp
    exact (hl.not_ge (hD es he hs.1 hs.2 hc hp)).elim
  · exact zero_mem _

/-- The clipped and untruncated schedule sums agree modulo the ideal under (B1). -/
theorem clip_mod {Q : Quadrature d m} {w : Word d x.t} {ρ : Fin x.t → Fin m}
    {u : Trace.Base L p x} {T : D11.Signs L p x} (hD : Depth Q w ρ u T) :
    ((Run.schedules Q L p x w ρ u).map fun es => Run.total es T).sum -
        ((Run.schedules Q L p x w ρ u).map (untr T)).sum ∈
      rd5i_I (H p x - D11.signCost L p x T) := by
  classical
  have key : ∀ ss : List (List (Run.Event L p x)), (∀ es ∈ ss, es ∈ Run.schedules Q L p x w ρ u) →
      (ss.map fun es => Run.total es T).sum - (ss.map (untr T)).sum ∈
        rd5i_I (H p x - D11.signCost L p x T) := by
    intro ss hss
    induction ss with
    | nil => simp
    | cons es ss ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [add_sub_add_comm]
      refine add_mem ?_ (ih fun z hz => hss z (List.mem_cons_of_mem _ hz))
      rw [total_eq_clip]
      split
      · rw [sub_self]; exact zero_mem _
      · rename_i hl
        rw [zero_sub]
        exact neg_mem (overdepth_mem hD es (hss es List.mem_cons_self) (by omega))
  exact key _ fun _ h => h

/-- **Sweep comparison** from (B1) and the contraction modulo the ideal. -/
theorem sweep_of_mod {Q : Quadrature d m} {w : Word d x.t} {ρ : Fin x.t → Fin m}
    {u : Trace.Base L p x} {T : D11.Signs L p x} (hD : Depth Q w ρ u T)
    (hC : Contracts Q w ρ u T) : sweepComparison Q L p x w ρ u T := by
  unfold sweepComparison
  have h := add_mem (clip_mod hD) hC
  rwa [sub_add_sub_cancel] at h

/-! ## PieceB from (B1) and the contraction modulo the ideal -/

/-- (B1) with the binders of `PieceB`. -/
def PieceB1 : Prop :=
  ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d),
    OK (plan hd Q ε h).K ε p x →
    ∀ w : Word d x.t, x.P.live w → ∀ (ρ : Fin x.t → Fin m) (u : Trace.Base (plan hd Q ε h) p x)
      (T : D11.Signs (plan hd Q ε h) p x),
      T ⊆ chosen (plan hd Q ε h) p x w univ →
      D11.signCost (plan hd Q ε h) p x T ≤ H p x →
      (T : Set (D7.SignAddr (plan hd Q ε h) p x)).Pairwise
        (fun i j => Disjoint (D11.pad x w i.val) (D11.pad x w j.val)) →
      Depth Q w ρ u T

/-- (B2) modulo the ideal, with the binders of `PieceB`. -/
def PieceB2 : Prop :=
  ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d),
    OK (plan hd Q ε h).K ε p x →
    ∀ w : Word d x.t, x.P.live w → ∀ (ρ : Fin x.t → Fin m) (u : Trace.Base (plan hd Q ε h) p x)
      (T : D11.Signs (plan hd Q ε h) p x),
      T ⊆ chosen (plan hd Q ε h) p x w univ →
      D11.signCost (plan hd Q ε h) p x T ≤ H p x →
      (T : Set (D7.SignAddr (plan hd Q ε h) p x)).Pairwise
        (fun i j => Disjoint (D11.pad x w i.val) (D11.pad x w j.val)) →
      Contracts Q w ρ u T

/-- **PieceB** from (B1) and the contraction modulo the retained ideal. -/
theorem pieceB_of_B1_mod (h1 : PieceB1) (h2 : PieceB2) : PieceB := by
  intro d m hd Q ε h p x hx w hw ρ u T hs hc hp
  exact sweep_of_mod (h1 hd Q ε h p x hx w hw ρ u T hs hc hp)
    (h2 hd Q ε h p x hx w hw ρ u T hs hc hp)

#print axioms contracts_of_exact
#print axioms total_eq_clip
#print axioms overdepth_mem
#print axioms clip_mod
#print axioms sweep_of_mod
#print axioms pieceB_of_B1_mod

end CritFPTAS.CA1V2J.P22.K.B2
end
