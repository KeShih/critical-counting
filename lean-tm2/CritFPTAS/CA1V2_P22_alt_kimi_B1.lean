import CritFPTAS.CA1V2_P22_alt_kimi_Depth

/-!
# CA-1 v2, P22 alternate schedule spelling bounds

The old auxiliary-length predicate is refuted by a write-free auxiliary
event with an unrelated empty source assignment.  The repaired predicate
below is tied to an actual schedule and its receipts.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.altKimi

open Finset AH AH.N ReadoutAsm CA2 SC.Phi P22 P22.Trace
open D10 (Trial Code)

set_option maxHeartbeats 600000
set_option maxRecDepth 4096

variable {d : ℕ} {L : Plan d} {p : Par} {x : Instc d}

/-- The former predicate has no constant: its source assignment is not
required to be the one supplied by `EventSources`. -/
theorem auxiliaryLengthBound_false (w : Word d x.t) (C : ℕ) :
    ¬ LegacyAuxiliaryLengthBound (L := L) (p := p) (x := x) C := by
  let a : Run.Event L p x :=
    ⟨1, D6.vertex x w 0, 1, 1, [], {pol := 1}⟩
  have ha : SC.Phi.trialKind a.trial = .o13 := rfl
  have hsrc : ∀ z ∈ [a], EventSources z := by
    intro z hz
    obtain rfl := List.mem_singleton.mp hz
    refine ⟨[], Receipt.empty _, by simp, by simp [ha], by simp [ha]⟩
  have hs : Run.survives [a] ∅ := by simp [Run.survives, a]
  have hv : ∀ z ∈ [a], z.Valid := by simp [Run.Event.Valid, a]
  have hc : Run.cells [a] (D11.blank L p x) = 1 := by
    simp [Run.cells, Run.contract, Run.Event.effect, Run.Event.before,
      Run.Event.factor, a, ha, D11.blank]
  have hp : AH.setE1 ([a].map fun z => z.term.pol).prod ∉
      rd5i_I (H p x - D11.signCost L p x ∅) := by
    intro hmem
    have hz := rd5i_coeff_of_mem_I (μ := 0) hmem (by simp)
    simpa [a] using hz
  intro h
  have hh := show LegacyAuxiliaryLengthBound (L := L) (p := p) (x := x) C from h
  have hh' := hh ∅ [a] (fun _ => []) hsrc hs hv (by simp [hc]) hp
  simp [a, ha] at hh'

/-- Exact size of a descriptor spelling, including its unary radius. -/
theorem spelling_length (a : D11.Probe x.V) :
    (D11.spelling L p x a).length = a.radius +
      (Nat.digits 2 (D11.testRank L p x (D11.testGroup L p x a) a)).length + 2 := by
  simp [D11.spelling, D5.tally]
  omega

/-- Unary natural fields have one delimiter per field. -/
theorem fields_length (ns : List ℕ) :
    (D5.fields ns).length = (ns.map (·+1)).sum := by
  induction ns with
  | nil => rfl
  | cons n ns ih =>
    change (D5.tally n ++ D5.fields ns).length = _
    rw [List.length_append, ih]
    simp [D5.tally]

/-- The record's three name classes contribute one entry each. -/
theorem namesOf_length (w : Word d x.t) (r : D11.Record L p x) :
    (P22.Dictionary.namesOf L p x w r).length =
      r.neg.card + (D11.baseReads L x w r.parts).length +
        (D11.demands L p x w r).length := by
  simp [P22.Dictionary.namesOf, Nat.add_assoc]

/-- The record tail is linear in retained charge and the number of demands. -/
theorem tailOf_length (w : Word d x.t) (r : D11.Record L p x) :
    (P22.Dictionary.tailOf L p x w r).length =
      D8.zGrade r.parts + D11.signCost L p x r.neg +
        (D11.demands L p x w r).length + 2 := by
  simp only [P22.Dictionary.tailOf, List.length_append, List.length_map]
  rw [fields_length]
  simp
  omega

/-- A candidate port walk bounds the canonical minimal walk. -/
theorem planWalk_le (u : x.V) (S : Finset x.V) (s : Code d)
    (hl : s.length ≤ cutL p.CQ x.n x.s) (hsep : Fin.last (d+1) ∉ s)
    (hsub : S ⊆ (AH.decode x.P u s).toFinset)
    (hlast : (AH.decode x.P u s).getLast? = some u) :
    ∃ w, D11.planWalk p x u S = some w ∧ w.length ≤ s.length := by
  classical
  let ports := (univ : Finset (ReqLab (cutL p.CQ x.n x.s) d)).toList.map
    fun z => List.ofFn z.2
  let good := ports.filter fun z =>
    decide (Fin.last (d+1) ∉ z ∧ S ⊆ (AH.decode x.P u z).toFinset ∧
      (AH.decode x.P u z).getLast? = some u)
  have hm : s ∈ good := by
    apply List.mem_filter.mpr
    refine ⟨List.mem_map.mpr ⟨⟨⟨s.length, Nat.lt_succ_of_le hl⟩, s.get⟩,
      mem_toList.mpr (mem_univ _), List.ofFn_get _⟩, decide_eq_true ⟨hsep,hsub,hlast⟩⟩
  cases he : good.argmin List.length with
  | none => rw [List.argmin_eq_none.mp he] at hm; contradiction
  | some w =>
    exact ⟨w, he, (List.le_of_mem_argmin hm he).trans (Nat.le_refl _)⟩

/-- The concrete record encoder obeys the general frame estimate. -/
theorem recordCode_length_le (w : Word d x.t) (r : D11.Record L p x) (s : Code d)
    (hc : D11.recordCode L p x w r = some s) (n M B T R : ℕ)
    (hw : ∃ z, D11.planWalk p x (D6.vertex x w
        (D11.issuer x w (D11.required L p x w r.parts r.neg)))
      (D11.required L p x w r.parts r.neg ∪ D11.marks L p x w r ∪
        ((P22.Dictionary.namesOf L p x w r).map Prod.fst).toFinset) = some z ∧ z.length ≤ n)
    (hM : (P22.Dictionary.namesOf L p x w r).length ≤ M)
    (hB : ∀ a ∈ P22.Dictionary.namesOf L p x w r, a.2.2.length ≤ B)
    (hT : (P22.Dictionary.tailOf L p x w r).length ≤ T)
    (hR : ∀ z, (D11.details x w r.parts z).length ≤ R) :
    s.length ≤ n + 4 * ((n+1) * (3 + M*(4+2*B)) + T + (n+1)*R) + 8 := by
  unfold D11.recordCode at hc
  exact frame_length_le p x _ _ _ _ _ _ _ n M B T R hc hw hM hB hT hR

/-- Auxiliary frames use one descriptor, at most one mode bit and no
per-site detail payload. -/
theorem auxCode_length_le (g : D11.Context x) (mode : D11.Mode)
    (a : D11.Probe x.V) (start : x.V) (seg : List x.V) (s : Code d)
    (hc : D11.auxCode L p x g mode a start seg = some s) (n B : ℕ)
    (hw : ∃ z, D11.planWalk p x g.site
      (insert g.site seg.toFinset ∪ ({start} : Finset x.V) ∪
        (([(a.center,D10.Kind.descriptor,D11.spelling L p x a)] : D11.Names x).map
          Prod.fst).toFinset) = some z ∧ z.length ≤ n)
    (hB : (D11.spelling L p x a).length ≤ B) :
    s.length ≤ n + 4 * ((n+1) * (7 + 2*B) + 1) + 8 := by
  have h := frame_length_le p x g.site (insert g.site seg.toFinset) {start}
    [(a.center,D10.Kind.descriptor,D11.spelling L p x a)] (D11.modeBits mode)
    (fun _ => []) s n 1 B 1 0 hc hw (by simp) (by
      intro z hz
      obtain rfl := List.mem_singleton.mp hz
      exact hB) (by cases mode <;> simp [D11.modeBits]) (by simp)
  simp only [Nat.mul_zero,Nat.add_zero] at h
  have he : 3 + 1 * (4 + 2*B) = 7 + 2*B := by omega
  rw [he] at h
  exact h

/-- A coded-record estimate and a nonzero constant give the source-level
record bound used by the depth theorem. -/
theorem recordLengthBound_of_coded (C : ℕ) (hC : 1 ≤ C)
    (hc : ∀ (w : Word d x.t), x.P.live w → ∀ r ∈ D11.records L p x w,
      ∀ s, D11.recordCode L p x w r = some s →
        s.length + 1 ≤ C * (D8.zGrade r.parts + D11.signCost L p x r.neg)) :
    RecordLengthBound (L := L) (p := p) (x := x) C := by
  intro s hs
  cases he : D11.recordCode L p x s.v s.recd with
  | none =>
    have hpos : 1 ≤ C * s.charge := by
      change 1 ≤ C * (s.cost + D11.signCost L p x s.recd.neg)
      have hs' : 0 < s.cost + D11.signCost L p x s.recd.neg := by
        exact hs
      exact hC.trans (Nat.le_mul_of_pos_right C hs')
    simpa [Source.codeLength, he] using hpos
  | some z =>
    have h := hc s.v s.live s.recd s.mem z he
    simpa [Source.codeLength, he, Source.charge, Source.cost, Source.signCost] using h

#print axioms auxiliaryLengthBound_false
#print axioms spelling_length
#print axioms fields_length
#print axioms namesOf_length
#print axioms tailOf_length
#print axioms planWalk_le
#print axioms recordCode_length_le
#print axioms auxCode_length_le
#print axioms recordLengthBound_of_coded

end CritFPTAS.CA1V2J.altKimi
end
