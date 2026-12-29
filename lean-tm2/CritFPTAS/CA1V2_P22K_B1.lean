import CritFPTAS.CA1V2_P22K_I

/-!
# CA-1 v2, P22K. PieceB, part (B1): truth audit of the low-grade depth bound

(B1) is the second field of `altKimi.ContractionInputs`
(CA1V2_P22_alt_kimi_Contraction.lean:117). It is restated verbatim below as `Depth`, and with
the binders of `P22.K.PieceB` as `PieceB1`; both coincide with `P22.K.B2.Depth`/`PieceB1`
(CA1V2_P22K_B2.lean:46,141).

**Truth (report `scratch/p7k-status/P22-B1.md`, revision `staged/ca1v2-p22B1rev/`).** Every
part of a record or auxiliary code is linear in retained charge except the binary rank in
`D11.spelling` (CA1V2_D11.lean:243). That rank is a `Finset.toList` position in the
dictionary-wide group of tests with the same centre, radius and role, and nothing about the
current definitions bounds it by the charge of a demanding record. The group is not bounded by
any function of the radius: the change test of a named side row (`D11.changeClaims`, :130)
filters by witnesses of `D8.tree`, whose cut (`D6.cut`, `.inl`, CA1V2_D6.lean:219) is stopped at
the N2 marks of the whole terminal span (`D6.marked`, `D6.counterparts`). So (B1) depends on an
unspecified `Finset.toList` order and is not provable as it stands. The staged revision orders
each group by the least local price of a realizing claim.

Proved here at the current definitions:
* `frame_length_le_linear`: the exact linear size of `D11.frame` (walk, three bits per visited
  site, `2|payload|+4` per name, tail and per-site data). It replaces the quadratic
  `altKimi.frame_length_le`.
* `recordCode_length_le_linear` and `auxCode_length_le_linear`: its two specializations.
* `spelling_le_recordCode`: every demanded descriptor spelling lies inside the record code, so a
  record event is at least as long as the rank bits of each of its demands.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P22.K.B1
open Finset AH AH.N ReadoutAsm CA2 SC.Phi
open D10 (Trial Code)
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

variable {d m : ℕ} {L : Plan d} {p : Par} {x : Instc d}

/-! ## (B1), verbatim -/

/-- (B1) at one trace: verbatim the second field of `altKimi.ContractionInputs`. -/
def Depth (Q : Quadrature d m) (w : Word d x.t) (ρ : Fin x.t → Fin m)
    (u : Trace.Base L p x) (T : D11.Signs L p x) : Prop :=
  ∀ es ∈ Run.schedules Q L p x w ρ u,
    Run.survives es T → (∀ a ∈ es, a.Valid) →
    Run.cells es (D11.blank L p x) ≠ 0 →
    AH.setE1 (es.map fun a => a.term.pol).prod ∉
      rd5i_I (H p x - D11.signCost L p x T) →
    (es.map Run.Event.length).sum ≤ depth L p x

/-- (B1) with the binders of `P22.K.PieceB`. -/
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

/-! ## Linear size of a framed contour -/

section Frame
variable (p x)

private theorem ite_sum_le (vs : List x.V) (hv : vs.Nodup) (z : x.V) (c : ℕ) :
    (vs.map fun v => if z = v then c else 0).sum ≤ c := by
  induction vs with
  | nil => simp
  | cons v vs ih =>
    obtain ⟨hn, hvs⟩ := List.nodup_cons.mp hv
    rw [List.map_cons, List.sum_cons]
    by_cases hz : z = v
    · subst hz
      have h0 : (vs.map fun v' => if z = v' then c else 0).sum = 0 := by
        apply List.sum_eq_zero
        intro n hn'
        obtain ⟨v', hv', rfl⟩ := List.mem_map.mp hn'
        have hne : z ≠ v' := fun h => hn (h ▸ hv')
        simp [hne]
      simp [h0]
    · simp only [hz, if_false, zero_add]
      exact ih hvs

/-- On distinct sites the per-site name lists partition the names. -/
private theorem sections_le (vs : List x.V) (hv : vs.Nodup) (l : D11.Names x)
    (g : D10.Kind × D5.Bits → D5.Bits) :
    (vs.map fun v => (((l.filter fun z => z.1 == v).map Prod.snd).flatMap g).length).sum ≤
      (l.map fun a => (g a.2).length).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have he : ∀ v, ((((a :: l).filter fun z => z.1 == v).map Prod.snd).flatMap g).length =
        (if a.1 = v then (g a.2).length else 0) +
          (((l.filter fun z => z.1 == v).map Prod.snd).flatMap g).length := by
      intro v
      by_cases h : a.1 = v
      · simp [h]
      · simp [h]
    simp only [he, List.sum_map_add, List.map_cons, List.sum_cons]
    exact Nat.add_le_add (ite_sum_le x vs hv a.1 _) ih

private theorem bounce_le (u : x.V) (bs : D5.Bits) :
    (bs.flatMap (D10.bounce x u)).length ≤ 2 * bs.length := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
    have hb : (D10.bounce x u b).length ≤ 2 := by
      simp only [D10.bounce]
      split <;> simp
    rw [List.flatMap_cons, List.length_append, List.length_cons]
    omega

private theorem contour_le (u : x.V) (data : D5.Bits) (w : Code d) :
    (D10.contour x u data w).length ≤ w.length + 4 * data.length + 8 := by
  unfold D10.contour
  rw [List.length_append]
  have h := bounce_le x u ([true,true,true] ++ D5.tally data.length ++ data)
  simp only [List.length_append, D5.tally, List.length_replicate, List.length_cons,
    List.length_nil] at h ⊢
  omega

private theorem entry_le (e : D10.Kind × D5.Bits) :
    (D10.entryBits e).length ≤ 2 * e.2.length + 4 := by
  rcases e with ⟨k, b⟩
  cases k <;> simp [D10.entryBits, D5.tally] <;> omega

/-- **Exact linear size of a framed contour.** The walk, three bits per visited site,
`2|payload|+4` bits per name, the tail and the per-site data, each data bit spelled by at most
two ports, plus the eight ports of the header. -/
theorem frame_length_le_linear (u : x.V) {A C : Finset x.V} {l : D11.Names x} {e : D5.Bits}
    {f : x.V → D5.Bits} {s : Code d} (hf : D11.frame p x u A C l e f = some s) :
    ∃ w, D11.planWalk p x u (A ∪ C ∪ (l.map Prod.fst).toFinset) = some w ∧
      s.length ≤ w.length + 4 * (3 * (w.length + 1) +
        (l.map fun a => 2 * a.2.2.length + 4).sum + e.length +
        ((AH.decode x.P u w).dedup.map fun v => (f v).length).sum) + 8 := by
  obtain ⟨w, hw, -, hs⟩ := Contour.frame_header p x u hf
  refine ⟨w, hw, ?_⟩
  have hnd : ((AH.decode x.P u w).dedup).Nodup := List.nodup_dedup _
  have hvl : ((AH.decode x.P u w).dedup).length ≤ w.length + 1 :=
    (List.dedup_sublist _).length_le.trans (AH.decode_length_le _ _ _)
  have h1 : ∀ v, (D10.sectionBits (Contour.plate x A C l v)).length =
      (((l.filter fun z => z.1 == v).map Prod.snd).flatMap D10.entryBits).length + 3 := by
    intro v
    simp only [D10.sectionBits, Contour.plate, List.length_cons, List.length_append,
      List.length_nil]
  have h2 := sections_le x _ hnd l D10.entryBits
  have h3 : (l.map fun a => (D10.entryBits a.2).length).sum ≤
      (l.map fun a => 2 * a.2.2.length + 4).sum :=
    List.sum_le_sum fun a _ => entry_le a.2
  have e1 : (((AH.decode x.P u w).dedup).map fun v =>
      (D10.sectionBits (Contour.plate x A C l v)).length).sum =
      (((AH.decode x.P u w).dedup).map fun v =>
        (((l.filter fun z => z.1 == v).map Prod.snd).flatMap D10.entryBits).length).sum +
        3 * ((AH.decode x.P u w).dedup).length := by
    simp only [h1, List.sum_map_add, List.map_const', List.sum_replicate, smul_eq_mul]
    omega
  have hsec : (((AH.decode x.P u w).dedup).flatMap (D10.sectionBits ∘ Contour.plate x A C l)).length
      ≤ 3 * (w.length + 1) + (l.map fun a => 2 * a.2.2.length + 4).sum := by
    rw [List.length_flatMap]
    simp only [Function.comp_apply]
    rw [e1]
    omega
  have hc := contour_le x u ((AH.decode x.P u w).dedup.flatMap
    (D10.sectionBits ∘ Contour.plate x A C l) ++ (e ++ (AH.decode x.P u w).dedup.flatMap f)) w
  rw [← hs] at hc
  simp only [List.length_append, List.length_flatMap] at hc hsec
  omega

end Frame

/-- `frame_length_le_linear` for a record code. -/
theorem recordCode_length_le_linear (w : Word d x.t) (r : D11.Record L p x) {s : Code d}
    (hc : D11.recordCode L p x w r = some s) :
    ∃ z, D11.planWalk p x (D6.vertex x w (D11.issuer x w (D11.required L p x w r.parts r.neg)))
        (D11.required L p x w r.parts r.neg ∪ D11.marks L p x w r ∪
          ((Dictionary.namesOf L p x w r).map Prod.fst).toFinset) = some z ∧
      s.length ≤ z.length + 4 * (3 * (z.length + 1) +
        ((Dictionary.namesOf L p x w r).map fun a => 2 * a.2.2.length + 4).sum +
        (Dictionary.tailOf L p x w r).length +
        ((AH.decode x.P (D6.vertex x w (D11.issuer x w (D11.required L p x w r.parts r.neg)))
          z).dedup.map fun v => (D11.details x w r.parts v).length).sum) + 8 := by
  unfold D11.recordCode at hc
  exact frame_length_le_linear p x _ hc

/-- `frame_length_le_linear` for an auxiliary code: one descriptor, the mode bits and no
per-site data. -/
theorem auxCode_length_le_linear (g : D11.Context x) (mode : D11.Mode) (a : D11.Probe x.V)
    (start : x.V) (seg : List x.V) {s : Code d}
    (hc : D11.auxCode L p x g mode a start seg = some s) :
    ∃ z, D11.planWalk p x g.site (insert g.site seg.toFinset ∪ ({start} : Finset x.V) ∪
        (([(a.center, D10.Kind.descriptor, D11.spelling L p x a)] : D11.Names x).map
          Prod.fst).toFinset) = some z ∧
      s.length ≤ z.length + 4 * (3 * (z.length + 1) + (2 * (D11.spelling L p x a).length + 4) +
        (D11.modeBits mode).length) + 8 := by
  unfold D11.auxCode at hc
  obtain ⟨z, hz, hs⟩ := frame_length_le_linear p x g.site hc
  refine ⟨z, hz, ?_⟩
  simpa using hs

/-! ## Each demanded descriptor is spelled inside the record code -/

private theorem walk_spec (u : x.V) (S : Finset x.V) (w : Code d)
    (h : D11.planWalk p x u S = some w) : S ⊆ (AH.decode x.P u w).toFinset := by
  unfold D11.planWalk at h
  exact (of_decide_eq_true (List.mem_filter.mp (List.argmin_mem h)).2).2.1

private theorem flat_length {A B : Type} (f : A → List B) (l : List A) (a : A) (ha : a ∈ l) :
    (f a).length ≤ (l.flatMap f).length := by
  induction l with
  | nil => contradiction
  | cons y ys ih =>
    rw [List.flatMap_cons, List.length_append]
    rcases List.mem_cons.mp ha with rfl | h
    · omega
    · exact (ih h).trans (Nat.le_add_left _ _)

private theorem bounce_ge (u : x.V) (bs : D5.Bits) :
    bs.length ≤ (bs.flatMap (D10.bounce x u)).length := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
    have h : 1 ≤ (D10.bounce x u b).length := by
      simp only [D10.bounce]
      split <;> simp
    rw [List.flatMap_cons, List.length_append, List.length_cons]
    omega

/-- A name of a frame is spelled inside the framed code, with its typed delimiters. -/
theorem entry_le_frame (u : x.V) {A C : Finset x.V} {l : D11.Names x} {e : D5.Bits}
    {f : x.V → D5.Bits} {s : Code d} (hf : D11.frame p x u A C l e f = some s)
    {a : x.V × D10.Kind × D5.Bits} (ha : a ∈ l) :
    (D10.entryBits a.2).length ≤ s.length := by
  obtain ⟨w, hw, -, hs⟩ := Contour.frame_header p x u hf
  have hS : a.1 ∈ (A ∪ C ∪ (l.map Prod.fst).toFinset) :=
    mem_union_right _ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨a, ha, rfl⟩))
  have hv : a.1 ∈ (AH.decode x.P u w).dedup :=
    List.mem_dedup.mpr (List.mem_toFinset.mp (walk_spec u _ w hw hS))
  have h1 : (D10.entryBits a.2).length ≤
      (((l.filter fun z => z.1 == a.1).map Prod.snd).flatMap D10.entryBits).length :=
    flat_length _ _ _ (List.mem_map.mpr ⟨a, List.mem_filter.mpr ⟨ha, by simp⟩, rfl⟩)
  have h2 : (((l.filter fun z => z.1 == a.1).map Prod.snd).flatMap D10.entryBits).length ≤
      (D10.sectionBits (Contour.plate x A C l a.1)).length := by
    simp only [D10.sectionBits, Contour.plate, List.length_cons, List.length_append]
    omega
  have h3 := flat_length (D10.sectionBits ∘ Contour.plate x A C l) _ _ hv
  have h4 := bounce_ge u ([true,true,true] ++ D5.tally ((AH.decode x.P u w).dedup.flatMap
    (D10.sectionBits ∘ Contour.plate x A C l) ++ (e ++ (AH.decode x.P u w).dedup.flatMap f)).length
    ++ ((AH.decode x.P u w).dedup.flatMap (D10.sectionBits ∘ Contour.plate x A C l) ++
      (e ++ (AH.decode x.P u w).dedup.flatMap f)))
  rw [hs]
  unfold D10.contour
  simp only [Function.comp_apply, List.length_append] at h3 h4 ⊢
  omega

/-- **Each demanded descriptor is spelled inside the record code.** A record event therefore
pays at least the rank bits `Nat.digits 2 (rank)` of every demand of its record, where the rank
is the `Finset.toList` position of the test in its dictionary-wide group (CA1V2_D11.lean:243). -/
theorem spelling_le_recordCode (w : Word d x.t) (r : D11.Record L p x) {s : Code d}
    (hc : D11.recordCode L p x w r = some s) {a : D11.Probe x.V} {b : Bool}
    (ha : (a, b) ∈ D11.demands L p x w r) :
    2 * (D11.spelling L p x a).length + 4 ≤ s.length := by
  have hm : (a.center, D10.Kind.descriptor, D11.spelling L p x a) ∈ Dictionary.namesOf L p x w r :=
    List.mem_append_right _ (List.mem_map.mpr ⟨(a, b), ha, rfl⟩)
  unfold D11.recordCode at hc
  have h := entry_le_frame _ hc hm
  simp only [D10.entryBits, D5.tally, List.length_cons, List.length_append,
    List.length_replicate, List.length_nil] at h
  omega

#print axioms frame_length_le_linear
#print axioms recordCode_length_le_linear
#print axioms auxCode_length_le_linear
#print axioms entry_le_frame
#print axioms spelling_le_recordCode

end CritFPTAS.CA1V2J.P22.K.B1
end
