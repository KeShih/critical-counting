import CritFPTAS.CA1V2_P22K_TransitI

/-! # Recovering parts from histories and a common image (packets.md:106–123)

The inverse time permutation restores the records and the role tapes as an
unordered collection. The terminal mark identifies each of these within a
valid placement, and an emitted part is determined by its history, record
and role tape on the original path.
-/
noncomputable section
namespace CritFPTAS.CA1V2J.P22.K.A1.P2.Transit
open Finset AH AH.N ReadoutAsm CA2 SC.Phi
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
variable {d t : ℕ}

private theorem rid_symm (σ : Equiv.Perm ℕ) (n : ℕ) : rid d σ.symm (rid d σ n) = n := by
  have hp : 0 < d + 5 := by omega
  have hm := Nat.mod_lt n hp
  unfold rid
  rw [Nat.mul_comm (σ _), Nat.mul_add_div hp, Nat.div_eq_of_lt hm, Nat.add_zero,
    Equiv.symm_apply_apply, Nat.mul_add_mod, Nat.mod_eq_of_lt hm, Nat.mul_comm]
  exact Nat.div_add_mod n _

private theorem paired_symm (σ : Equiv.Perm ℕ) (n : ℕ) : paired σ.symm (paired σ n) = n := by
  simp [paired, Nat.unpair_pair, Nat.pair_unpair]

private theorem out_symm (σ : Equiv.Perm ℕ) (o : OutK) :
    outTime σ.symm (outTime σ o) = o := by
  cases o <;> simp [outTime]

private theorem row_symm (σ : Equiv.Perm ℕ) (r : RowD) : row σ.symm (row σ r) = r := by
  simp [row, Option.map_map, Function.comp_def, paired_symm]

private theorem rx_symm (σ : Equiv.Perm ℕ) (u : RowX d) : rx σ.symm (rx σ u) = u := by
  simp [rx, Option.map_map, Function.comp_def, rid_symm, out_symm]

private theorem recTime_symm (σ : Equiv.Perm ℕ) (r : SC.Phi.Rec d) :
    recTime σ.symm (recTime σ r) = r := by
  simp [recTime, span, List.map_map, Function.comp_def]

theorem recd_symm (σ : Equiv.Perm ℕ) (I : IRec2 d) : recd σ.symm (recd σ I) = I := by
  simp [recd, base, List.map_map, Function.comp_def, recTime_symm, row_symm, rx_symm]

private theorem undo_pairs {σ : Equiv.Perm ℕ} {a c : List (Part d t)}
    (m : Matches σ a c) :
    (a.map fun I => (I.recd,I.roles)).Perm
      (c.map fun I => (recd σ.symm I.recd,I.roles)) := by
  obtain ⟨cs,hp,hf⟩ := m
  have e : (a.map fun I => (I.recd,I.roles)) =
      (cs.map fun I => (recd σ.symm I.recd,I.roles)) := by
    clear hp
    induction hf with
    | nil => rfl
    | cons hr _ ih => rw [List.map_cons, List.map_cons, hr.recEq, hr.roles, recd_symm, ih]
  rw [e]
  exact hp.map _

variable {L : Plan d} {p : Par} {x : Instc d} {v w : Word d x.t}
  {σ : Equiv.Perm ℕ} {q q' : D11.Record L p x} {c : D11.Parts x}

private def assemblePart (L : Plan d) (x : Instc d) (v : Word d x.t)
    (a : CA2.Replay d x.t) (I : IRec2 d) (r : Tape) : Part d x.t :=
  { hist := a
    recd := I
    intrinsic := I.base.udeg
    receive := D4.receipts I
    roles := r
    decl := (D4.declarations L x v a I).map (·.spec)
    depends := D4.depends L.block x.t I
    positive := D4.wallTests L.block.g a ++ I.base.rows.filterMap D4.testAt
    signedStops := I.base.rows.filterMap D4.window
    cost := I.base.cost L.block.toV1
    aux := I.base.aux }

private theorem part_data (hc : c ∈ D8.placements L p x v)
    {I : Part d x.t} (hI : I ∈ c) :
    I = assemblePart L x v I.hist I.recd I.roles ∧
      I.recd.base.tmark = D4.mark (D4.terminal I.hist) := by
  classical
  have hd := ((of_decide_eq_true (List.mem_filter.mp hc).2).resolve_left
    (List.ne_nil_of_mem hI)).1
  obtain ⟨fs,hfs,h⟩ := List.mem_flatMap.mp hd
  obtain ⟨wired,hw,he⟩ := List.mem_filterMap.mp h
  dsimp only at he
  split at he
  · rw [← Option.some.inj he] at hI
    obtain ⟨F,hF,rfl⟩ := List.mem_map.mp hI
    obtain ⟨G,hG,hFG⟩ := P7.component_mem hw hF
    obtain ⟨qs,_,rfl⟩ := List.mem_map.mp hFG
    obtain ⟨a,_,hg⟩ := P7.component_mem hfs hG
    obtain ⟨s,_,ha⟩ := List.mem_flatMap.mp hg
    obtain ⟨front,_,hf⟩ := List.mem_flatMap.mp ha
    obtain ⟨back,_,rfl⟩ := List.mem_map.mp hf
    exact ⟨rfl,rfl⟩
  · contradiction

private theorem mark_unique (hc : c ∈ D8.placements L p x v)
    {I J : Part d x.t} (hI : I ∈ c) (hJ : J ∈ c)
    (e : I.recd.base.tmark = J.recd.base.tmark) : I = J := by
  have hv := P7.valid_of_placement L p x v hc (List.ne_nil_of_mem hI)
  obtain ⟨_,_,_,_,_,_,_,_,hinj,_⟩ := hv.2.2
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hI
  obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hJ
  exact congrArg c.get (hinj i (mem_univ _) j (mem_univ _) e)

/-- The common image recovers the ordered placement when the histories agree. -/
theorem parts_eq (P : Pass L p x v w q σ) (P' : Pass L p x v w q' σ)
    (hh : q.parts.map CA2.Part.hist = q'.parts.map CA2.Part.hist)
    (hm : Matches σ q.parts c) (hm' : Matches σ q'.parts c) : q.parts = q'.parts := by
  have ha := placement_of_records L p x P.record
  have hb := placement_of_records L p x P'.record
  have hp := (undo_pairs hm).trans (undo_pairs hm').symm
  refine List.ext_getElem (by simpa using congrArg List.length hh) ?_
  intro i hi hj
  have hi' := List.getElem_mem hi
  have hj' := List.getElem_mem hj
  have het : q.parts[i].hist = q'.parts[i].hist := by
    have hmi : i < (q.parts.map CA2.Part.hist).length := by simpa
    have hmj : i < (q'.parts.map CA2.Part.hist).length := by simpa
    have he := congrArg (fun l : List (CA2.Replay d x.t) => l[i]?) hh
    simpa only [List.getElem?_eq_getElem hmi, List.getElem?_eq_getElem hmj,
      List.getElem_map, Option.some.injEq] using he
  obtain ⟨hi₁,hi₂⟩ := part_data ha hi'
  obtain ⟨hj₁,hj₂⟩ := part_data hb hj'
  have he : (q.parts[i].recd,q.parts[i].roles) ∈
      q'.parts.map fun I => (I.recd,I.roles) := hp.mem_iff.mp (List.mem_map.mpr ⟨_,hi',rfl⟩)
  obtain ⟨J,hJ,eJ⟩ := List.mem_map.mp he
  obtain ⟨er,el⟩ := Prod.mk.inj eJ
  have eq := mark_unique hb hJ hj' (by rw [er,hi₂,hj₂,het])
  subst J
  refine hi₁.trans (Eq.trans ?_ hj₁.symm)
  rw [het,er,el]

#print axioms recd_symm
#print axioms parts_eq
end CritFPTAS.CA1V2J.P22.K.A1.P2.Transit
end
