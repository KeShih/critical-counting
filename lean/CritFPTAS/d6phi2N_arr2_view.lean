import CritFPTAS.d6phi2Defs

/-!
# Node proof `arr2_view` (d6phi2; frozen statement in `d6phi2Nodes`, sha256 in the design log)

Proves the frozen node verbatim in namespace `CritFPTAS.SC.Phi.N2` (the assembly restates it);
`arr2_view_proof` is the same theorem under the name requested by the proving plan.  Helpers are in
`N2.ArrView`.  Imports only the sorry-free `d6phi2Defs`.

Statement (statement review HIGH-1 (c)): in a valid placement (`ValidR2`) of well-formed records
(`WF2`), a record `π i` has an arrow (`arr2`, the receiving owner's mark among the row targets) to a
**non-wall** record `π j` of the placement exactly when some row of `π i` has an arrow of the
`ArrowData` view of the placement's rows to some row of `π j`.

Proof outline.
* `view_out_of_mem`: distinct incidence ids (`rowsOf_nodup`, `ValidR2` clauses 7, 8) and
  `lookupR_of_mem` make the view's arrow at `inl x.rid` the row's own arrow `outOf x`.
* Alignment of `rx` with `rows` (`WF2` clause 1) by the `getElem`/`zip` pattern of
  `implicit_noRead2`: `exists_row_of_rx`, `exists_rx_of_row`.
* (⇐) `arr2_view_mpr`: an edge of `outOf x` has receiving row `x.rcv = some b` (`rcv_of_edge`);
  `ValidR2` clause 11 gives a record `j'` with `b ∈ rids j'` whose mark is the row's target;
  clause 8 (rid-disjointness) gives `j' = j`.  Does not use `hJ`.
* (⇒) `arr2_view_mp`: a row `r` with `r.tgt = some (π j).tmark`; its datum `x` (alignment);
  `RowCouple` gives `x.out ≠ none`; clause 12 with `hJ` gives `x.out ≠ wall`; the `rcv.isSome`
  clause of `RowCouple` gives `x.rcv = some b`; clause 11 gives the receiving record `j'`, and
  clause 10 (distinct marks) gives `j' = j`; `edge_of_rcv` gives the view edge.

Reused (exact names): `CritFPTAS.SC.Phi.rowsOf_nodup`, `CritFPTAS.SC.Phi.lookupR_of_mem`
(`SCPhi2Place`, proved); the `getElem`/`zip` pattern of `CritFPTAS.SC.Phi.implicit_noRead2`;
`List.getElem_of_mem`, `List.getElem_mem`, `List.getElem_zip`, `List.mem_flatMap`,
`Finset.mem_toList`, `List.mem_toFinset`, `List.mem_filterMap`, `List.mem_map`,
`Option.isSome_iff_exists`, `Finset.disjoint_left` (core/Mathlib).
-/

namespace CritFPTAS.SC.Phi.N2

variable {d : ℕ}

/-! Helpers live in `N2.ArrView` (no name clash with other node files in the assembly). -/

namespace ArrView

/-- A row datum of a member record is a row of the family (**proved**). -/
theorem mem_rowsOf {ι : Type*} {π : ι → IRec2 d} {R : Finset ι} {i : ι} (hi : i ∈ R)
    {x : RowX d} (hx : x ∈ (π i).rx) : x ∈ rowsOf π R := by
  unfold rowsOf
  exact List.mem_flatMap.mpr ⟨i, Finset.mem_toList.mpr hi, hx⟩

/-- In a valid family, the view's arrow at a row of a member record is the row's own arrow
(**proved**; `rowsOf_nodup`, `lookupR_of_mem`). -/
theorem view_out_of_mem {ι : Type*} {K : PhiConst2} {π : ι → IRec2 d}
    {filt : IRec2 d → IRec2 d → Prop} {R : Finset ι} (hv : ValidR2 K π filt R) {i : ι}
    (hi : i ∈ R) {x : RowX d} (hx : x ∈ (π i).rx) :
    (arrowView (rowsOf π R)).out (Sum.inl x.rid) = outOf x := by
  obtain ⟨-, -, -, -, -, -, h7, h8, -⟩ := hv
  have hnd := rowsOf_nodup h7 h8
  show ((lookupR (rowsOf π R) x.rid).map outOf).getD .none = outOf x
  rw [lookupR_of_mem hnd (mem_rowsOf hi hx)]
  rfl

/-- Alignment: every v2 datum of a record sits beside a row (**proved**). -/
theorem exists_row_of_rx {I : IRec2 d} (hlen : I.rx.length = I.base.rows.length) {x : RowX d}
    (hx : x ∈ I.rx) : ∃ r ∈ I.base.rows, (r, x) ∈ I.base.rows.zip I.rx := by
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
  have hk' : k < I.base.rows.length := hlen ▸ hk
  refine ⟨I.base.rows[k], List.getElem_mem hk', ?_⟩
  have := List.getElem_mem (l := I.base.rows.zip I.rx) (n := k) (by simp [hk, hk'])
  simpa [List.getElem_zip] using this

/-- Alignment: every row of a record sits beside a v2 datum (**proved**). -/
theorem exists_rx_of_row {I : IRec2 d} (hlen : I.rx.length = I.base.rows.length) {r : RowD}
    (hr : r ∈ I.base.rows) : ∃ x ∈ I.rx, (r, x) ∈ I.base.rows.zip I.rx := by
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hr
  have hk' : k < I.rx.length := hlen ▸ hk
  refine ⟨I.rx[k], List.getElem_mem hk', ?_⟩
  have := List.getElem_mem (l := I.base.rows.zip I.rx) (n := k) (by simp [hk, hk'])
  simpa [List.getElem_zip] using this

/-- An arrow of `outOf x` to a real row `b` has receiving row `b` (**proved**, by cases). -/
theorem rcv_of_edge {x : RowX d} {b : ℕ}
    (h : (∃ t, outOf x = Probe2A2.Out.demand t (Sum.inl b)) ∨
      outOf x = Probe2A2.Out.matrix (Sum.inl b)) : x.rcv = some b := by
  cases hout : x.out <;> cases hr : x.rcv <;> simp [outOf, hout, hr] at h ⊢ <;> exact h

/-- A non-wall arrow with receiving row `b` is an arrow of `outOf x` to `b` (**proved**). -/
theorem edge_of_rcv {x : RowX d} {b : ℕ} (hn : x.out ≠ OutK.none) (hw : x.out ≠ OutK.wall)
    (hb : x.rcv = some b) :
    (∃ t, outOf x = Probe2A2.Out.demand t (Sum.inl b)) ∨
      outOf x = Probe2A2.Out.matrix (Sum.inl b) := by
  cases hout : x.out <;> simp [outOf, hout, hb] at hn hw ⊢

/-- **(⇐) of `arr2_view`** (**proved**; does not use the non-wall hypothesis): a view arrow from a
row of `π i` to a row of `π j` is a record arrow `arr2 (π i) (π j)`. -/
theorem arr2_view_mpr {ι : Type*} (K : PhiConst2) (t : ℕ) (π : ι → IRec2 d)
    (filt : IRec2 d → IRec2 d → Prop) (R : Finset ι) (hv : ValidR2 K π filt R)
    (hwf : ∀ i ∈ R, WF2 K t (π i)) {i j : ι} (hi : i ∈ R) (hj : j ∈ R)
    (h : ∃ a ∈ (π i).rids, ∃ b ∈ (π j).rids,
      (arrowView (rowsOf π R)).edge (Sum.inl a) (Sum.inl b)) :
    arr2 (π i) (π j) := by
  obtain ⟨a, ha, b, hb, he⟩ := h
  have hlen := (hwf i hi).1
  unfold IRec2.rids at ha
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
  unfold Probe2A2.ArrowData.edge at he
  rw [view_out_of_mem hv hi hx] at he
  have hrcv := rcv_of_edge he
  obtain ⟨r, hr, hq⟩ := exists_row_of_rx hlen hx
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

/-- **(⇒) of `arr2_view`** (**proved**): a record arrow to a non-wall record of the placement is a
view arrow between their rows. -/
theorem arr2_view_mp {ι : Type*} (K : PhiConst2) (t : ℕ) (π : ι → IRec2 d)
    (filt : IRec2 d → IRec2 d → Prop) (R : Finset ι) (hv : ValidR2 K π filt R)
    (hwf : ∀ i ∈ R, WF2 K t (π i)) {i j : ι} (hi : i ∈ R) (hj : j ∈ R)
    (hJ : (π j).base.tkind ≠ OKind.wall) (harr : arr2 (π i) (π j)) :
    ∃ a ∈ (π i).rids, ∃ b ∈ (π j).rids,
      (arrowView (rowsOf π R)).edge (Sum.inl a) (Sum.inl b) := by
  obtain ⟨hlen, -, -, -, -, -, -, -, hcpl, -⟩ := hwf i hi
  unfold arr2 IRec.tgts at harr
  rw [List.mem_toFinset, List.mem_filterMap] at harr
  obtain ⟨r, hr, hrt⟩ := harr
  obtain ⟨x, hx, hq⟩ := exists_rx_of_row hlen hr
  obtain ⟨hnone, -, -, -, -, hrcv, -⟩ := hcpl (r, x) hq
  have hview := view_out_of_mem hv hi hx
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
    exact edge_of_rcv hn hw hb

end ArrView

/-- **Node ARROW-BRIDGE** (frozen statement of `CritFPTAS.SC.Phi.arr2_view`, verbatim;
**proved**). -/
theorem arr2_view {ι : Type*} (K : PhiConst2) (t : ℕ) (π : ι → IRec2 d)
    (filt : IRec2 d → IRec2 d → Prop) (R : Finset ι) (hv : ValidR2 K π filt R)
    (hwf : ∀ i ∈ R, WF2 K t (π i)) {i j : ι} (hi : i ∈ R) (hj : j ∈ R)
    (hJ : (π j).base.tkind ≠ OKind.wall) :
    arr2 (π i) (π j) ↔ ∃ a ∈ (π i).rids, ∃ b ∈ (π j).rids,
      (arrowView (rowsOf π R)).edge (Sum.inl a) (Sum.inl b) :=
  ⟨ArrView.arr2_view_mp K t π filt R hv hwf hi hj hJ,
    ArrView.arr2_view_mpr K t π filt R hv hwf hi hj⟩

/-- The same theorem under the name requested by the proving plan (frozen statement verbatim). -/
theorem arr2_view_proof {ι : Type*} (K : PhiConst2) (t : ℕ) (π : ι → IRec2 d)
    (filt : IRec2 d → IRec2 d → Prop) (R : Finset ι) (hv : ValidR2 K π filt R)
    (hwf : ∀ i ∈ R, WF2 K t (π i)) {i j : ι} (hi : i ∈ R) (hj : j ∈ R)
    (hJ : (π j).base.tkind ≠ OKind.wall) :
    arr2 (π i) (π j) ↔ ∃ a ∈ (π i).rids, ∃ b ∈ (π j).rids,
      (arrowView (rowsOf π R)).edge (Sum.inl a) (Sum.inl b) :=
  arr2_view K t π filt R hv hwf hi hj hJ

end CritFPTAS.SC.Phi.N2
