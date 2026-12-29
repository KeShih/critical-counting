import CritFPTAS.CA1V2_P16_alt_agy_W2_Cut
import CritFPTAS.CA1V2_P7K_S1_Frames
import CritFPTAS.CA1V2_P7K_S4_c_OtherRows
import CritFPTAS.CA1V2_P7_Address

/-!
# Issuing times of optional placements

In an optional placement every incidence is directional. Its label determines its
issuing position and that position belongs to the pad of its part. This accounts
for the stopped links in the front of each frame as well as its terminal rows.
Distinct labels then allow a single exponential charge on the footprint.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.IssueGeo
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words P16 altAgy altAgy.W2 ConcreteD

set_option maxHeartbeats 650000
set_option maxRecDepth 3000

variable {d t m : ℕ}

/-- The start of a forecast index, as a bounded site. -/
def issue : D6.Index d t → Fin (t + 1)
  | .inl r => r.1
  | .inr r => r.1

section Placement
variable {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t}
  {c : List (Part d x.t)} {idx : P21.Path.Index d x.t}

private theorem slot_of_decorated {hs : List (Replay d x.t)} (hc : c ∈ D4.decorate L p x w hs)
    {I : Part d x.t} (hi : I ∈ c) {q : D4.Inc d} (hq : q ∈ D4.rows I.recd) :
    ∃ s : Fin d, q.1.slot = some s.val := by
  obtain ⟨fs, wired, hfs, hw, -, he⟩ := P7K.S1.mem_decorate.mp hc
  rw [he] at hi
  obtain ⟨W, hW, rfl⟩ := List.mem_map.mp hi
  obtain ⟨F, hF, hwF⟩ := P7K.S3w.forall₂_mem hw hW
  obtain ⟨a, -, hFa⟩ := P7K.S3w.forall₂_mem hfs hF
  unfold D4.wire at hwF
  obtain ⟨qs, hqs, rfl⟩ := List.mem_map.mp hwF
  rw [P7K.S4c.rows_emit_project] at hq
  obtain ⟨r, hr, har⟩ := P7.component_mem hqs hq
  rw [(P7K.S3w.arrows_same har).slot]
  obtain ⟨s, front, hf, back, hb, rows, -⟩ := P7K.S4c.frame_rows hFa
  rw [rows] at hr
  rcases List.mem_append.mp hr with hrf | hrb
  · unfold D4.stopMenus at hf
    obtain ⟨ij, -, hij⟩ := P7.component_mem hf hrf
    obtain ⟨hij₀, -, -, -, hs⟩ := P7K.S4c.stopped_data L x w hij
    exact ⟨AH.N.RD8S.slotL (letterAt w ⟨ij.1, hij₀⟩), hs⟩
  · exact P7K.S4c.back_slot L x w hb hrb

-- Same argument as P16K.P2cx.unnamed, independently of the counterexample module.
private theorem no_name (ho : isOpt L p x c) {I : Part d x.t} (hi : I ∈ c)
    {e : D4.Inc d} (he : e ∈ D4.rows I.recd) : e.2.nm = none := by
  have hem := List.isEmpty_iff.mp (ho I hi).2.1
  cases hn : e.2.nm with
  | none => rfl
  | some nm =>
    have hmem : (e.1.pos, [if nm.role = .oB then 1 else 0]) ∈ emissions x I :=
      List.mem_filterMap.mpr ⟨e, he, by simp [D5.emission, hn]⟩
    rw [hem] at hmem
    cases hmem

private theorem has_placement (hpl : (idx, c) ∈ P21.Occurrence.placed L p x w) :
    c ∈ D8.placements L p x w := by
  rw [← P21.Occurrence.placed_map]
  exact List.mem_map_of_mem hpl

private theorem issue_data (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    (hpl : (idx, c) ∈ P21.Occurrence.placed L p x w) (ho : isOpt L p x c)
    (a : P7.Entry d) (ha : a ∈ (P7.ordered x c)) :
    ∃ j : Fin (x.t + 1), j ∈ Fibre.footprint L c ∧ j.val = a.2.1.pos ∧
      a.2.2.rid = j.val * (d + 5) ∧ ∃ s : Fin d, D6.index x a.1 a.2 = some (.inr (j,s)) := by
  obtain ⟨I, hi, q, hq, rfl⟩ := P7K.S4c.mem_ordered x ha
  have hc := ((P21.Occurrence.placed_mem L p x w).mp hpl).2.resolve_left
    (List.ne_nil_of_mem hi)
  obtain ⟨hs, hpos, -⟩ := P7.placement_info L p x w hr hg (has_placement hpl) hi hq
  have hnone := no_name ho hi hq
  have hpad := (inPad_of_placed hr hg hpl hi).pos_sub q.1 (List.of_mem_zip hq).1
  obtain ⟨s, hslot⟩ := slot_of_decorated hc.1 hi hq
  refine ⟨⟨q.1.pos, Nat.lt_succ_of_le hpos⟩, footprint_subset_of_mem hi ?_, rfl, ?_, s, ?_⟩
  · exact sites_mem_of_supp hpos (mem_union_left _ (mem_union_left _ hpad))
  · simpa [P7.Labelled, P7.roleField, hnone] using hs
  · simp [D6.index, hslot, hnone, D6.atFin, s.isLt, Nat.lt_succ_of_le hpos]

/-- Issuing times embed the complete list of ordered rows into the footprint.
No positivity or nonvanishing condition on the rows is required. -/
theorem index_geometry (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    (hpl : (idx, c) ∈ P21.Occurrence.placed L p x w) (ho : isOpt L p x c) :
    ∃ f : P7.Occ x c ↪ Fin (x.t + 1), ∀ j,
      f j ∈ Fibre.footprint L c ∧ (f j).val = ((P7.ordered x c).get j).2.1.pos ∧
        ∃ s : Fin d, D6.index x ((P7.ordered x c).get j).1 ((P7.ordered x c).get j).2 = some (.inr (f j,s)) := by
  choose f hf using fun j : P7.Occ x c =>
    issue_data hr hg hpl ho ((P7.ordered x c).get j) (List.get_mem (P7.ordered x c) j)
  have hinj : Function.Injective f := by
    intro i j hij
    have hn : ((P7.ordered x c).map fun a => a.2.2.rid).Nodup :=
      P7.distinct_rids L p x w (has_placement hpl)
    apply Fin.ext
    apply (hn.getElem_inj_iff (i := i.val) (j := j.val)
      (hi := by simpa only [List.length_map] using i.isLt)
      (hj := by simpa only [List.length_map] using j.isLt)).mp
    simp only [List.getElem_map]
    exact (hf i).2.2.1.trans (by rw [hij]; exact (hf j).2.2.1.symm)
  exact ⟨⟨f, hinj⟩, fun j => ⟨(hf j).1, (hf j).2.1, (hf j).2.2.2⟩⟩

/-- Each row costs at most the exponential of the charge at its issuing time.
A single factor on the full footprint pays the product of all row costs. -/
theorem absorb (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    (hpl : (idx, c) ∈ P21.Occurrence.placed L p x w) (ho : isOpt L p x c)
    (H : Fin (x.t + 1) → ℝ) (E : P7.Occ x c → ℝ)
    (hH : ∀ k, 0 ≤ H k) (hE : ∀ j, 0 ≤ E j)
    (hrow : ∀ j i, D6.index x ((P7.ordered x c).get j).1 ((P7.ordered x c).get j).2 = some i →
      E j ≤ Real.exp (H (issue i))) :
    Real.exp (-(∑ k ∈ Fibre.footprint L c, H k)) * (∏ j, E j) ≤ 1 := by
  obtain ⟨f, hf⟩ := index_geometry hr hg hpl ho
  have hprod : (∏ j, E j) ≤ ∏ j, Real.exp (H (f j)) := by
    apply Finset.prod_le_prod₀ (fun j _ => hE j)
    intro j _
    obtain ⟨s, hs⟩ := (hf j).2.2
    have hj := hrow j (.inr (f j, s)) hs
    simpa only [issue] using hj
  have hsub : univ.map f ⊆ Fibre.footprint L c := by
    intro k hk
    obtain ⟨j, -, rfl⟩ := Finset.mem_map.mp hk
    exact (hf j).1
  have hsum := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => hH k)
  rw [Finset.sum_map] at hsum
  apply le_trans (mul_le_mul_of_nonneg_left hprod (Real.exp_pos _).le)
  rw [← Real.exp_sum, ← Real.exp_add, Real.exp_le_one_iff]
  rw [neg_add_eq_sub]
  exact sub_nonpos.mpr hsum

end Placement

variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d) (w : Word d x.t)
local notation "Γ" => CutOptComp hd Q ε h p x w

/-- The single footprint charge for a connected optional component. -/
theorem cut_absorb (hr : 1 ≤ p.R) (γ : Γ)
    (H : Fin (x.t + 1) → ℝ) (E : P7.Occ x γ.1.1.2 → ℝ)
    (hH : ∀ k, 0 ≤ H k) (hE : ∀ j, 0 ≤ E j)
    (hrow : ∀ j i, D6.index x ((P7.ordered x γ.1.1.2).get j).1 ((P7.ordered x γ.1.1.2).get j).2 = some i →
      E j ≤ Real.exp (H (issue i))) :
    Real.exp (-(∑ k ∈ cutOptF hd Q ε h p x w γ, H k)) * (∏ j, E j) ≤ 1 :=
  absorb hr (le_trans (by decide : 2 ≤ 6) (le_max_left _ _)) γ.1.2 γ.2.1 H E hH hE hrow


end CritFPTAS.CA1V2J.P16.P16K3.IssueGeo
