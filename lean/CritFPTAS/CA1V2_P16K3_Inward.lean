import CritFPTAS.CA1V2_P16_alt_agy_W2_Cut
import CritFPTAS.CA1V2_P7_Blockers

/-! The optional placement list before permanent tests. Each block holds its own
empty-environment index. Histories with identical projections retain
their original multiplicities. -/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.Inward
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words P16 altAgy altAgy.W2 P21
open Classical
open private P21.Gap.single_region from CritFPTAS.CA1V2_P21_Gap
set_option autoImplicit false
set_option maxHeartbeats 560000
set_option maxRecDepth 4096
variable {d t : ℕ} (L : Plan d) (p : Par) (x : Instc d)

abbrev Tag (d t : ℕ) := (List (D4.Block d) × List (Path.Index d t)) × List (Part d t)

def Auth (z : Tag d x.t) : Prop :=
  ∃ gis : ∀ k : Fin z.1.1.length, Slice.Grouped L p x ∅ [z.1.1.get k],
    z.1.2 = List.ofFn (fun k => (gis k).val) ∧
    z.2.map Part.hist = List.ofFn (fun k =>
      D4.restrictTo L.block.g p.R (Path.replayAt L p x ∅ (gis k).val) (z.1.1.get k))

def Clean (c : List (Part d t)) : Prop :=
  ¬ ((∃ I ∈ c, ∃ q ∈ D4.rows I.recd, (∃ g j, q.1.term = .u4E g j) ∨
      (D4.short q.1 = true ∧ (q.1.term = .u2lo ∨ ∃ j, q.1.term = .u2hi j))) ∨
    ∃ I ∈ c, ∃ q ∈ D4.rows I.recd, ∃ j, q.1.term = .n16E j)

def Allowed (w : Word d x.t) (z : Tag d x.t) : Prop :=
  Auth L p x z ∧
  z.1.1.Pairwise (fun a b => a.span.2 + L.block.g < b.span.1) ∧
  (∀ B ∈ z.1.1, D4.kind B.terminal ≠ .wall) ∧
  (∀ B ∈ z.1.1, P21.Transport.Clear L.block.g x.t ∅ B) ∧
  z.1.1.length ≤ x.t+1 ∧
  2 ≤ z.2.length ∧ isOpt L p x z.2 ∧ CutConnected L z.2 ∧ Clean z.2 ∧
  z.2 ∈ D4.decorate L p x w (z.2.map Part.hist) ∧
  (∀ I ∈ z.2, WF4 L.block x.t I.recd) ∧
  SelfNarrow (D4.placed z.2) univ ∧ SC.KID.ValidR2NoL3 L.block (D4.placed z.2) (D4.filterPair L x w) univ

private def entries : Finset (D4.Block d × Path.Index d x.t) :=
  (Path.indices L p x ∅).toFinset.biUnion fun i =>
    let a := Path.replayAt L p x ∅ i
    ((D4.group L.block.g a a.work []).flatten.toFinset).image (·, i)

private def archive (w : Word d x.t) : Finset (Tag d x.t) :=
  (range (x.t + 2)).biUnion fun n =>
    (univ : Finset (Fin n → ↥(entries L p x))).biUnion fun f =>
      let hs := List.ofFn fun k =>
        D4.restrictTo L.block.g p.R (Path.replayAt L p x ∅ (f k).val.2) (f k).val.1
      ((D4.decorate L p x w hs).toFinset).image fun c =>
        ((List.ofFn (fun k => (f k).val.1), List.ofFn (fun k => (f k).val.2)), c)

def universeW (w : Word d x.t) : Finset (Tag d x.t) :=
  (archive L p x w).filter (Allowed L p x w)

theorem mem_universe (w : Word d x.t) (z : Tag d x.t) :
    z ∈ universeW L p x w ↔ Allowed L p x w z := by
  refine ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨?_,h⟩⟩
  obtain ⟨gis, hi, hh⟩ := h.1
  have hb (k : Fin z.1.1.length) : (z.1.1.get k, (gis k).val) ∈ entries L p x :=
    mem_biUnion.mpr ⟨_, List.mem_toFinset.mpr (gis k).property.1, mem_image.mpr
      ⟨_, List.mem_toFinset.mpr (List.mem_flatten.mpr ⟨_, (gis k).property.2, List.mem_cons_self⟩),rfl⟩⟩
  let f : Fin z.1.1.length → ↥(entries L p x) := fun k => ⟨_,hb k⟩
  refine mem_biUnion.mpr ⟨z.1.1.length,mem_range.mpr (Nat.lt_succ_of_le h.2.2.2.2.1),
    mem_biUnion.mpr ⟨f, mem_univ _, mem_image.mpr ⟨z.2, List.mem_toFinset.mpr ?_,?_⟩⟩⟩
  · change z.2 ∈ D4.decorate L p x w (List.ofFn (fun k =>
      D4.restrictTo L.block.g p.R (Path.replayAt L p x ∅ (gis k).val) (z.1.1.get k)))
    rw [← hh]
    exact h.2.2.2.2.2.2.2.2.2.1
  · exact Prod.ext (Prod.ext (List.ofFn_get z.1.1) hi.symm) rfl

theorem mem_universe_power (hd : 2 ≤ d) (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    (z : Tag d x.t) (ha : Auth L p x z)
    (hp : z.1.1.Pairwise fun a b => a.span.2 + L.block.g < b.span.1)
    (hk : ∀ B ∈ z.1.1, D4.kind B.terminal ≠ .wall) :
    (∀ B ∈ z.1.1, P21.Transport.Clear L.block.g x.t ∅ B) ∧ z.1.1.length ≤ x.t+1 := by
  obtain ⟨gis,-,-⟩ := ha
  have hz (B : D4.Block d) (hB : B ∈ z.1.1) :
      P21.Transport.Clear L.block.g x.t ∅ B ∧ B.span.1 ≤ B.span.2 ∧ B.span.2 < x.t := by
    obtain ⟨k,rfl⟩ := List.mem_iff_get.mp hB
    have hreg := (P21.Gap.single_region hd hr hg (hk _ (List.get_mem _ k)) (gis k)).zone
    have hlt := lt_of_lt_of_le hreg.east hreg.bound
    refine ⟨?_,hreg.middle,by omega⟩
    intro i hi
    simp only [P3.Cut.blockers, mem_insert, notMem_empty, or_false] at hi
    rcases hi with rfl | rfl
    · have hw := hreg.west
      omega
    · exact Or.inr hlt
  refine ⟨fun B hB => (hz B hB).1,?_⟩
  let l := z.1.1.map (fun B => B.span.1)
  have hp' : l.Pairwise (· < ·) := by
    refine List.pairwise_map.mpr ?_
    exact hp.imp_of_mem (fun {a _} ha _ hlt => lt_of_le_of_lt
      ((hz a ha).2.1.trans (Nat.le_add_right ..)) hlt)
  have hs : l.toFinset ⊆ range (x.t+1) := by
    intro i hi
    obtain ⟨B,hB,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hi)
    exact mem_range.mpr (Nat.lt_succ_of_le ((hz B hB).2.1.trans (hz B hB).2.2.le))
  simpa only [List.toFinset_card_of_nodup hp'.nodup, card_range, l, List.length_map]
    using card_le_card hs

end CritFPTAS.CA1V2J.P16.P16K3.Inward
end
