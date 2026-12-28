import CritFPTAS.CA1V2_P16K3_WallAdded
import CritFPTAS.CA1V2_P22K_A2_2b1_cx_Group
import CritFPTAS.CA1V2_P22K_A2_2b2_cx_Focus
import CritFPTAS.CA1V2_P22K_A2_2b2_cx_Start

/-! Attachments on a restricted replay. Each new attachment lies in the
same block as its issuer. The final wall cut selects the records between
its two endpoints, in strictly increasing order of their starts. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.ReqWall
open Finset AH ReadoutAsm CA2 SC.Phi SC.Words P7.Shuffle altAgy.W2
open P22.K.A22.Back
open private P4.Has P4.region P4.Apart P4.contains_of_cover P4.accounts
  P4.Slices P4.Slices.sep P4.Slices.ord P4.grouped_slices P4.piece_gap
  P4.piece_bounds P4.last_mem from CritFPTAS.CA1V2_P4
open private P22.K.A22.Back.no_att from CritFPTAS.CA1V2_P22K_A2_2b2_cx_Start
open private P22.K.A22.Back.att_after from CritFPTAS.CA1V2_P22K_A2_2b2_cx_Focus
open private P22.K.A22.CX.tile_info from CritFPTAS.CA1V2_P22K_A2_2b1_cx_Group
open scoped Classical

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 4096

variable {d t g : ℕ} {bs : List (D4.Block d)} {b : D4.Block d}
  {a : Replay d t} {r : D3.Move d}

/-- Record starts determine block membership even if the surrounding
obstacle will be sliced into several final walls. -/
def kept (b : D4.Block d) (a : Replay d t) : Set (SC.Phi.Rec d) :=
  {z | z ∈ attached a.work ∧ D4.inside b.span z.s}

theorem kept_begin (b : D4.Block d) (g R : ℕ) (P : Finset ℕ) (s : Source d t) :
    kept b (D2.beginReplay g R P s) = ∅ := by
  apply Classical.byContradiction
  intro hne
  obtain ⟨z,hz⟩ := Set.nonempty_iff_ne_empty.mpr hne
  exact P22.K.A22.Back.no_att (g := g) (R := R) (P := P) s z hz.1

private theorem swept_iff (hg : 2 ≤ g) (hh : SweptSpan r)
    (hsep : (bs.map D4.Block.span).Pairwise (P4.Apart g)) (hb : b ∈ bs)
    (hc : ∀ i ∈ P4.region r.hull, P4.Has (bs.map D4.Block.span) i)
    {n : ℕ} (hn : r.hull.1 ≤ n ∧ n ≤ r.hull.2) :
    D4.inside b.span n = true ↔ swept b r = true := by
  have hg' : 1 ≤ g := by omega
  constructor
  · intro h
    have hin : n ∈ P4.region b.span := mem_Icc.mpr (of_decide_eq_true h)
    have he := P4.contains_of_cover hg' hsep (List.mem_map_of_mem hb) hin (mem_Icc.mpr hn) hc
    exact decide_eq_true ⟨he.1.trans hh.hit.1,hh.hit.2.trans he.2⟩
  · intro h
    have he := of_decide_eq_true (hull_inside hg' hsep hb hh hc h)
    exact decide_eq_true ⟨he.1.trans hn.1,hn.2.trans he.2⟩

theorem kept_step (hd : 2 ≤ d) (hg : 2 ≤ g) (hi : SC.Phi.Inv g a.work)
    (hr : r ∈ D3.moves g a.work)
    (hsep : (bs.map D4.Block.span).Pairwise (P4.Apart g)) (hb : b ∈ bs)
    (hc : ∀ i ∈ P4.region r.hull, P4.Has (bs.map D4.Block.span) i)
    (P : Finset ℕ) (i : ℕ) :
    kept b (D3.advance g P a r i) =
      kept b a ∪ (if swept b r then {z | z ∈ addition r} else ∅) := by
  ext z
  have hin (hz : z ∈ addition r) : D4.inside b.span z.s = true ↔ swept b r = true := by
    obtain ⟨h₁,h₂,h₃⟩ := addition_bounds hd hg hi hr z hz
    exact swept_iff hg (swept_span hd hg hi hr) hsep hb hc ⟨h₁,h₂.trans h₃⟩
  change z ∈ attached r.work ∧ D4.inside b.span z.s = true ↔ _
  rw [P22.K.A22.Back.att_after hr (att_eq hd hg hi hr) z,Set.mem_union]
  by_cases hs : swept b r = true
  · rw [if_pos hs]
    exact ⟨fun h => h.1.elim (fun hz => .inl ⟨hz,h.2⟩) Or.inr,
      fun h => h.elim (fun hz => ⟨.inl hz.1,hz.2⟩)
        (fun hz => ⟨.inr hz,(hin hz).mpr hs⟩)⟩
  · simp only [if_neg hs,Set.mem_empty_iff_false,or_false]
    exact ⟨fun h => ⟨h.1.resolve_right (fun hz => hs ((hin hz).mp h.2)),h.2⟩,
      fun h => ⟨.inl h.1,h.2⟩⟩

variable {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t}
  {u v : Replay d x.t} {cs : List (D4.Block d)} {c : D4.Block d}
  {j e : ℕ} {att att' : List (SC.Phi.Rec d)}

theorem kept_terminal (hd : 2 ≤ d) (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    (ha : u ∈ finals L p x (permanents x.P w))
    (hbs : bs ∈ D4.group L.block.g u u.work []) (hb : b ∈ bs)
    (ht : b.terminal = .ob j e att) :
    (∀ z : SC.Phi.Rec d, z ∈ att ↔ z ∈ kept b u ∧ j ≤ z.s ∧ z.s ≤ z.e ∧ z.e ≤ e) ∧
      att.Pairwise (fun z z' => z.s < z'.s) := by
  have hreach : Reachable L p x w u := ⟨hd,hr,hg,rounds L p x (permanents x.P w),ha⟩
  have hu := hreach.good
  obtain ⟨n,hn⟩ := hreach.mem
  have hc := P4.accounts hd p x L w hr hg hn
  obtain ⟨hs,_⟩ := P4.grouped_slices (show 1 ≤ L.block.g by omega) hu.inv hu.bound hc
    (ws := []) (xs := u.work) (by simp) (by simp) (P3.separated hu.inv.gap hu.inv.lohi) hbs
  have ord (y) (hy : y ∈ b.work) := P4.Slices.ord hs y (List.mem_flatMap.mpr ⟨_,hb,hy⟩)
  have hi := P4.piece_bounds (P4.piece_gap (P4.Slices.sep hs) hb) ord (P4.last_mem b)
  obtain ⟨_,hm,ho⟩ := P22.K.A22.CX.tile_info hu hbs hb (by rw [ht]; rfl)
  rw [ht] at hi hm ho
  change b.span.1 ≤ j ∧ e ≤ b.span.2 at hi
  change ∀ z : SC.Phi.Rec d, z ∈ att ↔ z ∈ attached u.work ∧
    j ≤ z.s ∧ z.s ≤ z.e ∧ z.e ≤ e at hm
  refine ⟨fun z => (hm z).trans ⟨fun h => ⟨⟨h.1,?_⟩,h.2⟩,
    fun h => ⟨h.1.1,h.2⟩⟩,ho⟩
  exact decide_eq_true ⟨hi.1.trans h.2.1,h.2.2.1.trans (h.2.2.2.trans hi.2)⟩

/-- Two terminal walls with equal endpoints and equal local additions
carry the same ordered attachment list. -/
theorem kept_eq (hd : 2 ≤ d) (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    (ha : u ∈ finals L p x (permanents x.P w))
    (hbs : bs ∈ D4.group L.block.g u u.work []) (hb : b ∈ bs)
    (ht : b.terminal = .ob j e att)
    (ha' : v ∈ finals L p x (permanents x.P w))
    (hbs' : cs ∈ D4.group L.block.g v v.work []) (hb' : c ∈ cs)
    (ht' : c.terminal = .ob j e att')
    (he : kept b u = kept c v) : att = att' := by
  obtain ⟨hm,ho⟩ := kept_terminal hd hr hg (w := w) ha hbs hb ht
  obtain ⟨hm',ho'⟩ := kept_terminal hd hr hg (w := w) ha' hbs' hb' ht'
  apply list_eq_of_pairwise_lt_toFinset_eq (fun z : SC.Phi.Rec d => z.s) ho ho'
  ext z
  rw [List.mem_toFinset,List.mem_toFinset,hm,hm',he]

end CritFPTAS.CA1V2J.P16.P16K3.ReqWall
end
