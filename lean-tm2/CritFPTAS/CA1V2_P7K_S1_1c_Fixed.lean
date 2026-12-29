import CritFPTAS.CA1V2_P7K_S1_1c_Rows
import CritFPTAS.CA1V2_P7_alt_agy_Geom

/-!
# CA-1 v2, P7K, Step 1, piece 1c: fixed spans stay inside obstacles

For piece 1c (`P7K.Piece1c`). The fixed spans of a replay (`D2.fixedSpans`, the participating
spans with a W9 witness, CA1V2_D2.lean:273) lie inside obstacles of the initial work list
(`P3.Coordinates.fixed_covered`). The D3 moves keep every obstacle position inside an obstacle
(`P3.Barrier.Protected.move`) and do not change the fixed list (`D3.advance`), so on every layer
each fixed position is held by an obstacle (`layer_fixed_held1c`; the induction is that of
`P3.Barrier.layer_protected`, CA1V2_P3_Geometry.lean:216).

Consequence for the wall decorations of D4 (CA1V2_D4.lean:537–540, cover.md:22): the stars of a
wall block lie in its terminal slice (`wall_star_spans`), so their bases are at or after the
terminal mark minus one.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P3
open Finset AH ReadoutAsm CA2 SC.Phi SC.Words SC.Phi.N SC.Phi.N.lemmaB_inj_aux D3

namespace Barrier
variable {d : ℕ} (p : Par) (x : Instc d) (L : Plan d) (w : Word d x.t)

/-- The fixed positions of a replay, with the end sentinel. -/
def fixedPos1c (a : Replay d x.t) : Finset ℕ :=
  insert x.t (a.fixed.toFinset.biUnion fun u => Icc u.1 u.2)

theorem layer_fixed_protected1c (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g) {n : ℕ} {a : Replay d x.t}
    (ha : a ∈ layer L p x w n) : Protected (fixedPos1c x a) x.t a.work := by
  induction n generalizing a with
  | zero =>
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp ha
    have hP : ∀ i ∈ insert 0 (insert x.t (permanents x.P w)), i ≤ x.t := by
      simp only [mem_insert]
      rintro i (rfl | rfl | hi)
      · exact Nat.zero_le _
      · exact le_rfl
      · exact perm_bound x w i hi
    have hst := start_protected p.R L.block.g s hP (mem_insert_of_mem (mem_insert_self ..)) hs
    refine ⟨?_, hst.last⟩
    intro i hi
    simp only [fixedPos1c, mem_insert, mem_biUnion, List.mem_toFinset] at hi
    rcases hi with rfl | ⟨u, hu, hiu⟩
    · obtain ⟨y, hy, hyt, -⟩ := hst.last
      exact ⟨y, List.mem_of_getLast? hy, hyt⟩
    · exact Coordinates.fixed_covered (by omega) hP (mem_insert_self ..)
        (mem_insert_of_mem (mem_insert_self ..)) hs hu i hiu
  | succ n ih =>
    rw [layer_succ] at ha
    obtain ⟨a',ha',h⟩ := List.mem_flatMap.mp ha
    unfold reduce at h
    split at h
    · obtain ⟨⟨r,i⟩,hi,rfl⟩ := List.mem_map.mp h
      have hm : r ∈ moves L.block.g a'.work :=
        List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp hi)
      unfold moves at hm
      cases hf : focus a'.work with
      | none => simp [hf] at hm
      | some win =>
        obtain ⟨pre,b,v,c,post⟩ := win
        rw [hf] at hm
        obtain ⟨es,_,hy0⟩ := List.mem_filterMap.mp hm
        obtain ⟨y,hy,rfl⟩ := Option.map_eq_some_iff.mp hy0
        have he := (focus_spec hf).1
        have hv := (layer_valid p x L w hr hg ha').1
        have hgap := hv.gap
        rw [he] at hgap
        have h := gap_win hgap
        exact (ih ha').move he (nw_pres (b := b) (c := c) (v := v) (by omega) (by omega)
          (hv.lohi (.wd v) (by rw [he]; simp)) (hv.lohi b (by rw [he]; simp))
          (hv.lohi c (by rw [he]; simp)) hy)
    · rw [List.mem_singleton] at h
      exact h ▸ ih ha'

/-- **Every fixed position of a layer replay is held by an obstacle.** -/
theorem layer_fixed_held1c (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g) {n : ℕ} {a : Replay d x.t}
    (ha : a ∈ layer L p x w n) :
    ∀ u ∈ a.fixed, ∀ i ∈ Icc u.1 u.2, ∃ y ∈ a.work, Holds y i := by
  intro u hu i hi
  refine (layer_fixed_protected1c p x L w hr hg ha).holds i ?_
  simp only [fixedPos1c, mem_insert, mem_biUnion, List.mem_toFinset]
  exact Or.inr ⟨u, hu, hi⟩

end Barrier
end CritFPTAS.CA1V2J.P3

namespace CritFPTAS.CA1V2J.P7K.S1.C1c
open Finset AH ReadoutAsm CA2 SC.Phi SC.Words

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

variable {d : ℕ}

/-- The attachments of a wall block lie in its terminal slice (`D4.sliceItem`). -/
theorem group_att {t g : ℕ} {a : Replay d t} :
    ∀ (ys : List (Item d)) (ws : List (WWord d)) (bs : List (D4.Block d)),
      bs ∈ D4.group g a ys ws → ∀ B ∈ bs, ∀ f e att, B.terminal = .ob f e att →
        ∀ r ∈ att, f ≤ r.s ∧ r.e ≤ e := by
  have hwall : ∀ (lo hi : ℕ) (att0 : List (Rec d)) (ws : List (WWord d)),
      ∀ B ∈ D4.wallBlocks g a lo hi att0 ws, ∀ f e att, B.terminal = .ob f e att →
        ∀ r ∈ att, f ≤ r.s ∧ r.e ≤ e := by
    intro lo hi att0 ws B hB f e att hBt r hr
    unfold D4.wallBlocks at hB
    split at hB
    · simp at hB
    · rename_i z zs _
      have key : ∀ u : D2.Span, D4.sliceItem att0 u = .ob f e att → f ≤ r.s ∧ r.e ≤ e := by
        intro u hu
        unfold D4.sliceItem at hu
        simp only [Item.ob.injEq] at hu
        obtain ⟨rfl, rfl, rfl⟩ := hu
        obtain ⟨-, hr'⟩ := List.mem_filter.mp hr
        simpa [D4.enclosed] using hr'
      rcases List.mem_cons.mp hB with rfl | hB
      · exact key z hBt
      · obtain ⟨u, -, rfl⟩ := List.mem_map.mp hB
        exact key u hBt
  intro ys
  induction ys with
  | nil =>
    intro ws bs hbs B hB
    rw [D4.group] at hbs
    split at hbs
    · rcases List.mem_singleton.mp hbs with rfl
      simp at hB
    · simp at hbs
  | cons y ys ih =>
    intro ws bs hbs B hB
    cases y with
    | ob lo hi att0 =>
      rw [D4.group] at hbs
      obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hbs
      rcases List.mem_append.mp hB with hB | hB
      · exact hwall lo hi att0 ws B hB
      · exact ih [] l hl B hB
    | wd v =>
      rw [D4.group] at hbs
      split at hbs
      · simp at hbs
      · have hclose : ∀ bs ∈ (D4.group g a ys []).map (⟨ws, .wd v⟩ :: ·), ∀ B ∈ bs,
            ∀ f e att, B.terminal = .ob f e att → ∀ r ∈ att, f ≤ r.s ∧ r.e ≤ e := by
          intro bs hbs B hB
          obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hbs
          rcases List.mem_cons.mp hB with rfl | hB
          · intro f e att h; cases h
          · exact ih [] l hl B hB
        split at hbs
        · rcases List.mem_append.mp hbs with hbs | hbs
          · exact hclose bs hbs B hB
          · exact ih _ bs hbs B hB
        · exact hclose bs hbs B hB

section Wall
variable {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t}

/-- **The stars of a wall block lie in its terminal slice** (cover.md:22: "Each participating
decoration of a wall uses its own paid stars"): every fixed span of the restricted replay and
every attachment of the terminal lies in `[f, e]`. -/
theorem wall_star_spans (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g) {r : Replay d x.t}
    (hres : r ∈ P7.residual L p x w) {bs : List (D4.Block d)}
    (hbs : bs ∈ D4.group L.block.g r r.work []) {B : D4.Block d} (hB : B ∈ bs)
    {f e : ℕ} {att : List (Rec d)} (hterm : B.terminal = .ob f e att) {z : D2.Span}
    (hz : z ∈ (D4.restrictTo L.block.g p.R r B).fixed ∨ ∃ a ∈ att, z = (a.s, a.e)) :
    f ≤ z.1 ∧ z.2 ≤ e := by
  rcases hz with hz | ⟨a, ha, rfl⟩
  · have hfin : r ∈ finals L p x (permanents x.P w) := (List.mem_filter.mp hres).1
    change r ∈ P3.layer L p x w (rounds L p x (permanents x.P w)) at hfin
    have hinv := (P3.layer_valid p x L w hr hg hfin).1
    have hbd := P7.Stretch.bounds_layer hr hg hfin
    have hheld := P3.Barrier.layer_fixed_held1c p x L w hr hg hfin
    obtain ⟨-, hwall, -⟩ := P7.altAgy.group_block_origin x hinv hbd (pre := []) (ws := [])
      (by simp) hbs B hB
    obtain ⟨lo, hi, att0, stop, -, -, hfl, hob⟩ := hwall f e att hterm
    change z ∈ r.fixed.filter _ at hz
    obtain ⟨hzr, hzc⟩ := List.mem_filter.mp hz
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not,
      D4.enclosed] at hzc
    obtain ⟨⟨hz1, hz2⟩, hnd⟩ := hzc
    have hspan2 : B.span.2 = e := by
      unfold D4.Block.span; rw [hterm]; rfl
    have hord : z.1 ≤ z.2 := by
      by_contra hlt
      apply hnd
      rw [Finset.Icc_eq_empty (by omega)]
      exact Finset.disjoint_empty_right _
    obtain ⟨y, hy, hyz⟩ := hheld z hzr z.1 (Finset.mem_Icc.mpr ⟨le_rfl, hord⟩)
    cases y with
    | wd _ => exact absurd hyz (by simp [P3.Barrier.Holds])
    | ob y1 y2 yatt =>
      simp only [P3.Barrier.Holds] at hyz
      rcases hob _ hy rfl with h | h
      · simp only [Item.hi] at h
        omega
      · simp only [Item.lo] at h
        refine ⟨?_, by omega⟩
        by_cases hs : B.stretch = []
        · have : B.span.1 = f := by
            unfold D4.Block.span; rw [hs, hterm]; rfl
          omega
        · rw [hfl hs]; omega
  · exact group_att r.work [] bs hbs B hB f e att hterm a ha

end Wall

end CritFPTAS.CA1V2J.P7K.S1.C1c
end
