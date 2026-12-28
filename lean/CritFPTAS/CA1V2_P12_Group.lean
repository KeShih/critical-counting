import CritFPTAS.CA1V2_P12_Source
import CritFPTAS.CA1V2_P23_Run

/-!
# P12. The multiplicity within one final replay

A stretch sent to a wall forces an actual slice at its left endpoint.
Thus the first stretch records the number of words deferred before the
first terminal. Recover every block from the work list in its history.
-/
noncomputable section
namespace CritFPTAS.CA1V2J.P12
open Finset AH ReadoutAsm CA2 SC.Phi SC.Words D4 P21.Path
variable {d t g : ℕ} {a : Replay d t} {ys : List (Item d)}
set_option maxHeartbeats 800000

private theorem wall_open {lo hi : ℕ} {att : List (Rec d)} {ws : List (WWord d)}
    (hl : lo ≤ t) (hw : ws ≠ []) :
    ∃ b bs, wallBlocks g a lo hi att ws = b :: bs ∧ b.stretch = ws := by
  let S := (a.walls.filter (enclosed (lo, hi))).toFinset.biUnion fun z => Icc z.1 z.2
  have hc : lo ∈ D2.closeSet g t (insert lo S) :=
    mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hl),
      lo,mem_insert_self _ _,lo,mem_insert_self _ _,le_rfl,le_rfl,by omega⟩
  obtain ⟨z,hz,_⟩ := P3.exists_interval hc
  have ht : z ∈ wallSpans g a lo hi (!ws.isEmpty) := by
    have he : ws.isEmpty = false := by cases ws <;> simp_all
    rw [he]
    exact hz
  unfold wallBlocks
  split
  · rename_i he
    rw [he] at ht
    contradiction
  · exact ⟨_,_,rfl,rfl⟩

private theorem deferred {ws : List (WWord d)} {b : Block d} {bs : List (Block d)}
    (hl : ∀ y ∈ ys, y.lo ≤ t) (hw : ws ≠ []) (hm : b :: bs ∈ group g a ys ws) :
    ws.length ≤ b.stretch.length := by
  induction ys generalizing ws with
  | nil => rw [group] at hm; split at hm <;> simp at hm
  | cons y ys ih =>
    have ht := fun z hz => hl z (List.mem_cons_of_mem _ hz)
    cases y with
    | ob lo hi att =>
      rw [group] at hm
      obtain ⟨rs,_,he⟩ := List.mem_map.mp hm
      obtain ⟨b',bs',he',h⟩ := wall_open (g:=g) (a:=a) (hi:=hi) (att:=att)
        (show lo ≤ t from hl _ List.mem_cons_self) hw
      rw [he',List.cons_append] at he
      rw [← (List.cons.inj he).1,h]
    | wd u =>
      have hclose (h : b :: bs ∈ (group g a ys []).map (⟨ws,.wd u⟩ :: ·)) :
          ws.length ≤ b.stretch.length := by
        obtain ⟨_,_,he⟩ := List.mem_map.mp h
        rw [← (List.cons.inj he).1]
      rw [group] at hm
      split at hm
      · contradiction
      split at hm
      · rcases List.mem_append.mp hm with h|h
        · exact hclose h
        · exact le_trans (by simp) (ih ht (by simp) h)
      · exact hclose hm

theorem group_nd (hl : ∀ y ∈ ys, y.lo ≤ t) (ws : List (WWord d)) :
    (group g a ys ws).Nodup := by
  induction ys generalizing ws with
  | nil => rw [group]; split <;> simp
  | cons y ys ih =>
    have ht := fun z hz => hl z (List.mem_cons_of_mem _ hz)
    cases y with
    | ob lo hi att =>
      rw [group]
      exact (ih ht []).map fun _ _ he => List.append_cancel_left he
    | wd u =>
      rw [group]
      split
      · exact .nil
      have hc : ((group g a ys []).map (⟨ws, .wd u⟩ :: ·)).Nodup :=
        (ih ht []).map fun _ _ he => (List.cons.inj he).2
      split
      · refine hc.append (ih ht _) ?_
        intro bs hb hb'
        obtain ⟨rs,_,rfl⟩ := List.mem_map.mp hb
        have h := deferred ht (by simp) hb'
        simp at h
      · exact hc

private theorem restrict_inj (g R : ℕ) (a : Replay d t) :
    Function.Injective (restrictTo g R a) := by
  rintro ⟨u,y⟩ ⟨v,z⟩ h
  have e : u.map Item.wd ++ [y] = v.map Item.wd ++ [z] := congrArg Replay.work h
  obtain ⟨h₁,h₂⟩ := List.append_inj e (by
    have := congrArg List.length e
    simp at this ⊢
    exact this)
  have h₃ : u = v := List.map_injective_iff.mpr (fun _ _ he => Item.wd.inj he) h₁
  simp_all

variable (L : Plan d) (p : Par) (x : Instc d)

/-- Projection through the two products in D4.decorate. This is the
list projection used in P25_R12.history, including wired frames. -/
private theorem product_hist {α β γ : Type} (xs : List α) (f : α → List β)
    (u : α → γ) (v : β → γ) (h : ∀ a b, b ∈ f a → v b = u a)
    {ys : List β} (hm : ys ∈ D4.product (xs.map f)) : ys.map v = xs.map u := by
  induction xs generalizing ys with
  | nil => simp [D4.product] at hm; simp [hm]
  | cons a l ih =>
    rw [List.map_cons,D4.product] at hm
    obtain ⟨b,hb,hs⟩ := List.mem_flatMap.mp hm
    obtain ⟨bs,hbs,rfl⟩ := List.mem_map.mp hs
    rw [List.map_cons,List.map_cons,h _ _ hb,ih hbs]

theorem menu_hist {hs : List (Replay d x.t)} {c : List (Part d x.t)}
    (hc : c ∈ menus L p x hs) : c.map Part.hist = hs := by
  classical
  obtain ⟨w,_,hw⟩ := mem_biUnion.mp hc
  obtain ⟨fs,hfs,h⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp hw)
  obtain ⟨us,hu,he⟩ := List.mem_filterMap.mp h
  have hf := product_hist hs (frames L p x w) id Frame.hist (by
    intro a b hb
    obtain ⟨_,_,h₁⟩ := List.mem_flatMap.mp hb
    obtain ⟨_,_,h₂⟩ := List.mem_flatMap.mp h₁
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp h₂
    rfl) hfs
  rw [List.map_id] at hf
  have hg := product_hist fs (wire x w (fs.flatMap fun F => declarations L x w F.hist F.recd)
    (fs.flatMap fun F => D4.rows F.recd)) Frame.hist Frame.hist (by
      intro a b hb
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hb
      rfl) hu
  dsimp only at he
  split at he
  · cases he
    rw [List.map_map]
    exact hg.trans hf
  · contradiction

theorem split_nd {b : Replay d x.t} (hl : ∀ y ∈ b.work, y.lo ≤ x.t) :
    (split L p x b).Nodup := by
  classical
  unfold split
  split
  · simp
  split
  · simp
  refine List.nodup_flatMap.mpr ⟨fun _ _ => (nodup_toList _).filter _,?_⟩
  apply (group_nd (a:=b) (g:=L.block.g) hl []).imp
  intro u v huv c hu hv
  have he := (menu_hist L p x (Finset.mem_toList.mp (List.mem_filter.mp hu).1)).symm.trans
    (menu_hist L p x (Finset.mem_toList.mp (List.mem_filter.mp hv).1))
  exact huv (List.map_injective_iff.mpr (restrict_inj _ _ _) he)

theorem final_nd (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g) {b : Replay d x.t}
    (hb : b ∈ finals L p x ∅) : (split L p x b).Nodup := by
  have hi := (P23.sentinel_valid L p x (n:=rounds L p x ∅) hr hg hb).1
  have ht := P23.time_bound L p x (n:=rounds L p x ∅) hr hg hb
  exact split_nd L p x fun y hy => (hi.lohi y hy).trans (ht y hy)

open Classical in
theorem sum_routes (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    (B : Finset (Name L p x)) (f : Name L p x → Part d x.t → ℝ) :
    (∑ n ∈ B, ∑ i : Fin (fiber L p x n).length, f n ((fiber L p x n).get i)) =
      ∑ i ∈ (indices L p x ∅).toFinset, ∑ c ∈ (split L p x (replayAt L p x ∅ i)).toFinset,
        pieceValue (atName L p x B f) c := by
  rw [sum_paths]
  refine sum_congr rfl fun i hi => (List.sum_toFinset _ (final_nd L p x hr hg ?_)).symm
  rw [finals_eq]
  exact List.mem_map_of_mem (List.mem_toFinset.mp hi)

end CritFPTAS.CA1V2J.P12
end
