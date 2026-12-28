import CritFPTAS.CA1V2_P12_Group
import CritFPTAS.CA1V2_P21_Length

/-!
# P12. Recovering the D3 branch by W2

The branch list is kept with multiplicities until we apply Lemma B.
At fixed initial shape list the full output determines the entire path,
including the branch indices. D2 recipe fields are still separate.
-/
noncomputable section
namespace CritFPTAS.CA1V2J.P12
open Finset AH ReadoutAsm CA2 SC.Phi SC.Words D3 P21.Path
variable {d t g c₁ : ℕ} {xs ys zs : List (Item d)}
set_option maxHeartbeats 900000

def outcome (xs : List (Item d)) : List (Choice d) → List (Item d)
  | [] => xs
  | z :: q => outcome z.1.work q

theorem outcome_eq {q : List (Choice d)} (h : Route g xs q ys) : outcome xs q = ys := by
  induction h with
  | nil => rfl
  | cons _ _ ih => exact ih

theorem paths_eq (g n : ℕ) (xs : List (Item d)) :
    (enumerate g n xs).map (outcome xs) = (SC.Phi.exec g n xs).filterMap id := by
  induction n generalizing xs with
  | zero => rfl
  | succ n ih =>
    rw [enumerate,SC.Phi.exec]
    split
    · rename_i hu
      trans (((SC.Phi.step g xs).filterMap id).flatMap fun c =>
        (SC.Phi.exec g n c).filterMap id)
      swap
      · generalize SC.Phi.step g xs = s
        induction s with
        | nil => rfl
        | cons o s ih' => cases o <;> simp [List.filterMap_append] <;> exact ih'
      rw [← exact_stages _ hu,List.map_flatMap,List.flatMap_map]
      trans ((moves g xs).zipIdx.map Prod.fst).flatMap
        (fun b => (SC.Phi.exec g n b.work).filterMap id)
      · rw [List.flatMap_map]
        congr 1
        funext z
        rw [← ih,List.map_map]
        rfl
      · rw [List.zipIdx_map_fst]
    · rfl

private theorem count_kept {α : Type} [BEq α] [LawfulBEq α] (s : List (Option α)) (x : α) :
    (s.filterMap id).count x = s.count (some x) := by
  induction s with
  | nil => rfl
  | cons a l ih =>
    cases a with
    | none => simp; exact ih
    | some b => by_cases h : b = x <;> simp [h] <;> exact ih

theorem paths_nd (hx : InitOK g c₁ xs) (hg : 2 ≤ g) :
    ((enumerate g (pot xs) xs).map (outcome xs)).Nodup := by
  rw [paths_eq]
  apply List.nodup_iff_count_eq_one.mpr
  intro f hf
  obtain ⟨o,ho,he⟩ := List.mem_filterMap.mp hf
  change o = some f at he
  subst o
  rw [count_kept]
  exact (SC.Phi.lemmaB_inj hx hx hg rfl ho ho).2

theorem recover_path (hx : InitOK g c₁ xs) (hy : InitOK g c₁ ys) (hg : 2 ≤ g)
    (hs : xs.map Item.shape = ys.map Item.shape) {q q' : List (Choice d)}
    (h : Route g xs q zs) (h' : Route g ys q' zs) (hf : unfinishedAny zs = false) :
    xs = ys ∧ q = q' := by
  have hm := (enumerate_iff (le_refl (pot xs))).mpr ⟨zs,h,hf⟩
  have hm' := (enumerate_iff (le_refl (pot ys))).mpr ⟨zs,h',hf⟩
  have left : some zs ∈ SC.Phi.finals g xs := by
    have ha := List.mem_map.mpr ⟨q,hm,outcome_eq h⟩
    rw [paths_eq] at ha
    obtain ⟨o,ho,he⟩ := List.mem_filterMap.mp ha
    exact (show o = some zs from he) ▸ ho
  have right : some zs ∈ SC.Phi.finals g ys := by
    have ha := List.mem_map.mpr ⟨q',hm',outcome_eq h'⟩
    rw [paths_eq] at ha
    obtain ⟨o,ho,he⟩ := List.mem_filterMap.mp ha
    exact (show o = some zs from he) ▸ ho
  obtain rfl := (SC.Phi.lemmaB_inj hx hy hg hs left right).1
  exact ⟨rfl,List.inj_on_of_nodup_map (paths_nd hx hg) hm hm'
    ((outcome_eq h).trans (outcome_eq h').symm)⟩


open P3.Cut
variable (L : Plan d) (p : Par) (x : Instc d)

theorem starts_ok (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g) {r : Recipe d x.t} (hv : r.Valid) :
    InitOK L.block.g (L.block.g + 2) (start L p x ∅ r.src).work := by
  have hP : ∀ i ∈ insert 0 (insert x.t (∅ : Finset ℕ)), i ≤ x.t := by simp
  exact P21.initial_span hv.mem hr (Nat.le_trans (by decide : 1 ≤ 2) hg) hP
    (mem_insert_self ..) (mem_insert_of_mem (mem_insert_self ..)) le_rfl

theorem path_of_index {i : Index d x.t} (hi : i ∈ indices L p x ∅) :
    i.1.Valid ∧ Route L.block.g (start L p x ∅ i.1.src).work i.2 (replayAt L p x ∅ i).work ∧
    unfinishedAny (replayAt L p x ∅ i).work = false := by
  obtain ⟨hv,ys,hh,hf⟩ := (mem_indices L p x ∅).mp hi
  unfold replayAt
  rw [hh.work ∅]
  exact ⟨hv,hh,hf⟩

theorem path_by_shapes (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    {i j : Index d x.t} (hi : i ∈ indices L p x ∅) (hj : j ∈ indices L p x ∅)
    (hs : (start L p x ∅ i.1.src).work.map Item.shape = (start L p x ∅ j.1.src).work.map Item.shape)
    (he : (replayAt L p x ∅ i).work = (replayAt L p x ∅ j).work) :
    (start L p x ∅ i.1.src).work = (start L p x ∅ j.1.src).work ∧ i.2 = j.2 := by
  obtain ⟨vi,qi,fi⟩ := path_of_index L p x hi
  obtain ⟨vj,qj,_⟩ := path_of_index L p x hj
  rw [← he] at qj
  exact recover_path (starts_ok L p x hr hg vi) (starts_ok L p x hr hg vj) hg hs qi qj fi

theorem index_inj (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g) :
    Set.InjOn (fun i : Index d x.t => (i.1, (replayAt L p x ∅ i).work))
      {i | i ∈ indices L p x ∅} := by
  intro i hi j hj he
  obtain ⟨hs,hw⟩ := Prod.mk.inj he
  exact Prod.ext hs (path_by_shapes L p x hr hg hi hj (by rw [hs]) hw).2


/-- Only full final configurations and raw recipes are needed as
indices, after keeping the actual decorated split as the third field. -/
abbrev Raw (d t : ℕ) := Recipe d t × List (Item d) × List (Part d t)

open Classical in
def raw : Finset (Raw d x.t) :=
  (((indices L p x ∅).toFinset).sigma fun i =>
    (split L p x (replayAt L p x ∅ i)).toFinset).image fun e =>
      (e.1.1, (replayAt L p x ∅ e.1).work, e.2)

theorem sum_raw (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    (B : Finset (Name L p x)) (f : Name L p x → Part d x.t → ℝ) :
    (∑ n ∈ B, ∑ i : Fin (fiber L p x n).length, f n ((fiber L p x n).get i)) =
      ∑ z ∈ raw L p x, pieceValue (atName L p x B f) z.2.2 := by
  classical
  rw [sum_routes L p x hr hg,raw,sum_image,sum_sigma]
  intro a ha b hb he
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj he
  obtain ⟨h₃,h₄⟩ := Prod.mk.inj h₂
  have h₅ := index_inj L p x hr hg
    (show a.1 ∈ indices L p x ∅ from List.mem_toFinset.mp (mem_sigma.mp ha).1)
    (show b.1 ∈ indices L p x ∅ from List.mem_toFinset.mp (mem_sigma.mp hb).1)
    (Prod.ext h₁ h₃)
  exact Sigma.ext h₅ (heq_of_eq h₄)

end CritFPTAS.CA1V2J.P12
end
