import DegreeFree.Machine.Cut

/-! Compute marked slots from the prefix of a cyclic scan. No table
of previous answers is needed for this operation. -/
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open CriticalCounting.Threshold.Spin CriticalCounting.Threshold.Spin.Slot
open CriticalCounting.Threshold.Spin.Mixture
open CriticalCounting.Walks.Ising CriticalCounting.Walks.Ising.Lists

namespace FPTASBoth.Ising.Uniform

def seen (x : Input) (a : Port) (i j : ℕ) : List Port :=
  a :: (List.range j).flatMap fun r => (scan x (a,i,r)).elim [] (fun b => [b])

theorem seen_iff (x : Input) (a b : Point x) (i : Fin (block x)) {j : ℕ}
    (hj : j ≤ block x) :
    port b ∈ seen x (port a) i.val j ↔ b ∈ (layout x).marks a i j := by
  induction j with
  | zero => simp [seen,Layout.marks]
  | succ j ih =>
    have h : j < block x := hj
    have he : seen x (port a) i.val (j+1) = seen x (port a) i.val j ++
        (((layout x).slot (a,i,⟨j,h⟩)).map port).elim [] (fun b => [b]) := by
      rw [← scan_eq]
      simp [seen,List.range_succ,addr]
    rw [he,List.mem_append,ih h.le,Layout.marks,dite_eq_left h,Layout.slot]
    cases (layout x).scan a i ⟨j,h⟩ <;> simp [or_comm]

def pairList (b : Port) := [b,opp b]

theorem pairList_iff {m : ℕ} (a b : Slot (Fin m)) :
    port a ∈ pairList (port b) ↔ a ∈ both b := by
  rw [pairList,show opp (port b) = port (opp b) from rfl]
  simp [both]

theorem seen_poly {X : Type} {e : X ↪ List Bool} {x : X → Input} {k : X → Addr}
    (hx : ComputableInPolyTime x e encInput) (hk : ComputableInPolyTime k e encAddr) :
    ComputableInPolyTime
      (fun y => seen (x y) (k y).1 (k y).2.1 (k y).2.2) e (encList encPort) := by
  have hp := ComputableInPolyTime.fst e encUnary
  have hi := ComputableInPolyTime.snd e encUnary
  have hs := scan_poly (hx.comp hp) ((hk.fst'.comp hp).prod ((hk.snd'.fst'.comp hp).prod hi))
  have ht := optionElimWithInput (body := fun _ (b : Port) => [b]) hs
    (const (encOut := encList encPort) [])
    (cons' (ComputableInPolyTime.snd _ _) (const []))
  exact cons' hk.fst' (flatMapWith ht id' (ComputableInPolyTime.range.comp hk.snd'.snd'))

theorem pairList_poly {X : Type} {e : X ↪ List Bool} {b : X → Port}
    (hb : ComputableInPolyTime b e encPort) :
    ComputableInPolyTime (fun y => pairList (b y)) e (encList encPort) :=
  cons' hb (cons' (opp_poly hb) (const []))

variable {n : ℕ} {C : List Port} {T : Finset (Slot (Fin n))}

theorem retry_pack (a b : Slot (Fin n)) (σ : Bool) (s : ℚ) (m : Mix (Slot (Fin n))) :
    retryMix (port a) (port b) σ s (packMix m) = packMix (retryMix a b σ s m) := by
  simp only [retryMix,port_eq,mulR_pack]
  split <;> rfl

theorem cutOne_pack (hc : ∀ b, port b ∈ C ↔ b ∈ T)
    (keep : Bool) (a : Slot (Fin n)) (s : ℚ) (m : Mix (Slot (Fin n))) (l : SList (Slot (Fin n))) :
    cutOne C.toFinset keep (port a) s (packMix m) (packList l) =
      packMix (cutOne T keep a s m l) := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    obtain ⟨b,σ⟩ := p
    have h : packList ((b,σ) :: l) = (port b,σ) :: packList l := rfl
    rw [h,cutOne,cutOne]
    simp only [List.mem_toFinset,hc,retry_pack,ih]
    split_ifs <;> first | exact put_pack _ _ _ | rfl

theorem cut_pack (hc : ∀ b, port b ∈ C ↔ b ∈ T)
    (keep : Bool) (a : Slot (Fin n)) (s : ℚ) (v m : Mix (Slot (Fin n))) :
    cut C.toFinset keep (port a) s (packMix v) (packMix m) =
      packMix (cut T keep a s v m) := by
  have h (u : Mix (Slot (Fin n))) : packMix u = u.map (fun p => (p.1,packList p.2)) := rfl
  rw [cut,cut,Mixture.bind,Mixture.bind,h v,List.flatMap_map]
  simp only [cutOne_pack hc,times_pack]
  rw [h (v.flatMap _),List.map_flatMap]
  rfl

#print axioms seen_poly
end FPTASBoth.Ising.Uniform
