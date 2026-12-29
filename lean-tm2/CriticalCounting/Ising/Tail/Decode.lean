import CriticalCounting.Ising.Tail.Encode
import CriticalCounting.Ising.Tail.Prefix

/-!
# The active-list decoder and the forced steps

Section 1.2 of *Critical Ising and Hard-Core Counting: compact self-contained proof* states:

> Maintain the active list of distinct vertices of the spliced word. At a repeated nonroot label,
> pop the suffix, record it as a completed child, and retain the launch frame. The inherited masks
> exclude earlier frames except this shared vertex, so the decoder recovers all child lists and
> launch positions. The next edge is forced to be the first departure of the popped cycle. Its
> older incoming predecessor is a different available nonbacktracking proposal, with probability
> at least `1/d`; it is rejected. The first outer-root return terminates.

## The decoder

The state is `none` (terminated) or `some (A, p)`: the active list `A`, stored as the list of darts
by which the active non-root vertices were entered (the active vertices are the root `x` and the
heads of `A`), and a pending forced dart `p`.  Reading a dart `f` (`dstep`):

* if `f` enters the root `x`: terminate (the first outer-root return);
* if `f` enters an active vertex `v` (a repeated non-root label): pop everything after the dart
  entering `v` (`popTo`); the first popped dart — the first departure of the popped cycle —
  becomes the pending forced dart;
* otherwise push `f`.

`decoder x` packages this as a `Tail.Machine` whose pending letter is `p`.

* `Alt W g f`: some present forward nonbacktracking step `b ≠ f` from `g` exists (the "older
  incoming predecessor" reversed).
* `ForcedW x W s g w`: reading `w` from the state `s` after the dart `g`, every letter read with a
  pending forced dart is that dart and admits an alternative step.

## Main results

* `run_sword`: for a valid stack along a `Good` slot list, read from an active list satisfying the
  frame invariant `GoodA`, the decoder ends in the state obtained by closing at `z` (terminated if
  `z = x`), every forced letter is respected and has an alternative (the reversed predecessor dart
  of the slot), and the number of forced letters is the number of cycles of the stack (plus one if
  a forced letter was pending at the start).
* `rword_decode`: for a tree with `k + 1` cycles rooted at `x`, the decoder started from the empty
  active list respects all forced letters of the word, which are exactly `k`.

## Deviations from the paper

The decoder is used only for the forced steps; the injectivity ("the decoder recovers all child
lists and launch positions") is proved directly in `CriticalCounting.Ising.Tail.Encode`
(`sword_inj`).  The alternative step is recorded as a deterministic fact (`Alt`); its probability
bound `≥ 1/d` is applied in `CriticalCounting.Ising.Tail.Main`.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset

namespace CriticalCounting.Ising

namespace WeightedMultigraph

open Proposal (dartTail dartHead rev)
open Tail

variable {V E : Type*} (H : WeightedMultigraph V E) [DecidableEq V]

/-- Pop the active list down to the dart entering `v`: returns the remaining list (ending with
that dart) and the first popped dart. `none` if `v` is not active. -/
def popTo (v : V) : List (E × Bool) → Option (List (E × Bool) × Option (E × Bool))
  | [] => none
  | b :: B => if dartHead H b = v then some ([b], B.head?) else
      (popTo v B).map fun p => (b :: p.1, p.2)

/-- The decoder states: `none` (terminated) or an active list with a pending forced dart. -/
abbrev DState (E : Type*) := Option (List (E × Bool) × Option (E × Bool))

/-- One step of the decoder with outer root `x`. -/
def dstep (x : V) : DState E → E × Bool → DState E
  | none, _ => none
  | some (A, _), f => if dartHead H f = x then none else
      some ((H.popTo (dartHead H f) A).getD (A ++ [f], none))

/-- The decoder as an automaton with pending forced letters. -/
def decoder (x : V) : Machine (E × Bool) (DState E) where
  step := H.dstep x
  pend := fun s => s.bind (·.2)

@[simp] lemma decoder_step (x : V) : (H.decoder x).step = H.dstep x := rfl

@[simp] lemma decoder_pend_some (x : V) (A : List (E × Bool)) (p : Option (E × Bool)) :
    (H.decoder x).pend (some (A, p)) = p := rfl

/-- `f` admits an alternative: a different present forward nonbacktracking step from `g`. -/
def Alt (W : Finset V) (g f : E × Bool) : Prop := ∃ b, H.StepW W g b ∧ b ≠ f

/-- Every forced letter is respected and admits an alternative. -/
def ForcedW (x : V) (W : Finset V) : DState E → E × Bool → List (E × Bool) → Prop
  | _, _, [] => True
  | s, g, f :: w => (∀ f₀, (H.decoder x).pend s = some f₀ → f = f₀ ∧ H.Alt W g f) ∧
      ForcedW x W (H.dstep x s f) f w

variable {H}

lemma forcedW_append (x : V) (W : Finset V) (s : DState E) (g : E × Bool)
    (w w' : List (E × Bool)) :
    H.ForcedW x W s g (w ++ w') ↔
      H.ForcedW x W s g w ∧ H.ForcedW x W ((H.decoder x).run s w) (lastD g w) w' := by
  induction w generalizing s g with
  | nil => simp [ForcedW]
  | cons f w ih =>
    simp only [List.cons_append, ForcedW, ih, Machine.run_cons, lastD_cons, and_assoc]
    rfl

lemma popTo_eq_none {v : V} : ∀ {A : List (E × Bool)}, v ∉ A.map (dartHead H) →
    H.popTo v A = none
  | [], _ => rfl
  | b :: B, h => by
    simp only [List.map_cons, List.mem_cons, not_or] at h
    rw [popTo, if_neg (Ne.symm h.1), popTo_eq_none h.2, Option.map_none]

lemma popTo_split {v : V} : ∀ {A₁ : List (E × Bool)} {b : E × Bool} (B : List (E × Bool)),
    v ∉ A₁.map (dartHead H) → dartHead H b = v → H.popTo v (A₁ ++ b :: B) = some (A₁ ++ [b], B.head?)
  | [], b, B, _, hb => by simp [popTo, hb]
  | c :: A₁, b, B, h, hb => by
    simp only [List.map_cons, List.mem_cons, not_or] at h
    rw [List.cons_append, popTo, if_neg (Ne.symm h.1), popTo_split B h.2 hb]
    rfl

lemma popTo_isSome {v : V} : ∀ {A : List (E × Bool)}, v ∈ A.map (dartHead H) →
    ∃ r, H.popTo v A = some r
  | [], h => by simp at h
  | b :: B, h => by
    by_cases hb : dartHead H b = v
    · exact ⟨_, by rw [popTo, if_pos hb]⟩
    · simp only [List.map_cons, List.mem_cons] at h
      obtain ⟨r, hr⟩ := popTo_isSome (h.resolve_left (Ne.symm hb))
      exact ⟨_, by rw [popTo, if_neg hb, hr]; rfl⟩

lemma popTo_append_of_mem {v : V} : ∀ {A₀ : List (E × Bool)} (a : E × Bool) (B : List (E × Bool)),
    v ∈ A₀.map (dartHead H) → H.popTo v (A₀ ++ a :: B) = H.popTo v (A₀ ++ [a])
  | [], _, _, h => by simp at h
  | b :: A₀, a, B, h => by
    by_cases hb : dartHead H b = v
    · simp only [List.cons_append, popTo, if_pos hb]
      cases A₀ <;> rfl
    · simp only [List.map_cons, List.mem_cons] at h
      simp only [List.cons_append, popTo, if_neg hb]
      rw [popTo_append_of_mem a B (h.resolve_left (Ne.symm hb))]

/-- The frame invariant of the active list `A₀ ++ [a]` (top `a`, entering the current slot): its
heads are distinct and avoid the root `x`; all frames below the top avoid the current residual
`R`; the closing vertex `z` is the root or an active vertex below the top. -/
structure GoodA (x : V) (R : Finset V) (z : V) (a : E × Bool) (A₀ : List (E × Bool)) : Prop where
  nodup : ((A₀ ++ [a]).map (dartHead H)).Nodup
  xA : x ∉ (A₀ ++ [a]).map (dartHead H)
  out : ∀ v ∈ A₀.map (dartHead H), v ∉ R
  zA : z = x ∨ z ∈ A₀.map (dartHead H)
  xR : x ∉ R

/-- Pushing a fresh dart `d` entering a vertex of `R` other than the top. -/
lemma GoodA.push {x : V} {R : Finset V} {z : V} {a : E × Bool} {A₀ : List (E × Bool)}
    (hA : H.GoodA x R z a A₀) {d : E × Bool} (hdR : dartHead H d ∈ R)
    (hda : dartHead H d ≠ dartHead H a) {z' : V} (hz' : z' = z ∨ z' = dartHead H a) :
    H.GoodA x (R.erase (dartHead H a)) z' d (A₀ ++ [a]) where
  nodup := by
    rw [List.map_append, List.nodup_append]
    refine ⟨hA.nodup, List.nodup_singleton _, fun u hu v hv huv => ?_⟩
    simp only [List.map_cons, List.map_nil, List.mem_singleton] at hv
    subst hv huv
    simp only [List.map_append, List.mem_append, List.map_cons, List.map_nil,
      List.mem_singleton] at hu
    rcases hu with hu | hu
    · exact hA.out _ hu hdR
    · exact hda hu
  xA := by
    simp only [List.map_append, List.mem_append, List.map_cons, List.map_nil,
      List.mem_singleton, not_or]
    refine ⟨by simpa using hA.xA, fun h => hA.xR (h ▸ hdR)⟩
  out := by
    intro v hv hvR
    simp only [List.map_append, List.mem_append, List.map_cons, List.map_nil,
      List.mem_singleton] at hv
    rcases hv with hv | rfl
    · exact hA.out v hv (mem_of_mem_erase hvR)
    · exact notMem_erase _ _ hvR
  zA := by
    rcases hz' with rfl | rfl
    · rcases hA.zA with h | h
      · exact Or.inl h
      · exact Or.inr (by simp [h])
    · exact Or.inr (by simp)
  xR := fun h => hA.xR (mem_of_mem_erase h)

/-- The result of closing at `z`. -/
def closeAt (x z : V) (A : List (E × Bool)) : DState E := if z = x then none else H.popTo z A

variable [Fintype V] [Fintype E] [DecidableEq E]

/-- Reading a fresh dart: push. -/
lemma dstep_push {x : V} {R : Finset V} {z : V} {a : E × Bool} {A₀ : List (E × Bool)}
    (hA : H.GoodA x R z a A₀) {d : E × Bool} (hdR : dartHead H d ∈ R)
    (hda : dartHead H d ≠ dartHead H a) (p : Option (E × Bool)) :
    H.dstep x (some (A₀ ++ [a], p)) d = some (A₀ ++ [a] ++ [d], none) := by
  have hx : dartHead H d ≠ x := fun h => hA.xR (h ▸ hdR)
  have hnone : H.popTo (dartHead H d) (A₀ ++ [a]) = none := by
    refine popTo_eq_none fun h => ?_
    simp only [List.map_append, List.mem_append, List.map_cons, List.map_nil,
      List.mem_singleton] at h
    rcases h with h | h
    · exact hA.out _ h hdR
    · exact hda h
  rw [dstep, if_neg hx, hnone]
  rfl

/-- **The decoder on a stack word.** -/
theorem run_sword (hdeg : ∀ v, H.degree v ≤ 3) (hloop : H.IsLoopless) (x : V) :
    ∀ (F : CycleForest E) (W R : Finset V) (z : V) (a d : E × Bool) (ds A₀ : List (E × Bool))
      (p : Option (E × Bool)) (g : E × Bool),
      H.Good W R z a (d :: ds) → H.GoodA x R z a A₀ → H.IsStackD H.orientT R (d :: ds) F →
      (p = none ∨ p = some d) → (p = some d → H.Alt W g d) →
      (H.decoder x).run (some (A₀ ++ [a], p)) (H.sword (d :: ds) F) = H.closeAt x z (A₀ ++ [a]) ∧
      (H.decoder x).forcedCount (some (A₀ ++ [a], p)) (H.sword (d :: ds) F) =
        F.size + (if p.isSome then 1 else 0) ∧
      H.ForcedW x W (some (A₀ ++ [a], p)) g (H.sword (d :: ds) F) := by
  intro F
  induction F with
  | nil => intro W R z a d ds A₀ p g _ _ h; exact absurd h (by simp [IsStackD])
  | skip F ih =>
    intro W R z a d ds A₀ p g hG hA hS hp hpg
    have hfirst : ∀ f₀, (H.decoder x).pend (some (A₀ ++ [a], p)) = some f₀ →
        d = f₀ ∧ H.Alt W g d := by
      intro f₀ hf₀
      have hp' : p = some f₀ := hf₀
      rcases hp with rfl | rfl
      · exact absurd hp' (by simp)
      · exact ⟨(Option.some.inj hp').symm ▸ rfl, hpg rfl⟩
    rcases ds with _ | ⟨d₂, ds⟩
    · have hF : F = .nil := by simpa only [IsStackD] using hS
      subst hF
      have hz : dartHead H d = z := by have := hG.ends; simpa [EndsAt] using this
      have hrun : (H.decoder x).run (some (A₀ ++ [a], p)) (H.sword [d] (.skip .nil)) =
          H.closeAt x z (A₀ ++ [a]) := by
        show H.dstep x (some (A₀ ++ [a], p)) d = _
        rw [dstep, hz, closeAt]
        split_ifs with hzx
        · rfl
        · obtain ⟨r, hr⟩ := popTo_isSome (H := H) (v := z) (A := A₀ ++ [a])
            (by rcases hA.zA with h | h
                · exact absurd h hzx
                · simp [h])
          rw [hr]; rfl
      refine ⟨hrun, ?_, ⟨hfirst, trivial⟩⟩
      show (if ((H.decoder x).pend (some (A₀ ++ [a], p))).isSome then 1 else 0) + 0 = _
      rw [decoder_pend_some, CycleForest.size, CycleForest.size, Nat.add_zero, Nat.zero_add]
    · have hG' := hG.skip
      have hhd := hG.head_mem
      have hta := hG.tail_eq
      have hA' := hA.push hhd.1 (by rw [← hta]; exact hhd.2) (Or.inl rfl)
      rw [← hta] at hA'
      have hpush := dstep_push hA hhd.1 (by rw [← hta]; exact hhd.2) p
      obtain ⟨h1, h2, h3⟩ := ih W _ z d d₂ ds (A₀ ++ [a]) none d hG' hA' hS (Or.inl rfl)
        (by simp)
      have hsw : H.sword (d :: d₂ :: ds) (.skip F) = d :: H.sword (d₂ :: ds) F := rfl
      refine ⟨?_, ?_, ?_⟩
      · rw [hsw, Machine.run_cons, decoder_step, hpush, h1, closeAt, closeAt]
        split_ifs with hzx
        · rfl
        · rcases hA.zA with h | h
          · exact absurd h hzx
          · rw [List.append_assoc, List.singleton_append, popTo_append_of_mem a [d] h]
      · rw [hsw, Machine.forcedCount_cons, decoder_step, hpush, h2, decoder_pend_some]
        simp only [CycleForest.size, Option.isSome_none, Bool.false_eq_true, if_false]
        omega
      · rw [hsw]
        refine ⟨hfirst, ?_⟩
        rw [hpush]
        exact h3
  | cons C K F ihK ihF =>
    intro W R z a d ds A₀ p g hG hA hS hp hpg
    have hfirst : ∀ f₀, (H.decoder x).pend (some (A₀ ++ [a], p)) = some f₀ →
        d = f₀ ∧ H.Alt W g d := by
      intro f₀ hf₀
      have hp' : p = some f₀ := hf₀
      rcases hp with rfl | rfl
      · exact absurd hp' (by simp)
      · exact ⟨(Option.some.inj hp').symm ▸ rfl, hpg rfl⟩
    obtain ⟨d', dsC', hd, hcyc, hGC, hK, hF, hnE, hE, hsw⟩ := cons_data hdeg hloop hG hS
    obtain ⟨sK, gl, hsK, hgl, -, hgleq⟩ := child_word hdeg hloop hGC hK
    have hta := hG.tail_eq
    have hcR : dartTail H d ∈ R := hG.tail_mem
    have hdR : dartHead H d ∈ R.erase (dartTail H d) := by
      rw [show dartHead H d = dartTail H d' from hGC.chain.1.symm]
      exact hGC.slots _ List.mem_cons_self
    have hda : dartHead H d ≠ dartHead H a := by
      rw [← hta]; exact (mem_erase.1 hdR).1
    have hpush := dstep_push hA (mem_of_mem_erase hdR) hda p
    have hA' := hA.push (mem_of_mem_erase hdR) hda (z' := dartTail H d) (Or.inr hta)
    rw [← hta] at hA'
    obtain ⟨k1, k2, k3⟩ := ihK W _ _ d d' dsC' (A₀ ++ [a]) none d hGC hA' hK (Or.inl rfl)
      (by simp)
    -- closing the child returns to the frame with `d` pending
    have hcx : dartTail H d ≠ x := fun h => hA.xR (h ▸ hcR)
    have hnot : dartTail H d ∉ A₀.map (dartHead H) := by
      intro h
      have := hA.nodup
      rw [List.map_append, List.nodup_append] at this
      exact this.2.2 _ h _ (by simp) hta
    have hclose : H.closeAt x (dartTail H d) (A₀ ++ [a] ++ [d]) = some (A₀ ++ [a], some d) := by
      rw [closeAt, if_neg hcx, List.append_assoc, List.singleton_append, popTo_split [d] hnot hta.symm]
      rfl
    -- the alternative: the reversed predecessor dart
    have hglC : gl.1 ∈ C := by
      rw [← hE, List.mem_toFinset, hgleq]
      exact List.mem_map_of_mem (List.mem_cons_of_mem _ (lastD_mem d' dsC'))
    have haC : a.1 ∉ C := hG.fst_notMem hS.1
    have halt : H.Alt W gl d := by
      refine ⟨rev a, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
      · rw [dartTail_rev, hgl, hta]
      · intro h
        have := congrArg Prod.fst h
        simp only [rev_fst] at this
        exact haC (this ▸ hglC)
      · rw [dartTail_rev, ← hta]; exact hG.RW hcR
      · rw [dartHead_rev]; exact hG.aW
      · intro h
        have := congrArg Prod.fst h
        rw [rev_fst] at this
        exact hG.chain.2.1 this.symm
    obtain ⟨f1, f2, f3⟩ := ihF W R z a d ds A₀ (some d) gl hG hA hF (Or.inr rfl)
      (fun _ => halt)
    have hrunK : (H.decoder x).run (some (A₀ ++ [a] ++ [d], none)) (H.sword (d' :: dsC') K) =
        some (A₀ ++ [a], some d) := by rw [k1, hclose]
    refine ⟨?_, ?_, ?_⟩
    · rw [hsw, Machine.run_cons, Machine.run_append, decoder_step, hpush, hrunK, f1]
    · rw [hsw, Machine.forcedCount_cons, Machine.forcedCount_append, decoder_step, hpush, hrunK,
        k2, f2, decoder_pend_some]
      simp only [CycleForest.size, Option.isSome_none, Option.isSome_some, Bool.false_eq_true,
        if_false, if_true]
      omega
    · rw [hsw]
      refine ⟨hfirst, ?_⟩
      rw [hpush, forcedW_append]
      refine ⟨k3, ?_⟩
      rw [hrunK, hsK, lastD_append_singleton]
      exact f3

/-- **The decoder on the word of a tree.** For a tree with `k + 1` cycles rooted at `x` (`k` =
`T.2.size`), the decoder started from the empty active list respects every forced letter of the
word, each of which admits an alternative step, and there are exactly `k` forced letters (one after
each non-root closure). -/
theorem rword_decode (hdeg : ∀ v, H.degree v ≤ 3) (hloop : H.IsLoopless) {W : Finset V} {x : V}
    {T : (_ : Finset E) × CycleForest E} (hC : T.1 ∈ H.polymersThrough x W)
    (hK : H.IsStackD H.orientT (W.erase x) (H.rootT x T.1).tail T.2) (g₀ : E × Bool) :
    H.ForcedW x W (some ([], none)) g₀ (H.rword x T) ∧
      (H.decoder x).forcedCount (some ([], none)) (H.rword x T) = T.2.size := by
  obtain ⟨d₀, d', ds', -, -, hG, hK', -, -, hw⟩ := rword_data hdeg hloop hC hK
  have hd₀ : dartHead H d₀ ∈ W.erase x := by
    rw [show dartHead H d₀ = dartTail H d' from hG.chain.1.symm]
    exact hG.slots _ List.mem_cons_self
  have hA : H.GoodA x (W.erase x) x d₀ [] :=
    ⟨by simp, by simpa using fun h => (mem_erase.1 hd₀).1 h.symm, by simp, Or.inl rfl,
      notMem_erase _ _⟩
  have hstep : H.dstep x (some ([], none)) d₀ = some ([] ++ [d₀], none) := by
    rw [dstep, if_neg (mem_erase.1 hd₀).1, popTo]; rfl
  obtain ⟨-, k2, k3⟩ := run_sword hdeg hloop x T.2 W _ x d₀ d' ds' [] none d₀ hG hA hK'
    (Or.inl rfl) (by simp)
  rw [hw]
  refine ⟨⟨fun f₀ h => by simp at h, ?_⟩, ?_⟩
  · rw [hstep]; exact k3
  · rw [Machine.forcedCount_cons, decoder_step, hstep, k2, decoder_pend_some]
    simp

end WeightedMultigraph

end CriticalCounting.Ising
