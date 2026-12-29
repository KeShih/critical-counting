import FPTASBoth.Ising.DP.Assemble

/-! Step 2. Materialize each successive iterate, checking a polynomial
length cap. On real inputs the list count is bounded by M and each weight
has denominator dividing M. The resulting bound only uses data present
in the encoded pair input. -/

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open CriticalCounting.Walks.Ising CriticalCounting.Walks.Ising.Table
open CriticalCounting.Ising.Cost CriticalCounting.Walks.Cost.IsingRun

namespace FPTASBoth.Ising.DP

abbrev pairSetup (p : PairData) : Setup := p.1.1.1
abbrev pairM (p : PairData) : ℕ := (pairSetup p).2.2.1
abbrev pairJ (p : PairData) : ℕ := (pairSetup p).2.2.2.1
abbrev pairN (p : PairData) : ℕ := (pairSetup p).2.2.2.2

def pairR (Δ : ℕ) (p : PairData) : ℕ :=
  pairN p + (pairSetup p).1.1.1.length + Δ + 2

def pairBound (Δ : ℕ) (p : PairData) : ℕ := mixBits (pairR Δ p) (pairM p + pairM p) (pairM p)

theorem pairSetup_poly : ComputableInPolyTime pairSetup encPair encSetup :=
  (ComputableInPolyTime.fst encRowJob encDart).fst'.fst'

theorem pairJ_poly : ComputableInPolyTime pairJ encPair encUnary :=
  pairSetup_poly.snd'.snd'.snd'.fst'

theorem pairBound_poly (Δ : ℕ) :
    PolyBounded (fun p : PairData => (encPair p).length) (pairBound Δ) := by
  have hn := pairSetup_poly.snd'.snd'.snd'.snd'
  have hm := length_list' pairSetup_poly.fst'.fst'.fst'
  have hR : ComputableInPolyTime (pairR Δ) encPair encUnary :=
    unary_add' (unary_add' (unary_add' hn hm) (ComputableInPolyTime.const Δ))
      (ComputableInPolyTime.const 2)
  have hM : ComputableInPolyTime pairM encPair encUnary := pairSetup_poly.snd'.snd'.fst'
  have hr : PolyBounded (fun p : PairData => (encPair p).length) (pairR Δ) := by
    simpa only [encUnary_apply,List.length_replicate] using hR.polyBounded_length
  have ha : PolyBounded (fun p : PairData => (encPair p).length) pairM := by
    simpa only [encUnary_apply,List.length_replicate] using hM.polyBounded_length
  have hd := ((PolyBounded.const 6).mul hr).add (.const 10)
  have hs := ((PolyBounded.const 2).mul hd).add (.const 2)
  have hl := hr.mul (((PolyBounded.const 2).mul hs).add (.const 1))
  have ht := (((PolyBounded.const 4).mul (ha.add ha)).add (.const 7)).add hl
  exact ha.mul (((PolyBounded.const 2).mul ht).add (.const 1))

variable {Δ : ℕ} (hΔ : 3 ≤ Δ)

def iterState (p : PairJob Δ) (i : ℕ) : Mix Dart := packMix (continuation hΔ p i)

theorem iterState_length (p : PairJob Δ) (i : ℕ) :
    (encMix (iterState hΔ p i)).length ≤ pairBound Δ (pairInput hΔ p) := by
  let j := p.1.1.val.1
  let h := p.1.1.val.2
  let M := countM Δ j.val.1
  let F := entry hΔ j (h+1) p.2
  let R := nV j + j.val.1.val.2.1.length + Δ + 2
  have hn : j.val.1.val.1 ≤ nV j :=
    Nat.le_mul_of_pos_right _ (show 0 < Δ by omega)
  have hw : j.val.1.val.1 + j.val.1.val.2.1.length + Δ + 2 ≤ R := by unfold R; omega
  have hm := job_M_pos hΔ j
  change (encMix (packMix (continuation hΔ p i))).length ≤ mixBits R (M+M) M
  refine mix_length hw _
    (length_iterU_le_M (actualNet j) (actualList j) (pivot hΔ j) (dep hΔ j)
      h hm p.1.2 p.2 F i) ?_ ?_
  · intro q hq
    have ht := wit_iterU (actualNet j) (actualList j) (pivot hΔ j) (dep hΔ j)
      h hm p.1.2 p.2 F i q hq
    exact ht.sizeQ_le.trans (Nat.add_le_add (size_le_self _) (size_le_self _))
  · intro q hq
    have ht := entry_length_iterU (actualNet j) (actualList j) (pivot hΔ j) (dep hΔ j)
      h M p.1.2 p.2 F i q hq
    have hl : q.2.length ≤ nV j := by simpa [nV, ActualPort] using ht
    unfold R
    omega

abbrev Iteration (Δ : ℕ) := {z : PairJob Δ × ℕ // z.2 < countJ Δ z.1.1.1.val.1.val.1}
abbrev IterInput := PairData × Mix Dart
abbrev encIterInput : IterInput ↪ List Bool := encProd encPair encMix

def iterInput (z : Iteration Δ) : IterInput :=
  (pairInput hΔ z.val.1,iterState hΔ z.val.1 z.val.2)

def iterResult (z : Iteration Δ) : Mix Dart := iterState hΔ z.val.1 (z.val.2+1)

theorem pair_of_iteration
    (hf : Realize encIterInput (iterInput hΔ) encMix (iterResult hΔ)) :
    Realize encPair (pairInput hΔ) encMix (pairResult hΔ) := by
  have hn : Realize encPair (pairInput hΔ) encUnary
      (fun p => countJ Δ p.1.1.val.1.val.1) :=
    ⟨pairJ,pairJ_poly,fun _ => rfl⟩
  have h₀ : Realize encPair (pairInput hΔ) encMix (fun p => iterState hΔ p 0) :=
    Realize.const _ _ _ [(1,[])]
  obtain ⟨P,hP⟩ := (pairBound_poly Δ).exists_polynomial
  exact Realize.trace (state := iterState hΔ) hn h₀ hf P
    (fun p i _ => (iterState_length hΔ p i).trans (hP (pairInput hΔ p)))

end FPTASBoth.Ising.DP
