import FPTASBoth.Realize
import FPTASBoth.BitLength
import CriticalCounting.Walks.HardCore.Arith
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv

/-! Binary bisection with one uniform test machine. The endpoint may have
exponential value. Only the number of rounds must be computed in unary. -/

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open CriticalCounting.Walks.HardCore.Arith

namespace FPTASBoth.Bisection

abbrev Bounds := ℕ × ℕ
abbrev encBounds := encProd encNat encNat

def step (test : ℕ → Bool) (p : Bounds) : Bounds :=
  if decide (p.1 + 1 < p.2) then
    let j := (p.1+p.2)/2
    if test j then (j,p.2) else (p.1,j)
  else p

theorem limits (test : ℕ → Bool) (H i : ℕ) :
    let p := (step test)^[i] (0,H)
    p.1 ≤ p.2 ∧ p.2 ≤ H := by
  induction i with
  | zero => exact ⟨Nat.zero_le _,le_rfl⟩
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    let p := (step test)^[i] (0,H)
    have hl : p.1 ≤ p.2 := ih.1
    have hr : p.2 ≤ H := ih.2
    change (step test p).1 ≤ (step test p).2 ∧ (step test p).2 ≤ H
    unfold step
    split
    · dsimp only
      split <;> simp only <;> omega
    · exact ⟨hl,hr⟩

theorem size (test : ℕ → Bool) (H i : ℕ) :
    (encBounds ((step test)^[i] (0,H))).length ≤ 3 * (encNat H).length + 1 := by
  let p := (step test)^[i] (0,H)
  have h : p.1 ≤ p.2 ∧ p.2 ≤ H := limits test H i
  have ha := Nat.size_le_size (h.1.trans h.2)
  have hb := Nat.size_le_size h.2
  change (encBounds p).length ≤ _
  rw [length_encProd,BitLength.binary,BitLength.binary,BitLength.binary]
  unfold CriticalCounting.Ising.Cost.sizeN
  omega

theorem correct {H : ℕ} {p q : ℕ → Bool} (h : ∀ j ≤ H, p j = q j)
    (n lo hi : ℕ) (hlo : lo ≤ hi) (hhi : hi ≤ H) :
    ((step p)^[n] (lo,hi)).1 = bisect q n lo hi := by
  induction n generalizing lo hi with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, bisect]
    by_cases he : hi ≤ lo+1
    · have hs : step p (lo,hi) = (lo,hi) := by simp [step,not_lt.mpr he]
      have ht : bisect q n lo hi = lo := by
        cases n <;> simp [bisect,he]
      rw [if_pos he,hs,ih lo hi hlo hhi,ht]
    · have hh : lo+1 < hi := by omega
      have hm := h ((lo+hi)/2) (by omega)
      simp only [step, hh, decide_true, if_true, he, if_false, hm]
      split
      · exact ih _ _ (by omega) hhi
      · exact ih _ _ (by omega) (by omega)

variable {A : Type} {e : A ↪ List Bool}

theorem step_poly {p : A × ℕ → Bool}
    (hp : ComputableInPolyTime p (encProd e encNat) encBool) :
    ComputableInPolyTime (fun z : A × Bounds => step (fun j => p (z.1,j)) z.2)
      (encProd e encBounds) encBounds := by
  have ha := ComputableInPolyTime.fst e encBounds
  have hb := ComputableInPolyTime.snd e encBounds
  have hl := hb.fst'
  have hr := hb.snd'
  have hm := binary_div' (binary_add' hl hr) (ComputableInPolyTime.const 2)
  exact ComputableInPolyTime.ite
    (binary_lt' (binary_add' hl (ComputableInPolyTime.const 1)) hr)
    (ComputableInPolyTime.ite (hp.comp (ha.prod hm)) (hm.prod hr) (hl.prod hm)) hb

theorem run_poly {p : A × ℕ → Bool} {n H : A → ℕ}
    (hp : ComputableInPolyTime p (encProd e encNat) encBool)
    (hn : ComputableInPolyTime n e encUnary) (hh : ComputableInPolyTime H e encNat) :
    ComputableInPolyTime (fun a => ((step (fun j => p (a,j)))^[n a] (0,H a)).1)
      e encNat := by
  have hb := ((PolyBounded.const 3).mul hh.polyBounded_length).add (.const 1)
  exact (iterateWith (par := id) (step := fun a => step (fun j => p (a,j)))
    ComputableInPolyTime.id' hn ((ComputableInPolyTime.const 0).prod hh)
    (step_poly hp) hb (fun a i _ => size _ _ _)).fst'

theorem realize {E : Type} {ρ : E → A} {q : E → ℕ → Bool} {n H : E → ℕ}
    (hn : Realize e ρ encUnary n) (hh : Realize e ρ encNat H)
    (hq : Realize (encProd e encNat)
      (fun z : {z : E × ℕ // z.2 ≤ H z.1} => (ρ z.val.1,z.val.2))
      encBool (fun z => q z.val.1 z.val.2)) :
    Realize e ρ encNat (fun x => bisect (q x) (n x) 0 (H x)) := by
  obtain ⟨p,hp,he⟩ := hq
  obtain ⟨a,ha,ha'⟩ := hn
  obtain ⟨b,hb,hb'⟩ := hh
  refine ⟨_,run_poly hp ha hb,?_⟩
  intro x
  rw [ha',hb']
  exact correct (H := H x) (fun j hj => he ⟨(x,j),hj⟩) _ _ _ (Nat.zero_le _) le_rfl

#print axioms correct
#print axioms realize
end FPTASBoth.Bisection
