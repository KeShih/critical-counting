import FPTASBoth.LP.Move

/-! At a successful separation, or when the computed cut is zero, the next
point is the current point. One final separation after exactly k transitions
recovers both early exits and the special zero-round branch. -/
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open CritFPTAS CritFPTAS.LOPerc CriticalCounting.Ising.Cost

namespace FPTASBoth.HardInput.Store.LP
variable {n d t : ℕ} {o : ObjRepT (Fin n) d}

def progress (ε θ ρ : ℚ) (N : ℕ) (x : Pt o t) : Pt o t :=
  match sepQ o t ε θ x with
  | none => x
  | some a => if 0 < nrm2 o t a then stepQ o t ρ N x a else x

def conclude (ε θ : ℚ) (x : Pt o t) : Option (Pt o t) :=
  match sepQ o t ε θ x with
  | none => some x
  | some _ => none

theorem relax_eq (ε θ ρ : ℚ) (N k : ℕ) (x : Pt o t) :
    relaxQ o t ε θ ρ N k x = conclude ε θ ((progress ε θ ρ N)^[k] x) := by
  induction k generalizing x with
  | zero =>
    rw [relaxQ,Function.iterate_zero_apply,conclude]
    cases sepQ o t ε θ x <;> rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply,← ih,relaxQ]
    cases h : sepQ o t ε θ x with
    | none =>
      have he : progress ε θ ρ N x = x := by simp [progress,h]
      rw [he]
      cases k <;> simp [relaxQ,h]
    | some a =>
      by_cases h₀ : 0 < nrm2 o t a
      · simp [progress,h,h₀]
      · have he : progress ε θ ρ N x = x := by simp [progress,h,h₀]
        rw [he]
        cases k <;> simp [relaxQ,h,h₀]

def rawNext (ρ : ℚ) (N : ℕ) (x : Point) (c : Option Point) :=
  let u := c.getD []
  if decide (0 < normSq u) then move ρ N x u else x

def rawFinal (x : Point) (c : Option Point) : Option Point :=
  if c.isSome then none else some x

theorem rawNext_eq (ε θ ρ : ℚ) (N : ℕ) (x : Pt o t) :
    rawNext ρ N (point x) ((sepQ o t ε θ x).map point) = point (progress ε θ ρ N x) := by
  cases h : sepQ o t ε θ x with
  | none => simp [rawNext,progress,h,normSq]
  | some a =>
    by_cases h₀ : 0 < nrm2 o t a <;> simp [rawNext,progress,h,normSq_eq,h₀,move_eq]

theorem rawFinal_eq (ε θ : ℚ) (x : Pt o t) :
    rawFinal (point x) ((sepQ o t ε θ x).map point) = (conclude ε θ x).map point := by
  cases h : sepQ o t ε θ x <;> simp [rawFinal,conclude,h]

abbrev encCut := encSilentOption encPoint

theorem rawNext_poly {A : Type} {e : A ↪ List Bool} {r : A → ℚ} {N : A → ℕ}
    {x : A → Point} {c : A → Option Point}
    (hr : ComputableInPolyTime r e encRat) (hn : ComputableInPolyTime N e encNat)
    (hx : ComputableInPolyTime x e encPoint) (hc : ComputableInPolyTime c e encCut) :
    ComputableInPolyTime (fun a => rawNext (r a) (N a) (x a) (c a)) e encPoint := by
  have hu := optionGetDWithInput hc (ComputableInPolyTime.const [])
  exact ComputableInPolyTime.ite
    (rat_lt' (ComputableInPolyTime.const 0) (normSq_poly.comp hu)) (move_poly hr hn hx hu) hx

theorem rawFinal_poly {A : Type} {e : A ↪ List Bool}
    {x : A → Point} {c : A → Option Point}
    (hx : ComputableInPolyTime x e encPoint) (hc : ComputableInPolyTime c e encCut) :
    ComputableInPolyTime (fun a => rawFinal (x a) (c a)) e encCut :=
  ComputableInPolyTime.ite (optionIsSome hc) (ComputableInPolyTime.const none)
    ((optionSome encPoint).comp hx)

/-- A uniform estimate for every intermediate point. In particular the exponent
depends only on the fixed degree parameter, before any objective is supplied. -/
theorem progress_bound (d : ℕ) :
    ∃ C : ℕ, ∀ {n t : ℕ} (o : ObjRepT (Fin n) d) (ε θ ρ : ℚ) (N S k : ℕ)
      (x : Pt o t), 0 < ρ → ρ ≤ 1 → 1 ≤ N →
      (∀ j a b, |x j a b| ≤ 1) → (∀ j a b, sizeQ (x j a b) ≤ S) →
      ∀ i ≤ k, ∀ j a b, let y := ((progress ε θ ρ N)^[i] x) j a b
        |y| ≤ 1 + 3 * (i : ℚ) ∧ sizeQ y ≤ S + (Nat.size N + (1 + 3*k) + 2)^C := by
  obtain ⟨C,hC⟩ := stepQ_bits (d := d)
  refine ⟨C,?_⟩
  intro n t o ε θ ρ N S k x hr hr' hn hx hs i
  induction i with
  | zero =>
    intro _ j a b
    exact ⟨by simpa using hx j a b,(hs j a b).trans (Nat.le_add_right _ _)⟩
  | succ i ih =>
    intro hi j a b
    let z := (progress ε θ ρ N)^[i] x
    have h := ih (by omega) j a b
    have hm : |z j a b| ≤ 1 + 3 * (i : ℚ) := h.1
    have hs' : sizeQ (z j a b) ≤ S + (Nat.size N + (1 + 3*k) + 2)^C := h.2
    rw [Function.iterate_succ_apply']
    have ht : |z j a b| ≤ 1 + 3 * ((i+1 : ℕ) : ℚ) := by push_cast; linarith
    have hz : ⌈|z j a b|⌉₊ ≤ 1 + 3*k := by
      apply Nat.ceil_le.mpr
      have hik : (i : ℚ) ≤ k := by exact_mod_cast (show i ≤ k by omega)
      push_cast
      linarith
    dsimp only
    rw [show (progress ε θ ρ N)^[i] x = z from rfl]
    rw [progress]
    cases he : sepQ o t ε θ z with
    | none => exact ⟨ht,hs'⟩
    | some u =>
      by_cases hu : 0 < nrm2 o t u
      · simp only [if_pos hu]
        obtain ⟨ha,hb⟩ := hC (Fin n) o t ρ N z u hr hr' hn hu j a b
        refine ⟨?_,hb.trans (le_trans ?_ (Nat.le_add_left _ _))⟩
        · push_cast; linarith
        · exact Nat.pow_le_pow_left (Nat.add_le_add_right
            (Nat.add_le_add_left ((size_le_self _).trans hz) _) 2) C
      · simp only [if_neg hu]
        exact ⟨ht,hs'⟩

def lengthCap (t w s : ℕ) :=
  listCap t (listCap w (listCap w (rationalCap s)))

theorem point_length (x : Pt o t) {s : ℕ} (h : ∀ j a b, sizeQ (x j a b) ≤ s) :
    (encPoint (point x)).length ≤ lengthCap t (nH o) s := by
  apply array_length encM le_rfl
  intro j
  apply array_length encV le_rfl
  intro a
  apply array_length encRat le_rfl
  exact fun b => BitLength.of_size (h j a b)

theorem lengthCap_poly {E : Type} {l m w s : E → ℕ}
    (hm : PolyBounded l m) (hw : PolyBounded l w) (hs : PolyBounded l s) :
    PolyBounded l (fun x => lengthCap (m x) (w x) (s x)) :=
  listCap_poly hm (listCap_poly hw (listCap_poly hw
    (((PolyBounded.const 2).mul hs).add (.const 2))))

#print axioms relax_eq
#print axioms progress_bound
end FPTASBoth.HardInput.Store.LP
