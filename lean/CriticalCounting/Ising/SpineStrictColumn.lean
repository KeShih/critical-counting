import CriticalCounting.Ising.SpineTransferIntegral
import CriticalCounting.Ising.SpineRoute
import CriticalCounting.Ising.SpineDyadic
import CriticalCounting.Integration.Tapes.Materialized

/-!
# Strict backward exterior with finite dyadic rows

A continuation is a list of integer numerators, not a closure that evaluates
an earlier transfer on each lookup. Starting at one target port the steps
are evaluated nearest parent first. The invariant pairs the remaining
forward subprobability with this continuation; thus the error is linear in
the path length, with no factor for the number of destinations.

Integration notes (review). Scope (review 2026-12-13). This module gives abstract backward-sweep error propagation for the exact unsigned column Route.phi of an arbitrary shape-indexed Stage family Y. run applies advance along an address, nearest parent first. Each snapshot is a List (V × ℕ) of dom.length natural numerators ≤ 2^p (run_size). solve p dom O D τ x y reads entry x after seeding the indicator of y.

Given dom ⊇ V, 0 ≤ δ, 0 < γ, 2δ ≤ γ and Good Y O τ δ γ, solve_error proves |solve … τ x y − Route.phi Y x τ y D| ≤ |τ|(2δ/γ + 2^-p). Here x is the root port and y the port at the end of the address, so Plan's Φ τ x D corresponds to solve … D τ p x. Good requires, at every step of τ, every D, every rational f ∈ [0,1] and every entry x, either none with T_D f(x) = 0, or (a,d) with |a − Q·T_D f(x)| ≤ δ and |d − Q| ≤ δ for some real Q ≥ γ. Q is existential per query and is not tied to Σ rowIntegral. solve_bound adds 2^-p ≤ δ/γ and 3|τ|δ ≤ ζγ to reach error ζ. There is no |V| factor (phi_sub: forward weights are a subprobability).

This is SpineScalar.Exterior.sweep_bound/sweep_target, which states the same bound and budget for the rational Layer kernel against Kernel.phi, reproved against Route.phi with real Q, δ, γ via SpineDyadic.rounded. The new content is the link to Route.phi, the object used by Route.fits and Plan.Checks.

Closes, conditional on Good, the rounding/iteration part of SpineTransferIntegral (b), SpineDyadic's 'iteration along the route', and SpineRoute (B)'s 'rational iteration with rounding'. act_unit with Transfer.ratio gives 0 ≤ ΣNum ≤ ΣQ when z s x ≠ 0.

Not closed:
(a) Good for Stack.parent. This needs a Row from Transfer.pair (none where z s x = 0 via dropped), ratio for Q·t = ΣNum, δ = NP²/√m from pair_error with a budget on m, the floor Σ rowIntegral ≥ γ (stored_floor, Z₀ only), and SpineTransferOutput finding (2) (global z versus liftLook).
(b) The one-line corollary Positive.Oracle O (fun S => solve p dom O' S τ p x) ζ from exactAvoid O = Φ τ x (Plan.Checks / fits) is not stated. This is Plan open item (a)'s 'Oracle for a computed column', still conditional on (a).
(c) Budgets are not linked to SpineSchedule.
(d) Not addressed: the effect of ψ's error on the picker/Swap (SpinePostorder), the congruence lemma, Minimizes, DataOK, the signed channel and Pool.Hybrid.

Remarks. TapeInt.den is a product, so feeding f = read p r into Transfer.pair uses scale up to 2^{p·NP}, not 2^p. One solve gives one entry; a full column needs one sweep per seed. Run-shape remarks ('one advance per step', 'fetch-only read') come from the helper's private C receipt and are not theorems. O receives the closure read p r. This project has no cost model. StrictColumn.decode and Exterior.decode share a short name.

Contributed through the Dot helper handoff resumed-forecast-20261213/ising-spine-strict-column (sha256 b1ebefbc...); rechecked here.
-/

open Finset
open CriticalCounting.Integration.Tapes.Compact
set_option linter.unusedSectionVars false
namespace CriticalCounting.Ising.Spine.StrictColumn
open Post Retain Route

variable {V : Type} [DecidableEq V]

abbrev Buffer (V : Type) := List (V × ℕ)
abbrev Row (V : Type) :=
  Route.Step → Finset V → (f : V → ℚ) → (∀ v, (f v : ℝ) ∈ Set.Icc (0:ℝ) 1) →
    V → Option (ℚ × ℚ)

def read (p : ℕ) (r : Buffer V) (x : V) : ℚ := decode p (DP.findKey 0 x r)

theorem unit_read (p : ℕ) (r : Buffer V) (x : V) :
    (read p r x : ℝ) ∈ Set.Icc (0:ℝ) 1 :=
  decode_unit p _

def seed (p : ℕ) (dom : List V) (y : V) : Buffer V :=
  dom.map (fun x => (x, if x = y then 2^p else 0))

def save (p : ℕ) : Option (ℚ × ℚ) → ℕ
  | none => 0
  | some (a,d) => encode p a d

def advance (p : ℕ) (dom : List V) (O : Row V) (D : Finset V)
    (i : Route.Step) (r : Buffer V) : Buffer V :=
  dom.map fun x => (x, save p (O i D (read p r) (unit_read p r) x))

def run (p : ℕ) (dom : List V) (O : Row V) (D : Finset V) :
    Route.Address → Buffer V → Buffer V
  | [], r => r
  | i :: τ, r => run p dom O D τ (advance p dom O D i r)

def solve (p : ℕ) (dom : List V) (O : Row V) (D : Finset V)
    (τ : Route.Address) (x y : V) : ℚ :=
  read p (run p dom O D τ (seed p dom y)) x

theorem saved (p : ℕ) (a : Option (ℚ × ℚ)) : save p a ≤ 2^p := by
  match a with
  | none => exact Nat.zero_le _
  | some (a,d) => exact min_le_left _ _

theorem run_size (p : ℕ) (dom : List V) (O : Row V) (D : Finset V)
    (τ : Route.Address) (r : Buffer V) (hr : r.length = dom.length)
    (hs : ∀ z ∈ r, z.2 ≤ 2^p) :
    (run p dom O D τ r).length = dom.length ∧
      ∀ z ∈ run p dom O D τ r, z.2 ≤ 2^p := by
  induction τ generalizing r with
  | nil => exact ⟨hr,hs⟩
  | cons i τ ih =>
    rw [run]
    refine ih _ (by simp only [advance,List.length_map]) ?_
    intro z hz
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hz
    exact saved p _

theorem seed_read (p : ℕ) (dom : List V) (hall : ∀ x, x ∈ dom) (x y : V) :
    (read p (seed p dom y) x : ℝ) = if x = y then 1 else 0 := by
  unfold read seed
  rw [DP.findKey_map 0 dom (fun v => if v = y then 2^p else 0) x (hall x)]
  split <;> simp

theorem advance_read (p : ℕ) (dom : List V) (hall : ∀ x, x ∈ dom) (O : Row V)
    (D : Finset V) (i : Route.Step) (r : Buffer V) (x : V) :
    read p (advance p dom O D i r) x = decode p
      (save p (O i D (read p r) (unit_read p r) x)) :=
  congrArg (decode p) (DP.findKey_map 0 dom
    (fun v => save p (O i D (read p r) (unit_read p r) v)) x (hall x))

variable [Fintype V] {W : PlaneShape → Type} [∀ s, Fintype (W s)]
  (Y : ∀ s, Stage V (Fin (arity s)) (W s))

theorem nonnegative (s : PlaneShape) (j : Fin (arity s)) (D : Finset V) (x y : V) :
    0 ≤ Post.transfer (Y s) j D x y := by
  refine sum_nonneg fun i _ => ?_
  split
  · exact mul_nonneg ((Y s).nn _ _) (by unfold avoid; split <;> simp)
  · exact le_rfl

theorem submass (s : PlaneShape) (j : Fin (arity s)) (D : Finset V) (x : V) :
    (∑ y, Post.transfer (Y s) j D x y) ≤ 1 := by
  have h := Transfer.transfer_apply (Y s) j D x (fun _ => 1)
  simp only [mul_one] at h
  rw [h]
  refine (sum_le_sum ?_).trans ((Y s).sub x)
  intro k _
  exact mul_le_of_le_one_right ((Y s).nn _ _) (by unfold avoid; split <;> simp)

theorem act_unit (s : PlaneShape) (j : Fin (arity s)) (D : Finset V)
    (f : V → ℚ) (hf : ∀ v, (f v : ℝ) ∈ Set.Icc (0:ℝ) 1) (x : V) :
    (∑ y, Post.transfer (Y s) j D x y * (f y:ℝ)) ∈ Set.Icc (0:ℝ) 1 :=
  ⟨sum_nonneg fun _ _ => mul_nonneg (nonnegative Y _ _ _ _ _) (hf _).1,
    (sum_le_sum fun _ _ => mul_le_of_le_one_right
      (nonnegative Y _ _ _ _ _) (hf _).2).trans (submass Y s j D x)⟩

theorem phi_sub (x : V) (D : Finset V) (τ : Route.Address) :
    (∀ y, 0 ≤ Route.phi Y x τ y D) ∧ (∑ y, Route.phi Y x τ y D) ≤ 1 := by
  induction τ with
  | nil =>
    constructor
    · intro y
      simp only [Route.phi]
      split <;> simp
    · simp [Route.phi]
  | cons i τ ih =>
    obtain ⟨s,j⟩ := i
    simp only [Route.phi, Route.pass]
    constructor
    · exact fun _ => sum_nonneg fun _ _ => mul_nonneg (ih.1 _) (nonnegative Y _ _ _ _ _)
    · rw [sum_comm]
      refine (sum_le_sum ?_).trans ih.2
      intro y _
      rw [← mul_sum]
      exact mul_le_of_le_one_right (ih.1 y) (submass Y s j D y)

def Good (O : Row V) (τ : Route.Address) (δ γ : ℝ) : Prop :=
  ∀ (s : PlaneShape) (j : Fin (arity s)), (⟨s,j⟩ : Route.Step) ∈ τ →
  ∀ (D : Finset V) (f : V → ℚ) (hf : ∀ v, (f v : ℝ) ∈ Set.Icc (0:ℝ) 1) (x : V),
    let t := ∑ y, Post.transfer (Y s) j D x y * (f y:ℝ)
    match O ⟨s,j⟩ D f hf x with
    | none => t = 0
    | some (a,d) => ∃ Q : ℝ, γ ≤ Q ∧ |(a:ℝ)-Q*t| ≤ δ ∧ |(d:ℝ)-Q| ≤ δ

theorem advance_error (p : ℕ) (dom : List V) (hall : ∀ x, x ∈ dom)
    (O : Row V) {τ : Route.Address} {δ γ : ℝ}
    (hδ : 0 ≤ δ) (hγ : 0 < γ) (hs : 2*δ ≤ γ) (h : Good Y O τ δ γ)
    (s : PlaneShape) (j : Fin (arity s)) (hi : (⟨s,j⟩ : Route.Step) ∈ τ)
    (D : Finset V) (r : Buffer V) (x : V) :
    |(read p (advance p dom O D ⟨s,j⟩ r) x : ℝ) -
      ∑ y, Post.transfer (Y s) j D x y * (read p r y:ℝ)| ≤
      2*δ/γ + 1/(2:ℝ)^p := by
  rw [advance_read p dom hall]
  have g := h s j hi D (read p r) (unit_read p r) x
  dsimp only at g
  cases he : O ⟨s,j⟩ D (read p r) (unit_read p r) x with
  | none =>
    rw [he] at g
    simp only [save, decode_zero, Rat.cast_zero, g, sub_self, abs_zero]
    positivity
  | some z =>
    obtain ⟨a,d⟩ := z
    rw [he] at g
    obtain ⟨Q,hQ,ha,hd⟩ := g
    exact rounded p hγ hs hQ (act_unit Y s j D (read p r) (unit_read p r) x) ha hd

theorem run_error (p : ℕ) (dom : List V) (hall : ∀ x, x ∈ dom)
    (O : Row V) (D : Finset V) (x : V) (τ : Route.Address) (r : Buffer V)
    {δ γ : ℝ} (hδ : 0 ≤ δ) (hγ : 0 < γ) (hs : 2*δ ≤ γ) (h : Good Y O τ δ γ) :
    |(read p (run p dom O D τ r) x : ℝ) -
      ∑ y, Route.phi Y x τ y D * (read p r y:ℝ)| ≤
      (τ.length:ℝ) * (2*δ/γ + 1/(2:ℝ)^p) := by
  induction τ generalizing r with
  | nil => simp [run,Route.phi,ite_mul]
  | cons i τ ih =>
    obtain ⟨s,j⟩ := i
    let rr := advance p dom O D ⟨s,j⟩ r
    let g := fun u => ∑ y, Post.transfer (Y s) j D u y * (read p r y:ℝ)
    let w := fun v => Route.phi Y x τ v D
    let ε := 2*δ/γ + 1/(2:ℝ)^p
    have ht : Good Y O τ δ γ := fun a k hmem => h a k (List.mem_cons_of_mem _ hmem)
    have hp := phi_sub Y x D τ
    have e : (∑ y, Route.phi Y x (⟨s,j⟩ :: τ) y D * (read p r y:ℝ)) =
        ∑ u, w u * g u := by
      simp only [Route.phi,Route.pass,sum_mul,w,g,mul_sum,mul_assoc]
      rw [sum_comm]
    rw [e,run,List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    refine (abs_sub_le _ (∑ u, w u * (read p rr u:ℝ)) _).trans
      (add_le_add (ih rr ht) ?_)
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ u, w u * ε := by
        refine sum_le_sum fun u _ => ?_
        have hw : 0 ≤ w u := hp.1 u
        rw [← mul_sub,abs_mul,abs_of_nonneg hw]
        exact mul_le_mul_of_nonneg_left
          (advance_error Y p dom hall O hδ hγ hs h s j (List.mem_cons_self ..) D r u) hw
      _ ≤ ε := by
        rw [← sum_mul]
        exact mul_le_of_le_one_left (by unfold ε; positivity) hp.2

theorem solve_error (p : ℕ) (dom : List V) (hall : ∀ x, x ∈ dom)
    (O : Row V) (D : Finset V) (x y : V) (τ : Route.Address)
    {δ γ : ℝ} (hδ : 0 ≤ δ) (hγ : 0 < γ) (hs : 2*δ ≤ γ) (h : Good Y O τ δ γ) :
    |(solve p dom O D τ x y : ℝ) - Route.phi Y x τ y D| ≤
      (τ.length:ℝ) * (2*δ/γ + 1/(2:ℝ)^p) := by
  have h0 := run_error Y p dom hall O D x τ (seed p dom y) hδ hγ hs h
  simpa only [solve, seed_read p dom hall, mul_ite, mul_one, mul_zero,
    sum_ite_eq', mem_univ, if_true] using h0

theorem solve_bound (p : ℕ) (dom : List V) (hall : ∀ x, x ∈ dom)
    (O : Row V) (D : Finset V) (x y : V) (τ : Route.Address)
    {δ γ ζ : ℝ} (hδ : 0 ≤ δ) (hγ : 0 < γ) (hs : 2*δ ≤ γ) (h : Good Y O τ δ γ)
    (hp : 1/(2:ℝ)^p ≤ δ/γ) (hζ : 3 * (τ.length:ℝ) * δ ≤ ζ*γ) :
    |(solve p dom O D τ x y : ℝ) - Route.phi Y x τ y D| ≤ ζ := by
  refine (solve_error Y p dom hall O D x y τ hδ hγ hs h).trans ?_
  refine (mul_le_mul_of_nonneg_left (add_le_add le_rfl hp) (Nat.cast_nonneg τ.length)).trans ?_
  rw [← add_div, ← mul_div_assoc, div_le_iff₀ hγ]
  exact Eq.trans_le (by ring) hζ

end CriticalCounting.Ising.Spine.StrictColumn
