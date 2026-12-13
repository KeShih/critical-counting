import CriticalCounting.Ising.SpineKernel
import CriticalCounting.Ising.SpineGram
import Mathlib.Data.Rat.Floor
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Direct scalar spine integration with bounded precision

For a fixed target entry x, propagate its column **backwards**. Instead of
estimating K(u,v) for every v, put the already computed continuation f(v)
at the unique launch slot. This is still a unary product. One scalar
numerator and one denominator per active row suffice. Clamp the numerator
into [0, estimated denominator], divide, then round downward to a dyadic.

`sweep` is executable on abstract layer identifiers. It does not read full
main or side tapes, the reference layer law, or a list of all matrices.
`sweep_bound` assumes a local scalar integration routine with additive error τ
for the two path integrals and a lower floor γ for each retained normalizer.
It proves error at most length · (2τ/γ + 2⁻ᵖ). There is no factor for the
number of launch destinations. `sweep_target` instantiates the precision budget.

Not claimed here: building the graph-specific local integration routine or
verifying its model and running time. The formal interface is `Valid`.

Integration notes (review). Scope (review). This module proves only the arithmetic error propagation of the backward scalar spine column. Suppose an abstract oracle O satisfies `Sound ref O S γ τ is`: for every listed layer, every row u and every continuation f with values in [0,1], O either returns `none` and the reference row ν u is identically zero, or returns (a, d) with |a − Q·act| ≤ τ and |d − Q| ≤ τ for some Q ≥ γ, where 0 ≤ τ ≤ γ/2. Then `sweep` (clip into [0, d], divide, round down to p bits) stays in [0,1] and is within k(2τ/γ + 2^{-p}) of `phi (is.map ref) u x S`, where k = is.length (`sweep_bound`). Under 2^{-p} ≤ τ/γ and 3kτ ≤ ζγ, it is within ζ (`sweep_target`). For any SpineGram `Cut` on `Trace (is.map ref)` whose π equals `weight x (is.map ref) u` and whose blocked equals `blocked (is.map ref) u`, `sweep_accurate` gives `Cut.Accurate` against that Cut's own `phi` on all candidate-pair unions. This is the hypothesis of `Cut.replace_both`, so the Kernel↔Gram bridge is formal under hw and hb. The original ℓ¹ perturbation bound for products of estimated matrices (`column` with estimated inputs) is not proved; this scalar route supersedes it. NOT proved here: the existence or construction of an oracle satisfying `Sound`, including the gated raw-path integration of numerator and denominator, the accuracy τ and the floor Q_{b,u} ≥ γ on retained rows (`launch_product` is a standalone identity that is not linked to `Layer.act`); that the Ising decoder supplies these `Layer`s, with dropped and unreachable rows zeroed (zeroing leaves `weight` unchanged, but this is not stated); the construction of the Cut's remaining fields; bit-size or running-time bounds; summation over boundary states, cuts and rows. Here p is the column precision, not IsingFiniteBridge's mass-rounding precision P. The budget 3kτ ≤ ζγ replaces the note's τ = γζ/(4kN) (§5); there is no factor N and no row renormalization. Related general results: TapesGeneral/Components.lean (`clip_ratio_le`, `orc_local_error`) and Integration/Ratio.lean (`abs_div_sub_div_le`).

Contributed through the Dot helper handoff ising-spine-lean-20261213/scalar; rechecked here.
-/

open Finset
namespace CriticalCounting.Ising.Spine.Exterior

variable {A I U : Type}

/-- Replacing an indicator at the unique launch by a continuation value is
a unary test. Launch uniqueness is only needed on nonzero support. -/
theorem launch_product {L : Type} [Fintype L] [DecidableEq L]
    (a : ℚ) (base : L → ℚ) (launch : L → Bool) (dest : L → U) (f : U → ℚ) (j : L)
    (hj : a ≠ 0 → ∀ i, launch i = true ↔ i = j) :
    a * ∏ i, (base i * if launch i then f (dest i) else 1) =
      a * (∏ i, base i) * f (dest j) := by
  by_cases h : a = 0
  · simp [h]
  · rw [Finset.prod_mul_distrib]
    simp only [hj h, Finset.prod_ite_eq', mem_univ, if_true, mul_assoc]

/-- Project an estimate a into [0,d] before normalizing it. -/
def clipped (a d : ℚ) : ℚ := min d (max 0 a)

lemma clipped_error {a d N Q τ : ℚ} (hN : 0 ≤ N) (hNQ : N ≤ Q)
    (ha : |a - N| ≤ τ) (hd : |d - Q| ≤ τ) : |clipped a d - N| ≤ τ := by
  rcases abs_le.mp ha with ⟨hal, hau⟩
  rcases abs_le.mp hd with ⟨hdl, _⟩
  rw [abs_le, clipped]
  constructor
  · rw [le_sub_iff_add_le]
    exact le_min (by linarith) (le_trans (by linarith : -τ + N ≤ a) (le_max_right _ _))
  · rw [sub_le_iff_le_add]
    exact le_trans (min_le_right _ _) (max_le (by linarith) (by linarith))

/-- Scalar ratio stability uses the TRUE denominator and no launch-count factor. -/
theorem ratio_bound {a d Q t τ γ : ℚ} (hγ : 0 < γ) (hsmall : 2 * τ ≤ γ)
    (hQ : γ ≤ Q) (ht : 0 ≤ t ∧ t ≤ 1) (ha : |a - Q * t| ≤ τ) (hd : |d - Q| ≤ τ) :
    (0 ≤ clipped a d / d ∧ clipped a d / d ≤ 1) ∧
      |clipped a d / d - t| ≤ 2 * τ / γ := by
  have hd0 : 0 < d := by linarith [(abs_le.mp hd).1]
  have hQ0 : 0 < Q := hγ.trans_le hQ
  have hc := clipped_error (mul_nonneg hQ0.le ht.1)
    (mul_le_of_le_one_right hQ0.le ht.2) ha hd
  let r := clipped a d / d
  have hr : r * d = clipped a d := div_mul_cancel₀ _ hd0.ne'
  have hr0 : 0 ≤ r := div_nonneg (le_min hd0.le (le_max_left _ _)) hd0.le
  have hr1 : r ≤ 1 := (div_le_one hd0).2 (min_le_left _ _)
  refine ⟨⟨hr0, hr1⟩, ?_⟩
  have he : |r * (Q - d)| ≤ τ := by
    rw [abs_mul, abs_of_nonneg hr0, abs_sub_comm Q d]
    exact (mul_le_of_le_one_left (abs_nonneg _) hr1).trans hd
  rw [le_div_iff₀ hγ]
  calc |r - t| * γ ≤ |r - t| * Q := mul_le_mul_of_nonneg_left hQ (abs_nonneg _)
    _ = |(r - t) * Q| := by rw [abs_mul, abs_of_pos hQ0]
    _ = |(clipped a d - Q * t) + r * (Q - d)| := by
      rw [← hr]
      congr 1
      ring
    _ ≤ |clipped a d - Q * t| + |r * (Q - d)| := abs_add_le _ _
    _ ≤ 2 * τ := (add_le_add hc he).trans_eq (by ring)

/-- Dyadic storage prevents denominators from being propagated recursively. -/
def down (p : ℕ) (x : ℚ) : ℚ := (⌊x * (2 : ℚ)^p⌋₊ : ℚ) / (2 : ℚ)^p

lemma down_bound (p : ℕ) {x : ℚ} (hx : 0 ≤ x) :
    (0 ≤ down p x ∧ down p x ≤ x) ∧ |down p x - x| ≤ 1 / (2 : ℚ)^p := by
  have hm : 0 < (2 : ℚ)^p := by positivity
  have hu : down p x ≤ x := (div_le_iff₀ hm).2 (Nat.floor_le (mul_nonneg hx hm.le))
  refine ⟨⟨div_nonneg (Nat.cast_nonneg _) hm.le, hu⟩, ?_⟩
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hu), le_div_iff₀ hm, sub_mul,
    down, div_mul_cancel₀ _ hm.ne']
  linarith [Nat.lt_floor_add_one (x * (2 : ℚ)^p)]

def errorStep (p : ℕ) (γ τ : ℚ) : ℚ := 2 * τ / γ + 1 / (2 : ℚ)^p

def decode (p : ℕ) : Option (ℚ × ℚ) → ℚ
  | none => 0
  | some (a,d) => down p (clipped a d / d)

variable [DecidableEq A]

/-- One path integral, evaluated at a bounded continuation f. -/
def Layer.act (b : Layer U A) (u : U) (S : Finset A) (f : U → ℚ) : ℚ :=
  ∑ i, b.ν u i * gate (b.before u i) S * f (b.launch u i)

section Action
variable [Fintype U] [DecidableEq U]

lemma Layer.act_unit (b : Layer U A) (u : U) (S : Finset A) {f : U → ℚ}
    (hf : ∀ v, 0 ≤ f v ∧ f v ≤ 1) : 0 ≤ b.act u S f ∧ b.act u S f ≤ 1 := by
  rw [act, ← b.kernel_apply]
  exact ⟨sum_nonneg fun v _ => mul_nonneg (b.kernel_nonneg S u v) (hf v).1,
    (sum_le_sum fun v _ => mul_le_of_le_one_right (b.kernel_nonneg S u v) (hf v).2).trans
      (b.kernel_mass S u)⟩

theorem Layer.act_contract (b : Layer U A) (u : U) (S : Finset A) {f g : U → ℚ}
    {e : ℚ} (he : 0 ≤ e) (hfg : ∀ v, |f v - g v| ≤ e) :
    |b.act u S f - b.act u S g| ≤ e := by
  rw [act, act, ← b.kernel_apply, ← b.kernel_apply, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc _ ≤ ∑ v, b.kernel S u v * e := by
          refine sum_le_sum fun v _ => ?_
          rw [← mul_sub, abs_mul, abs_of_nonneg (b.kernel_nonneg S u v)]
          exact mul_le_mul_of_nonneg_left (hfg v) (b.kernel_nonneg S u v)
       _ ≤ e := by
          rw [← Finset.sum_mul]
          exact mul_le_of_le_one_left he (b.kernel_mass S u)

end Action

/-- A dropped row or an accurate pair of local integrals (numerator, denominator). -/
def Valid (b : Layer U A) (u : U) (S : Finset A) (f : U → ℚ) (γ τ : ℚ) :
    Option (ℚ × ℚ) → Prop
  | none => ∀ i, b.ν u i = 0
  | some (a,d) => ∃ Q : ℚ, γ ≤ Q ∧ |a - Q * b.act u S f| ≤ τ ∧ |d - Q| ≤ τ

theorem decode_bound [Fintype U] [DecidableEq U]
    {b : Layer U A} {u : U} {S : Finset A} {f : U → ℚ} {γ τ : ℚ} (p : ℕ)
    (hγ : 0 < γ) (hτ : 0 ≤ τ) (hsmall : 2 * τ ≤ γ) (hf : ∀ v, 0 ≤ f v ∧ f v ≤ 1)
    {r : Option (ℚ × ℚ)} (h : Valid b u S f γ τ r) :
    (0 ≤ decode p r ∧ decode p r ≤ 1) ∧
      |decode p r - b.act u S f| ≤ errorStep p γ τ := by
  cases r with
  | none =>
    change ∀ i, b.ν u i = 0 at h
    have he : 0 ≤ errorStep p γ τ := by unfold errorStep; positivity
    simp [decode, Layer.act, h, he]
  | some pair =>
    rcases pair with ⟨a,d⟩
    obtain ⟨Q, hQ, ha, hd⟩ := h
    have hr := ratio_bound hγ hsmall hQ (b.act_unit u S hf) ha hd
    have hrnd := down_bound p hr.1.1
    exact ⟨⟨hrnd.1.1, hrnd.1.2.trans hr.1.2⟩,
      (abs_sub_le _ (clipped a d / d) _).trans
        ((add_le_add hrnd.2 hr.2).trans_eq (add_comm _ _))⟩

variable {n : ℕ}

/-- The oracle is passed the layer ID, current entry, query set and next column. -/
abbrev Query (I A : Type) (n : ℕ) :=
  I → Fin n → Finset A → (Fin n → ℚ) → Option (ℚ × ℚ)

/-- The algorithm never receives the semantic tape laws `ref`. -/
def sweep (O : Query I A n) (S : Finset A) (x : Fin n) (p : ℕ) : List I → Vector ℚ n
  | [] => Vector.ofFn fun u => if u = x then 1 else 0
  | i :: is =>
      let f := sweep O S x p is
      Vector.ofFn fun u => decode p (O i u S f.get)

omit [DecidableEq A] in
lemma sweep_cons (O : Query I A n) (S : Finset A) (x u : Fin n) (p : ℕ)
    (i : I) (is : List I) :
    (sweep O S x p (i :: is)).get u =
      decode p (O i u S (sweep O S x p is).get) := by
  rw [sweep]
  exact Vector.getElem_ofFn (f := fun v => decode p (O i v S (sweep O S x p is).get)) u.isLt

/-- The forward model is semantic only. Local soundness is needed only at
the requested set and the layer IDs in the input list. -/
def Sound (ref : I → Layer (Fin n) A) (O : Query I A n) (S : Finset A) (γ τ : ℚ)
    (is : List I) : Prop :=
  ∀ i ∈ is, ∀ u f, (∀ v, 0 ≤ f v ∧ f v ≤ 1) → Valid (ref i) u S f γ τ (O i u S f)

theorem sweep_bound {ref : I → Layer (Fin n) A} {O : Query I A n} {S : Finset A}
    {γ τ : ℚ} (hγ : 0 < γ) (hτ : 0 ≤ τ) (hsmall : 2 * τ ≤ γ)
    {is : List I} (hO : Sound ref O S γ τ is) (p : ℕ) (u x : Fin n) :
    (0 ≤ (sweep O S x p is).get u ∧ (sweep O S x p is).get u ≤ 1) ∧
    |(sweep O S x p is).get u - phi (is.map ref) u x S| ≤
      (is.length : ℚ) * errorStep p γ τ := by
  induction is generalizing u with
  | nil =>
    have e : (sweep O S x p []).get u = if u = x then 1 else 0 :=
      Vector.getElem_ofFn (f := fun v => if v = x then (1 : ℚ) else 0) u.isLt
    rw [e, List.map_nil, phi_nil]
    split <;> simp
  | cons i is ih =>
    have htail : Sound ref O S γ τ is :=
      fun j hj => hO j (List.mem_cons_of_mem _ hj)
    let f := (sweep O S x p is).get
    have hf (v) : 0 ≤ f v ∧ f v ≤ 1 := (ih (u := v) htail).1
    have hrow := decode_bound p hγ hτ hsmall hf (hO i List.mem_cons_self u f hf)
    have he : 0 ≤ (is.length : ℚ) * errorStep p γ τ := by unfold errorStep; positivity
    have ht := (ref i).act_contract u S (f := f)
      (g := fun v => phi (is.map ref) v x S) he (fun v => (ih (u := v) htail).2)
    rw [sweep_cons, List.map_cons, phi_cons]
    refine ⟨hrow.1, (abs_sub_le _ ((ref i).act u S f) _).trans ?_⟩
    refine (add_le_add hrow.2 ht).trans_eq ?_
    rw [List.length_cons, Nat.cast_add, Nat.cast_one]
    ring

/-- A target tolerance with no multiplicative launch-alphabet penalty. -/
theorem sweep_target {ref : I → Layer (Fin n) A} {O : Query I A n} {S : Finset A}
    {γ τ ζ : ℚ} (hγ : 0 < γ) (hτ : 0 ≤ τ) (hsmall : 2 * τ ≤ γ)
    {is : List I} (hO : Sound ref O S γ τ is) {p : ℕ} (hp : 1 / (2 : ℚ)^p ≤ τ / γ)
    (hbudget : (is.length : ℚ) * (3 * τ) ≤ ζ * γ) (u x : Fin n) :
    |(sweep O S x p is).get u - phi (is.map ref) u x S| ≤ ζ := by
  have he : errorStep p γ τ ≤ 3 * τ / γ := by
    calc errorStep p γ τ ≤ 2 * τ / γ + τ / γ := add_le_add le_rfl hp
      _ = 3 * τ / γ := by ring
  refine (sweep_bound hγ hτ hsmall hO p u x).2.trans ?_
  refine (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _)).trans ?_
  rw [← mul_div_assoc, div_le_iff₀ hγ]
  exact hbudget

/-- The dyadic table supplies exactly the hypothesis of `Cut.replace_both`.
Only the candidate-pair label unions, not arbitrary sets, require oracle support. -/
theorem sweep_accurate {P C : Type} {ref : I → Layer (Fin n) A} {O : Query I A n}
    {is : List I} (d : Cut P (Trace (is.map ref)) C A) (u x : Fin n)
    (hw : ∀ z, d.π z = (weight x (is.map ref) u z : ℝ))
    (hb : ∀ z, d.blocked z = blocked (is.map ref) u z)
    {γ τ ζ : ℚ} (hγ : 0 < γ) (hτ : 0 ≤ τ) (hsmall : 2 * τ ≤ γ)
    (hO : ∀ a b, Sound ref O (d.right a ∪ d.right b) γ τ is)
    {p : ℕ} (hp : 1 / (2 : ℚ)^p ≤ τ / γ)
    (hbudget : (is.length : ℚ) * (3 * τ) ≤ ζ * γ) :
    d.Accurate (fun a b => ((sweep O (d.right a ∪ d.right b) x p is).get u : ℝ)) ζ := by
  intro a b
  let S := d.right a ∪ d.right b
  have hm : d.phi S = (phi (is.map ref) u x S : ℝ) := by
    rw [Cut.phi, phi_matrix, ← phi_real]
    simp only [hw, hb, avoid]
  change |((sweep O S x p is).get u : ℝ) - d.phi S| ≤ (ζ : ℝ)
  rw [hm, ← Rat.cast_sub, ← Rat.cast_abs, Rat.cast_le]
  exact sweep_target hγ hτ hsmall (hO a b) hp hbudget u x

end CriticalCounting.Ising.Spine.Exterior
