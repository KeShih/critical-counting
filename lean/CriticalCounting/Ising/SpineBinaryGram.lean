import CriticalCounting.Ising.SpineBuilder
import CriticalCounting.Integration.Tapes.Provider

/-!
# Binary evaluation of the two channels in a positive joint cut

The reference cut sums over a full prefix. Its first channel is exactly
the ordinary binary Gram entry, and its second is the same entry after
appending the signed factors. Thus a positive row can be prepared from
two local integer inputs, a positive-support labelling and one scalar
integer query on each pair's emitted-label union. Neither a list of
prefix assignments nor a list of exterior states is an argument.

The labelling and the scalar subroutine are explicit inputs. This file
does not construct them or certify a running time for those inputs.

Integration notes (review). This module works with the objects SpineBuilder uses. channelU and channelV identify (jointCut T t y D E R).U and .V with Binary.binOracle f and binOracle (Fin.append f g). This holds only under hf : D.accept = fun i => (f i).toFactor and hg : D.signed = fun i => (g i).toFactor, so only for tests made of pair factors (arity ≤ 2), which narrows SpineJoint's arbitrary-arity Tests. gramAt_cast and mix_cast are ScaledInput.entry_cast and the rowScale clearing at positive-support candidates, with exact scales tableScale N M K a b = (aM)^N b^{2K}, tableScale N M (K+L) a (bc) = (aM)^N (bc)^{2(K+L)} and a·M^{#children}. merged uses only I.kern; J's kernel data is required but unused. right_eq removes the Classical x0 from the right mask by using an arbitrary dummy letter. grid returns a concrete Grid (kernel T t y D E R ψ) (mixWt T t y), the component type of SpineBuilder.Archive. This addresses SpineBuilder's open item 'no lemma derives an Archive from input clearing hypotheses', but only per (t, y, R) and given three supplied inputs: (i) an enumeration e : Fin (r+1) ≃ Choice T t y M of the positive support, (ii) a real ψ and an integer psi with ψ·p = psi on every set (so ψ is psi/p by fiat, and the mask channel is a clearing identity), and (iii) Inputs I, J for the kernel and the two pair-factor families. Still open: the Archive itself (fun i W v => grid … (e i v)) and its composition with integer_minimizes and tables_step; a computable e; computing psi and proving Oracle E (psi/p) ζ against exactAvoid (no link to SpineScalar); instantiating T, D (as pair factors) and E for an Ising row; Pool.Hybrid; and executing the sweep, since tables still goes through the noncomputable, unmemoized Compact.mkReps and Grid.pick reruns the greedy prefix for each index. keyed bounds the number of distinct ordered-pair keys, not the number of calls. Phrases such as 'materialize once' and the helper's generated-C observations describe the shape of the definitions only. This project has no cost model, and nothing here is a running-time result. The module is not imported by CriticalCounting.lean (split build).

Contributed through the Dot helper handoff resumed-forecast-20261213/ising-spine-binary-gram (sha256 35fd8866...); rechecked here.
-/

open Finset
open CriticalCounting.Integration
open CriticalCounting.Integration.Tapes
open CriticalCounting.Integration.Tapes.MarkovForest
open CriticalCounting.Integration.Tapes.Compact
open CriticalCounting.Integration.Tapes.Compact.DP

set_option linter.unusedSectionVars false
namespace CriticalCounting.Ising.Spine.Positive.BinaryGram

variable {N M K L : ℕ} [NeZero M] {σ Z A : Type} [Fintype σ] [DecidableEq σ] [Nonempty σ]
  [Fintype Z] [DecidableEq A] (T : MarkovForest N σ) (t : Fin N) (y : Option σ)
  (D : Tests N K L σ A) (E : Exterior Z A) (R : Reps N σ M)
  {f : Fin K → PairFactor N σ} {g : Fin L → PairFactor N σ}

theorem touched_append (f : Fin K → PairFactor N σ) (g : Fin L → PairFactor N σ)
    (x : Fin N → σ) :
    T.touchedProd (fun i => (Fin.append f g i).toFactor) t x =
      T.touchedProd (fun i => (f i).toFactor) t x *
      T.touchedProd (fun i => (g i).toFactor) t x := by
  unfold touchedProd
  rw [prod_filter, prod_filter, prod_filter, Fin.prod_univ_add]
  simp only [Fin.append_left, Fin.append_right]

theorem channelU (hf : D.accept = fun i => (f i).toFactor)
    (a b : Choice T t y M) :
    (jointCut T t y D E R).U a b =
      T.binOracle f t R y (unpack T t y a) (unpack T t y b) := by
  rw [T.binOracle_eq_gramTrue, ← hf]
  rfl

theorem channelV (hf : D.accept = fun i => (f i).toFactor)
    (hg : D.signed = fun i => (g i).toFactor) (a b : Choice T t y M) :
    (jointCut T t y D E R).V a b =
      T.binOracle (Fin.append f g) t R y (unpack T t y a) (unpack T t y b) := by
  rw [T.binOracle_eq_gramTrue]
  simp only [Cut.V, jointCut, gramTrue, blockG, hf, hg, touched_append, mul_assoc]

variable {a b c : ℕ}

/-- A common factor scale for both families with no new kernel scale. -/
def merged (I : Input T f a b) (J : Input T g a c) :
    Input T (Fin.append f g) a (b*c) where
  kern := I.kern
  pair k u v := Fin.append (fun i => I.pair i u v * (c : ℤ))
    (fun j => J.pair j u v * (b : ℤ)) k
  hk := I.hk
  hp k u v := by
    refine Fin.addCases (fun i => ?_) (fun j => ?_) k
    · simp only [Fin.append_left, Int.cast_mul, I.hp, Int.cast_natCast, Nat.cast_mul, mul_assoc]
    · simp only [Fin.append_right, Int.cast_mul, J.hp, Int.cast_natCast, Nat.cast_mul]
      ring

variable {r : ℕ}

def gramAt (I : Input T f a b) (dom : List (Option σ))
    (e : Fin (r+1) ≃ Choice T t y M) (k : Fin (r+1) × Fin (r+1)) : ℤ :=
  I.entry dom t R y (inflate T t (e k.1).val) (inflate T t (e k.2).val)

theorem gramAt_cast (I : Input T f a b) (dom : List (Option σ)) (hall : ∀ v, v ∈ dom)
    (e : Fin (r+1) ≃ Choice T t y M) (i j : Fin (r+1)) :
    T.binOracle f t R y (unpack T t y (e i)) (unpack T t y (e j)) * tableScale N M K a b =
      (gramAt T t y R I dom e (i,j) : ℝ) :=
  (I.entry_cast dom hall t R y (inflate T t (e i).val) (inflate T t (e j).val)).symm

theorem mix_cast (I : Input T f a b) (v : Choice T t y M) :
    mixWt T t y v * rowScale T t M a = (I.kern t y v.val.1 : ℝ) := by
  rw [mixWt, weight, MarkovForest.uw, rowScale, Nat.cast_mul, Nat.cast_pow, I.hk]
  have hm : (M : ℝ) ^ (T.children t).card ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.mpr (NeZero.ne M))
  rw [mul_mul_mul_comm, inv_mul_cancel₀ hm, mul_one]

/-- The right mask only needs the inside assignment. The caller supplies
a letter to fill the unused outside coordinates. -/
def rightSet (d : σ) (emit : Fin N → σ → Finset A) (u : Choice T t y M) : Finset A :=
  let z := T.blockAsg t R (fun _ => d) (inflate T t u.val)
  (univ.filter fun i => T.anc t i = true).biUnion (fun i => emit i (z i))

theorem right_eq (d : σ) (u : Choice T t y M) :
    (jointCut T t y D E R).right u = rightSet T t y R d D.emit u := by
  change part T t D true (T.blockAsg t R x0 (unpack T t y u)) = _
  ext z
  simp only [part, rightSet, mem_biUnion, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨i,h,hi⟩
    refine ⟨i,h,?_⟩
    rw [T.blockAsg_of_anc R x0 _ h] at hi
    rw [T.blockAsg_of_anc R (fun _ => d) _ h]
    exact hi
  · rintro ⟨i,h,hi⟩
    refine ⟨i,h,?_⟩
    rw [T.blockAsg_of_anc R (fun _ => d) _ h] at hi
    rw [T.blockAsg_of_anc R x0 _ h]
    exact hi

def maskAt (d : σ) (emit : Fin N → σ → Finset A) (psi : Finset A → ℤ)
    (e : Fin (r+1) ≃ Choice T t y M) (k : Fin (r+1) × Fin (r+1)) : ℤ :=
  psi (rightSet T t y R d emit (e k.1) ∪ rightSet T t y R d emit (e k.2))

theorem maskAt_cast (d : σ) (ψ : Finset A → ℝ) (psi : Finset A → ℤ)
    {p : ℕ} (hψ : ∀ s, ψ s * p = (psi s : ℝ))
    (e : Fin (r+1) ≃ Choice T t y M) (i j : Fin (r+1)) :
    pairValue T t y D E R ψ (e i) (e j) * p =
      (maskAt T t y R d D.emit psi e (i,j) : ℝ) := by
  rw [pairValue, right_eq T t y D E R d, right_eq T t y D E R d, hψ]
  rfl

theorem keyed (e : Fin (r+1) ≃ Choice T t y M) {k : ℕ} (h : (T.children t).card ≤ k) :
    (pairKeys (r+1)).length ≤ (Fintype.card σ * M^k)^2 := by
  have hh : r+1 = Fintype.card (Choice T t y M) := by simpa using Fintype.card_congr e
  rw [pair_length, hh]
  exact Nat.pow_le_pow_left (Positive.card_le T t y h) 2

private theorem lookup_cast (v : Fin (r+1) × Fin (r+1) → ℤ) (i j : Fin (r+1)) :
    (v (i,j) : ℝ) = (fetch (i,j) (packed (pairKeys (r+1)) v) : ℝ) :=
  congrArg (fun z : ℤ => (z : ℝ)) (fetch_packed_mem _ v _ (pair_mem i j)).symm

/-- Materialize the three arrays once for this positive row. A mask
query is made at a union of two candidate masks, not at every subset. -/
@[noinline] def grid (I : Input T f a b) (J : Input T g a c)
    (hf : D.accept = fun i => (f i).toFactor) (hg : D.signed = fun i => (g i).toFactor)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (d : σ) (ψ : Finset A → ℝ)
    (psi : Finset A → ℤ) {p : ℕ} (hp : 0 < p) (hψ : ∀ s, ψ s * p = (psi s : ℝ))
    (dom : List (Option σ)) (hall : ∀ v, v ∈ dom)
    (e : Fin (r+1) ≃ Choice T t y M) :
    Grid (kernel T t y D E R ψ) (mixWt T t y) :=
  let u := gramAt T t y R I dom e
  let v := gramAt T t y R (merged T I J) dom e
  let z := maskAt T t y R d D.emit psi e
  let U := packed (pairKeys (r+1)) u
  let V := packed (pairKeys (r+1)) v
  let Zs := packed (pairKeys (r+1)) z
  cells T t y D E R ψ e (positive_row T (M := M) ha t)
    (positive_gram (N := N) (M := M) (K := K) ha hb)
    (positive_gram (N := N) (M := M) (K := K+L) ha (Nat.mul_pos hb hc)) hp
    (fun i => I.kern t y (e i).val.1)
    (fun i j => fetch (i,j) U) (fun i j => fetch (i,j) V) (fun i j => fetch (i,j) Zs)
    (fun i => mix_cast T t y I (e i))
    (fun i j => by
      rw [channelU T t y D E R hf]
      exact (gramAt_cast T t y R I dom hall e i j).trans (lookup_cast u i j))
    (fun i j => by
      rw [channelV T t y D E R hf hg]
      exact (gramAt_cast T t y R (merged T I J) dom hall e i j).trans (lookup_cast v i j))
    (fun i j => (maskAt_cast T t y D E R d ψ psi hψ e i j).trans (lookup_cast z i j))

end CriticalCounting.Ising.Spine.Positive.BinaryGram
