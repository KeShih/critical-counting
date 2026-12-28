import CritFPTAS.IntegT4

/-!
# Satisfiability of `ContactIntSpecT`, part 2: definitions shared by the nodes

Design: `formalization/reports/I4-design.md`.  Moved here (round 1) from `IntegT4Nodes.lean`
without change, so that the proofs of the nodes can sit upstream of the assembly:

* `liveInt` — the true live integral at horizon `h` on one public table;
* `ObjRepT.smulQ` and its value and size (proved);
* the tensor space `TSp E r = ℓ²(Fin r; E)`, `tvec`, `tensorOp`;
* joint terms `JTerm` (value, well-formedness, size);
* `a5C` — the (A5) component selected by a flag;
* arithmetic helpers for polynomial bounds (proved).
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS

namespace I4

open Finset
open scoped RealInnerProductSpace
open CriticalCounting.Ising.Cost (sizeQ sizeQ_pos sizeQ_mul_le)

variable {d : ℕ}

/-! ## The live integral -/

open Classical in
/-- **The true live integral at horizon `h`** of key-space data on the table `𝔗`:
`∑_{|w| = h} μ_h(w) ⟨v, (draw-averaged product along w) u⟩` (original masses, live words). -/
noncomputable def liveInt {V : Type} [DecidableEq V] (P : DirectedProblem V d)
    (𝔗 : PublicTable V d) (h : ℕ) {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u v : E) (M : TKey V d → E →L[ℝ] E) : ℝ :=
  ∑ w : Word d h, (if P.live w then mass d h else 0) * readFn P 𝔗 u v M h w

/-! ## Scaling an objective (proved) -/

end I4

namespace ObjRepT

open scoped RealInnerProductSpace
open CriticalCounting.Ising.Cost (sizeQ sizeQ_pos sizeQ_mul_le)

variable {V : Type} [DecidableEq V] {d : ℕ}

/-- Multiply the final vector by a rational. -/
def smulQ (c : ℚ) (o : ObjRepT V d) : ObjRepT V d := ⟨o.r, o.ent, o.f, fun p => c * o.e p⟩

theorem valT_smulQ (c : ℚ) (o : ObjRepT V d) (t : ℕ) {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (M : TKey V d → E →L[ℝ] E) (u v : E) :
    (o.smulQ c).valT t M u v = (c : ℝ) * o.valT t M u v := by
  show ⟪v, ∑ p, ((c * o.e p : ℚ) : ℝ) • agg o.cores o.fR (o.keyOps M) u t p⟫ = _
  unfold valT mpObjective eR
  simp only [Rat.cast_mul, mul_smul, ← Finset.smul_sum, inner_smul_right]

theorem r_le_size (o : ObjRepT V d) : o.r ≤ o.size := by unfold size; omega

theorem size_smulQ_le (c : ℚ) (o : ObjRepT V d) : (o.smulQ c).size ≤ o.size + o.r * sizeQ c := by
  have h : ∀ i, sizeQ (c * o.e i) ≤ sizeQ c + sizeQ (o.e i) := fun i => sizeQ_mul_le _ _
  have hs : ∑ i, (sizeQ (o.f i) + sizeQ (c * o.e i)) ≤
      ∑ i, (sizeQ (o.f i) + sizeQ (o.e i)) + o.r * sizeQ c := by
    calc ∑ i, (sizeQ (o.f i) + sizeQ (c * o.e i))
        ≤ ∑ i, (sizeQ (o.f i) + sizeQ (o.e i) + sizeQ c) :=
          Finset.sum_le_sum fun i _ => by have := h i; omega
      _ = ∑ i, (sizeQ (o.f i) + sizeQ (o.e i)) + o.r * sizeQ c := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            smul_eq_mul]
  show o.r + o.ent.length + (o.ent.map fun e => e.1.size + ∑ i, ∑ j, sizeQ (e.2 i j)).sum +
      ∑ i, (sizeQ (o.f i) + sizeQ (c * o.e i)) ≤ o.size + o.r * sizeQ c
  unfold size
  omega

end ObjRepT

namespace I4

open Finset
open scoped RealInnerProductSpace
open CriticalCounting.Ising.Cost (sizeQ sizeQ_pos sizeQ_mul_le)

variable {d : ℕ}

/-! ## The tensor space `E ⊗ ℝ^r` and joint terms (definitions, sorry-free) -/

section Tensor

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- `E ⊗ ℝ^r`, realized as `ℓ²(Fin r; E)`. -/
abbrev TSp (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (r : ℕ) : Type :=
  WithLp 2 (Fin r → E)

/-- The elementary tensor `u ⊗ x` for a rational vector `x`. -/
noncomputable def tvec {r : ℕ} (u : E) (x : Fin r → ℚ) : TSp E r :=
  WithLp.toLp 2 (fun p => (x p : ℝ) • u)

/-- The operator `T ⊗ A` on `E ⊗ ℝ^r`: `(T ⊗ A) y = (∑_q A_{pq} T y_q)_p`. -/
noncomputable def tensorOp {r : ℕ} (T : E →L[ℝ] E) (A : Matrix (Fin r) (Fin r) ℚ) :
    TSp E r →L[ℝ] TSp E r :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin r => E)).symm.toContinuousLinearMap ∘L
    (ContinuousLinearMap.pi fun p =>
      ∑ q, ((A p q : ℚ) : ℝ) • (T ∘L ContinuousLinearMap.proj q)) ∘L
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin r => E)).toContinuousLinearMap

end Tensor

/-- **A joint term** (algorithm.md §4, one summand of the (A5) slice functional after tensoring
with one known product).  The **joint table** `tab` runs the unknown's `kU` trials first (then the
known product's trials, local deterministic reads, …).  At layers `< hU` the unknown acts by its
matrix at the projected key; at layers `hU ≤ j < h` (at most one "extra step that involves no
unknown matrix") it acts by the identity.  The known side is a rational matrix of width `r` for
every joint key (the known matrix, times the local coefficient and letter selection, as decided by
the joint key), with rational endpoints `uK, vK`; `σ` is a rational scale. -/
structure JTerm (V : Type) (d : ℕ) where
  /-- the joint table (unknown trials first) -/
  tab : PublicTable V d
  /-- number of unknown trials (a prefix of the joint reports) -/
  kU : ℕ
  /-- number of layers in which the unknown acts -/
  hU : ℕ
  /-- horizon of the live integral -/
  h : ℕ
  /-- known width -/
  r : ℕ
  /-- the known matrix of a joint key -/
  A : TKey V d → Matrix (Fin r) (Fin r) ℚ
  /-- a bit bound for the known matrices -/
  abits : ℕ
  /-- known initial vector -/
  uK : Fin r → ℚ
  /-- known final vector -/
  vK : Fin r → ℚ
  /-- scale -/
  σ : ℚ

namespace JTerm

variable {V : Type} [DecidableEq V]

/-- The unknown's key of a joint key: keep time, dart and letter, and the first `kU` reports. -/
def projU (τ : JTerm V d) (κ : TKey V d) : TKey V d :=
  (κ.1, κ.2.1, κ.2.2.1, κ.2.2.2.1, κ.2.2.2.2.take τ.kU)

/-- The joint key operators `(M or 1) ⊗ A` on `E ⊗ ℝ^r`. -/
noncomputable def ops (τ : JTerm V d) {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (M : TKey V d → E →L[ℝ] E) (κ : TKey V d) : TSp E τ.r →L[ℝ] TSp E τ.r :=
  tensorOp (if κ.1 < τ.hU then M (τ.projU κ) else ContinuousLinearMap.id ℝ E) (τ.A κ)

/-- **The value of a joint term** on unknown key-space data: `σ` times the live integral of the
joint product on the joint table. -/
noncomputable def val (τ : JTerm V d) (P : DirectedProblem V d) {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (M : TKey V d → E →L[ℝ] E) (u v : E) : ℝ :=
  (τ.σ : ℝ) * liveInt P τ.tab τ.h (tvec u τ.uK) (tvec v τ.vK) (τ.ops M)

/-- Well-formedness: contractive known matrices with bounded bits, unit known endpoints, at most
one extra layer. -/
def Contr (τ : JTerm V d) : Prop :=
  (∀ κ, IsContrQ (τ.A κ)) ∧ (∀ κ i j, sizeQ (τ.A κ i j) ≤ τ.abits) ∧
    ∑ i, τ.uK i ^ 2 ≤ 1 ∧ ∑ i, τ.vK i ^ 2 ≤ 1 ∧ τ.hU ≤ τ.h ∧ τ.h ≤ τ.hU + 1

/-- Size of the known data of a joint term. -/
def size (τ : JTerm V d) : ℕ :=
  τ.r + τ.abits + τ.h + τ.kU + ∑ i, (sizeQ (τ.uK i) + sizeQ (τ.vK i)) + sizeQ τ.σ

theorem h_le_size (τ : JTerm V d) : τ.h ≤ τ.size := by unfold size; omega

theorem sizeQ_σ_le_size (τ : JTerm V d) : sizeQ τ.σ ≤ τ.size := by unfold size; omega

end JTerm

/-- The (A5) component selected by a flag (`true`: first, `false`: second). -/
noncomputable def a5C {V : Type} [DecidableEq V] (hd : 2 ≤ d) (P : DirectedProblem V d)
    (b : Factor d) (X : LState d) (cmp : Bool) (g : Fn d) : ℝ :=
  if cmp then a5Fst hd P b X g else a5Snd hd P b X g

/-! ## Arithmetic helpers (proved) -/

section Arith

theorem add_le_pow_succ {Y a b e : ℕ} (hY : 2 ≤ Y) (ha : a ≤ Y ^ e) (hb : b ≤ Y ^ e) :
    a + b ≤ Y ^ (e + 1) := by
  calc a + b ≤ 2 * Y ^ e := by omega
    _ ≤ Y * Y ^ e := Nat.mul_le_mul_right _ hY
    _ = Y ^ (e + 1) := by ring

theorem pow_mono_exp {Y e e' : ℕ} (hY : 1 ≤ Y) (h : e ≤ e') : Y ^ e ≤ Y ^ e' :=
  Nat.pow_le_pow_right hY h

theorem le_pow_of_le {Y a e : ℕ} (hY : 1 ≤ Y) (ha : a ≤ Y) (he : 1 ≤ e) : a ≤ Y ^ e :=
  ha.trans (by simpa using Nat.pow_le_pow_right hY he)

theorem nat_le_two_pow (c : ℕ) : c + 1 ≤ 2 ^ c := Nat.lt_two_pow_self

end Arith

end I4

end CritFPTAS
