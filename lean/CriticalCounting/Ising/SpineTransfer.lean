import CriticalCounting.Ising.SpineStack

/-!
# Unary factorization of one strict-prefix avoidance column

For a fixed child ordinal j, every earlier site emits one avoidance test.
Exactly the launching site emits the continuation f. Nothing after the
launch is tested, and same-site children do not block one another. The
external entry contributes one additional avoidance test. The signed
channel does not enter this transfer.

Integration notes (review). Scope (review 2026-12-13). This module proves a pointwise identity on one lifted word. On every word q with Stack.density q ≠ 0, the n live positions of the physical chain each carry one unary test toll j D f. An earlier site gives avoid({label},D), the site whose batch contains ordinal j gives f(label), and later sites give 1; the terminal position is inert. With the extra entry factor avoid({x},D), the product equals avoid(prior_j,D)·f(launch_j) for the launch/prior of Stack.parent (`product`, via `action` over arbitrary counts including zeros and repeated labels). f : Port → ℝ depends on the launch vertex only. This is the integrand of the unsigned strict-prefix transfer Post.transfer, not of Post.full: neither the signed gate Raw.signed nor obstacle-dependent child profiles f_j(launch)(D ∪ prior) appear. No integral, normalisation, oracle, error bound or cost is stated here; see SpineTransferIntegral.

Contributed through the Dot helper handoff resumed-forecast-20261213/ising-spine-transfer (sha256 238b57ed...); rechecked here.
-/

noncomputable section
open Finset
set_option linter.unusedSectionVars false
namespace CriticalCounting.Ising.Spine.Transfer
open AncestorMask WeightedMultigraph Retain Station Siblings Stack
open Post Proposal PortEvents PathMarks

variable {V E : Type} [DecidableEq V]

def toll (j : ℕ) (D : Finset V) (f : V → ℝ) (a : Site V) : ℝ :=
  if a.first + a.count ≤ j then avoid {a.label} D
  else if a.first ≤ j then f a.label else 1

theorem toll_unit (j : ℕ) (D : Finset V) (f : V → ℝ)
    (hf : ∀ v, f v ∈ Set.Icc (0:ℝ) 1) (a : Site V) :
    toll j D f a ∈ Set.Icc (0:ℝ) 1 := by
  unfold toll avoid
  split_ifs <;> first | exact hf _ | simp

theorem after (s : PlaneShape) (D : Finset V) (f : V → ℝ)
    (vs : List V) (rs : List ℕ) (i j : ℕ) (h : j < i) :
    ((sites 0 1 s i vs rs).map (toll j D f)).prod = 1 := by
  induction vs generalizing i rs with
  | nil => simp [sites]
  | cons v vs ih =>
    cases rs with
    | nil => simp [sites]
    | cons r rs =>
      rw [sites, List.map_cons, List.prod_cons, ih rs (i+r) (by omega)]
      simp [toll, show ¬i+r ≤ j by omega, show ¬i ≤ j by omega]

/-- Advance the inherited prefix only on leaving a whole batch. The
induction also covers arbitrarily many intervening zero counts. -/
theorem action [Fintype V] (s : PlaneShape) (x : V) (D : Finset V) (f : V → ℝ)
    (P : Finset V) (vs : List V) (rs : List ℕ) (i j : ℕ)
    (hl : rs.length = vs.length) (hj : j < rs.sum) :
    avoid P D * ((sites 0 1 s i vs rs).map (toll (i+j) D f)).prod =
      avoid (((schedule P vs rs)[j]?).getD (x,∅)).2 D *
        f (((schedule P vs rs)[j]?).getD (x,∅)).1 := by
  induction vs generalizing P i j rs with
  | nil => cases rs <;> simp at hl hj
  | cons v vs ih =>
    cases rs with
    | nil => simp at hl
    | cons r rs =>
      rw [sites, List.map_cons, List.prod_cons, schedule]
      by_cases ht : j < r
      · rw [after s D f vs rs (i+r) (i+j) (by omega),
          List.getElem?_append_left (by simpa using ht), List.getElem?_replicate, if_pos ht]
        simp [toll, show ¬i+r ≤ i+j by omega]
      · have he : avoid P D * avoid {v} D = avoid (insert v P) D := by
          rw [← avoid_left]
          simp
        rw [List.getElem?_append_right (by simp; omega), List.length_replicate,
          toll, if_pos (show i+r ≤ i+j by omega), ← mul_assoc, he]
        rw [List.sum_cons] at hj
        have h := ih (insert v P) rs (i+r) (j-r) (by simpa using hl) (by omega)
        rwa [show i+r+(j-r) = i+j by omega] at h

variable [Fintype V] [Fintype E] [DecidableEq E]
  {Δ : ℕ} (G : WeightedMultigraph V E) (pf ps : E → Fin Δ)
  (U : Finset (V × Fin Δ)) (x : V × Fin Δ) (rank : XDart V E Δ → ℕ)
  (hΔ : 2 ≤ Δ) (hinj : Function.Injective (G.endPort pf ps))
  (s : PlaneShape) (B : ℕ)
  (z : PlaneShape → (V × Fin Δ) → ℝ)
  (S : (V × Fin Δ) → ℝ) (hv : ∀ v, Batch.Valid (table z s v) (S v))

local notation "Port" => V × Fin Δ
local notation "Sym" => Lift.Symbol (Option (XDart V E Δ)) (arity s) B

def test (n : ℕ) (j : Fin (arity s)) (D : Finset Port) (f : Port → ℝ)
    (i : Fin (n+1)) (a : Sym) : ℝ :=
  if i.val < n then toll j.val D f (Emit.readSite G pf ps x 0 1 s a) else 1

theorem test_unit (n : ℕ) (j : Fin (arity s)) (D : Finset Port) (f : Port → ℝ)
    (hf : ∀ v, f v ∈ Set.Icc (0:ℝ) 1) (i : Fin (n+1)) (a : Sym) :
    test G pf ps x s B n j D f i a ∈ Set.Icc (0:ℝ) 1 := by
  rw [test]
  split
  · exact toll_unit _ _ _ hf _
  · simp

theorem product {n : ℕ} (q : Fin (n+1) → Sym)
    (hq : density G pf ps U x rank hΔ hinj s B z S hv q ≠ 0)
    (j : Fin (arity s)) (D : Finset Port) (f : Port → ℝ) :
    avoid {x} D * (∏ i, test G pf ps x s B n j D f i (q i)) =
      avoid (locations G pf ps x s B q j).2 D * f (locations G pf ps x s B q j).1 := by
  obtain ⟨hw,ha⟩ := mul_ne_zero_iff.mp hq
  obtain ⟨hl,hs⟩ := Stack.accepted G pf ps U x rank hΔ hinj s B z S hv q hq
  have hx := (Emit.supported G pf ps U x rank hΔ hinj s z S hv q hw ha 0 1).2
  have h := action s x D f {x} _ _ 0 j.val hl (by rw [hs]; exact j.isLt)
  rw [zero_add, hx, Emit.localSites, List.map_ofFn, Fin.prod_ofFn] at h
  rw [Fin.prod_univ_castSucc, test, if_neg (by simp), mul_one]
  refine Eq.trans (congrArg (avoid {x} D * ·) ?_) h
  exact prod_congr rfl fun i _ => if_pos (show i.castSucc.val < n from i.isLt)

end CriticalCounting.Ising.Spine.Transfer
