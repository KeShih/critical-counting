import CriticalCounting.Ising.SpineEmit

/-!
# Conditional child micro-slots on an ordinary physical line

Each main position is followed immediately by m micro-positions. Their first
register copies the main symbol; the second is a fresh child-list index or
none. No joint tuple of child indices is put into an individual state.

Integration notes (review). Scope (review 2026-12-13). SpineEmit proves exact root-component site emission on the support of the unsigned denominator integrand: Physical.chain.law u ≠ 0 and the Lift.gates product over Raw.checks U x rank ∅ ∅ ≠ 0. There, the root batch counts sum to arity s, and Station.sites p c s 0 (ports) (counts) equals `localSites`. In `localSites` each nonreturn slot reads only its own symbol: the letter's tag (the fallback x is never used on support), the before-slot index stored in its mark (forced by Moves.kernel) and its batch count. `launches_exact` transfers Station.launches to these sites under Unmasked and counts = batches F. `packet_exact` is `supported` followed by rfl against SignedRow.packet. Descendant records are still the globally recursive `below`, and the stamp is Station.stamp. The link to Station.program/treeRows (SignedRow.packet_eq) and the signed-support variant via FiniteTape.signedChecks_eq are not stated. This partly closes the SpineStation item 'Site fields computed by a chain slot from its own register', for the root component only. SpineMicro builds `chain T K`, a genuine MarkovForest on (n+1)(m+1) positions with proved par_lt, nonnegativity and row sums. Main slots use T.κ on the copied main symbol with an empty register. Each micro slot copies the main symbol and draws one Option ι, and the parent array is a line when T's is (`physical_children`, `physical_front` ≤ 1). `conditional` turns any subprobability Pool into a stochastic row without division: `none` gets the deficit inside the half-open window [first, first+count) at nonreturn positions, and probability 1 outside it. `physical` instantiates this with window and label from Emit.readSite. The owner/base passed to readSite do not affect the law. ι and the Pool are free parameters, not tied to child lists or to SignedRow.childLaw/capLaw. `physical_alphabet` is the cardinality identity Physical.size·(card ι+1) and duplicates Bundle.alphabet. Micro.active duplicates the window test in Bundle.micro/Bundle.active, and the slot indexing agrees with Bundle.firstSlot/finProdFinEquiv. `symbolEq` is an axiom-free DecidableEq instance. Open: (i) a law statement for `physical`, namely factorization, the marginal on main slots equal to Physical.chain, and the denominator atom preserved (MicroLaw); (ii) Bundle.Decoded.copy/unique on the support, where unique should follow from Bundle.active_unique and Emit.supported plus a ports-length lemma (MicroFibre); (iii) a factor killing `none` in an active window, since Bundle.Decoded.payload assumes `some` and Bundle.micro would read such a `none` as an idle child with sign 1; (iv) generated child rows realizing ι and C from the actual retained child laws; (v) the factor-product identity with J_n/Q_n and the assembled estimator with its error. No cost, size or running-time statement is made, card ι is unconstrained, and the project has no cost model.

Contributed through the Dot helper handoff resumed-forecast-20261213/ising-spine-micro (sha256 0c79ded1...); rechecked here.
-/
noncomputable section
open Finset
open CriticalCounting.Integration.Tapes
set_option linter.unusedSectionVars false

namespace CriticalCounting.Ising.Spine.Micro

open Proposal PortEvents Retain Station

variable {σ ι : Type*} [Fintype σ] [DecidableEq σ] [Fintype ι] [DecidableEq ι]
  {n m : ℕ}

/-- The slot index is ordered first by main position and then by local index. -/
abbrev Pos (n m : ℕ) := Fin ((n+1)*(m+1))
abbrev Cell (σ ι : Type*) := σ × Option ι

def atPos (i : Fin (n+1)) (j : Fin (m+1)) : Pos n m := finProdFinEquiv (i,j)

def pair (k : Pos n m) : Fin (n+1) × Fin (m+1) := finProdFinEquiv.symm k

theorem pair_at (i : Fin (n+1)) (j : Fin (m+1)) : pair (atPos i j) = (i,j) :=
  finProdFinEquiv.symm_apply_apply (i,j)

theorem cover (k : Pos n m) : ∃ i j, atPos (n := n) (m := m) i j = k := by
  obtain ⟨⟨i,j⟩,h⟩ := (finProdFinEquiv :
    Fin (n+1) × Fin (m+1) ≃ Pos n m).surjective k
  exact ⟨i,j,h⟩

structure Draws (n m : ℕ) (σ ι : Type*) [Fintype ι] where
  prob : Fin (n+1) → Fin m → σ → Option ι → ℝ
  nn : ∀ i j a x, 0 ≤ prob i j a x
  mass : ∀ i j a, ∑ x, prob i j a x = 1

variable (T : MarkovForest (n+1) σ) (K : Draws n m σ ι)

def par (m : ℕ) (k : Pos n m) : Option (Pos n m) :=
  Fin.cases (motive := fun _ => Option (Pos n m))
    ((T.par (pair k).1).map (fun p => atPos p (Fin.last m)))
    (fun j => some (atPos (pair k).1 j.castSucc)) (pair k).2

theorem par_main (i : Fin (n+1)) :
    par T m (atPos i 0) = (T.par i).map (fun p => atPos p (Fin.last m)) := by
  simp only [par, pair_at, Fin.cases_zero]

theorem par_draw (i : Fin (n+1)) (j : Fin m) :
    par T m (atPos i j.succ) = some (atPos i j.castSucc) := by
  simp only [par, pair_at, Fin.cases_succ]

theorem par_lt (k l : Pos n m) (h : par T m k = some l) : l < k := by
  obtain ⟨i,j,rfl⟩ := cover k
  revert h
  refine Fin.cases ?_ (fun r => ?_) j
  · rw [par_main]
    intro h
    obtain ⟨p,hp,rfl⟩ := Option.map_eq_some_iff.mp h
    have hpi : p.val + 1 ≤ i.val := T.par_lt i p hp
    have hm := Nat.mul_le_mul_left (m+1) hpi
    rw [Nat.mul_succ] at hm
    change m+(m+1)*p.val < 0+(m+1)*i.val
    omega
  · rw [par_draw]
    intro h
    obtain rfl := Option.some.inj h
    change r.val+(m+1)*i.val < r.val+1+(m+1)*i.val
    omega

private theorem line_pred {N : ℕ} (i j : Fin (N+1)) (h : j.val+1 = i.val) :
    Raw.linePar i = some j := by
  revert h
  refine Fin.cases ?_ (fun k => ?_) i
  · simp
  · intro h
    have he : j = k.castSucc := Fin.ext (Nat.succ.inj h)
    simp only [he, Raw.linePar, Fin.cases_succ]

theorem par_line (h : T.par = Raw.linePar) (m : ℕ) :
    par T m = Raw.linePar (n := (n+1)*m+n) := by
  funext k
  obtain ⟨i,j,rfl⟩ := cover k
  refine Fin.cases ?_ (fun r => ?_) j
  · rw [par_main, h]
    refine Fin.cases ?_ (fun l => ?_) i
    · have h0 : atPos (0 : Fin (n+1)) (0 : Fin (m+1)) = 0 := by
        apply Fin.ext
        change 0+(m+1)*0 = 0
        simp
      rw [h0]
      simp only [Raw.linePar, Fin.cases_zero, Option.map_none]
    · rw [show Raw.linePar l.succ = some l.castSucc by simp [Raw.linePar], Option.map_some]
      symm
      apply line_pred (N := (n+1)*m+n)
      change m+(m+1)*l.val+1 = 0+(m+1)*(l.val+1)
      rw [Nat.mul_succ]
      omega
  · rw [par_draw]
    symm
    apply line_pred (N := (n+1)*m+n)
    change r.val+(m+1)*i.val+1 = r.val+1+(m+1)*i.val
    omega

def mainRow (i : Fin (n+1)) (p : Option (Cell σ ι)) (u : Cell σ ι) : ℝ :=
  if u.2 = none then T.κ i (p.map Prod.fst) u.1 else 0

def microRow (i : Fin (n+1)) (j : Fin m) : Option (Cell σ ι) → Cell σ ι → ℝ
  | none, u => mainRow T i none u
  | some p, u => if u.1 = p.1 then K.prob i j p.1 u.2 else 0

def trans (k : Pos n m) (p : Option (Cell σ ι)) (u : Cell σ ι) : ℝ :=
  Fin.cases (motive := fun _ => ℝ) (mainRow T (pair k).1 p u)
    (fun j => microRow T K (pair k).1 j p u) (pair k).2

theorem main_sum (i : Fin (n+1)) (p : Option (Cell σ ι)) : ∑ u, mainRow T i p u = 1 := by
  rw [Fintype.sum_prod_type]
  simp [mainRow, T.κ_sum]

theorem trans_nn (k : Pos n m) (p : Option (Cell σ ι)) (u : Cell σ ι) :
    0 ≤ trans T K k p u := by
  have hmain : ∀ i p, 0 ≤ mainRow T i p u := by
    intro i p
    rw [mainRow]
    split_ifs
    · exact T.κ_nonneg _ _ _
    · exact le_rfl
  obtain ⟨i,j,rfl⟩ := cover k
  refine Fin.cases ?_ (fun r => ?_) j
  · simp only [trans, pair_at, Fin.cases_zero]
    exact hmain _ _
  · simp only [trans, pair_at, Fin.cases_succ]
    cases p with
    | none => exact hmain _ _
    | some p =>
      rw [microRow]
      split_ifs
      · exact K.nn _ _ _ _
      · exact le_rfl

theorem trans_sum (k : Pos n m) (p : Option (Cell σ ι)) : ∑ u, trans T K k p u = 1 := by
  obtain ⟨i,j,rfl⟩ := cover k
  refine Fin.cases ?_ (fun r => ?_) j
  · simp only [trans, pair_at, Fin.cases_zero]
    exact main_sum _ _ _
  · simp only [trans, pair_at, Fin.cases_succ]
    cases p with
    | none => exact main_sum _ _ _
    | some p =>
      rw [Fintype.sum_prod_type, sum_eq_single p.1]
      · simp [microRow, K.mass]
      · intro a _ hne
        simp [microRow, hne]
      · simp

def chain : MarkovForest ((n+1)*(m+1)) (Cell σ ι) where
  par := par T m
  par_lt := par_lt T
  κ := trans T K
  κ_nonneg := trans_nn T K
  κ_sum := trans_sum T K

/-- A prescribed child-list distribution. Missing mass is assigned to none,
and slots outside the active interval are deterministically none. -/
structure Pool (m : ℕ) (V ι : Type*) [Fintype ι] where
  prob : Fin m → V → ι → ℝ
  nn : ∀ j v a, 0 ≤ prob j v a
  mass : ∀ j v, ∑ a, prob j v a ≤ 1

variable {V : Type*} (C : Pool m V ι)

def active (i : Fin (n+1)) (j : Fin m) (a : Site V) : Prop :=
  i.val < n ∧ a.first ≤ j.val ∧ j.val < a.first + a.count

instance activeDecidable (i : Fin (n+1)) (j : Fin m) (a : Site V) :
    Decidable (active i j a) := by unfold active; infer_instance

def conditional (i : Fin (n+1)) (j : Fin m) (a : Site V) : Option ι → ℝ
  | none => if active i j a then 1 - ∑ x, C.prob j a.label x else 1
  | some x => if active i j a then C.prob j a.label x else 0

theorem conditional_nn (i : Fin (n+1)) (j : Fin m) (a : Site V) (x : Option ι) :
    0 ≤ conditional C i j a x := by
  cases x with
  | none =>
    rw [conditional]
    split_ifs
    · exact sub_nonneg.mpr (C.mass _ _)
    · exact zero_le_one
  | some x =>
    rw [conditional]
    split_ifs
    · exact C.nn _ _ _
    · exact le_rfl

theorem conditional_mass (i : Fin (n+1)) (j : Fin m) (a : Site V) :
    ∑ x, conditional C i j a x = 1 := by
  rw [Fintype.sum_option]
  by_cases h : active i j a <;> simp [conditional, h]

theorem conditional_idle (i : Fin (n+1)) (j : Fin m) (a : Site V) (h : ¬ active i j a)
    (x : Option ι) : conditional C i j a x = if x = none then 1 else 0 := by
  cases x <;> simp [conditional, h]

theorem conditional_total (i : Fin (n+1)) (j : Fin m) (a : Site V)
    (h : active i j a) (hm : ∑ x, C.prob j a.label x = 1) :
    conditional C i j a none = 0 := by
  simp [conditional, h, hm]

section Graph

variable {E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {Δ : ℕ} (G : WeightedMultigraph V E) (pf ps : E → Fin Δ)
  (U : Finset (V × Fin Δ)) (x : V × Fin Δ)
  (hΔ : 2 ≤ Δ) (hinj : Function.Injective (G.endPort pf ps))
  (s : PlaneShape) (B : ℕ) (b : PlaneShape → (V × Fin Δ) → ℝ)
  (S : (V × Fin Δ) → ℝ) (hv : ∀ v, Proposal.Batch.Valid (table b s v) (S v))

local notation "Letter" => Lift.Symbol (Option (XDart V E Δ)) (arity s) B

def actual (owner n : ℕ) (C : Pool (arity s) (V × Fin Δ) ι) :
    Draws n (arity s) Letter ι where
  prob i j a := conditional C i j (Emit.readSite G pf ps x owner (owner+1) s a)
  nn i j _ := conditional_nn C i j _
  mass i j _ := conditional_mass C i j _

private def sumEq {A D : Type*} [DecidableEq A] [DecidableEq D] :
    DecidableEq (A ⊕ D)
  | .inl x, .inl y =>
    if h : x = y then isTrue (congrArg Sum.inl h) else isFalse (fun he => h (Sum.inl.inj he))
  | .inr x, .inr y =>
    if h : x = y then isTrue (congrArg Sum.inr h) else isFalse (fun he => h (Sum.inr.inj he))
  | .inl _, .inr _ => isFalse (by intro h; cases h)
  | .inr _, .inl _ => isFalse (by intro h; cases h)

/-- Explicit decidable equality by the component instances, independent of
opacity of the nested alphabet abbreviation. -/
def symbolEq (V E : Type*) [DecidableEq V] [DecidableEq E] (Δ m B : ℕ) :
    DecidableEq (Lift.Symbol (Option (XDart V E Δ)) m B) :=
  letI : DecidableEq ((V × Fin (Δ-1)) ⊕ E) := sumEq
  inferInstanceAs (DecidableEq ((Option (((V × Fin (Δ-1)) ⊕ E) × Bool)) ×
    (Option (Fin (m+1) × Fin (B+1)) × (Fin (m+1) × Bool))))

def physical (hΔ : 2 ≤ Δ) (hinj : Function.Injective (G.endPort pf ps))
    (s : PlaneShape) (B : ℕ) (b : PlaneShape → (V × Fin Δ) → ℝ)
    (S : (V × Fin Δ) → ℝ) (hv : ∀ v, Proposal.Batch.Valid (table b s v) (S v))
    (owner n : ℕ) (C : Pool (arity s) (V × Fin Δ) ι) :=
  letI : DecidableEq (Lift.Symbol (Option (XDart V E Δ)) (arity s) B) :=
    symbolEq V E Δ (arity s) B
  chain (Physical.chain G pf ps U x hΔ hinj s B b S hv n) (actual G pf ps x s B owner n C)

theorem physical_alphabet :
    Fintype.card (Cell Letter ι) =
      Physical.size V E Δ (arity s) B * (Fintype.card ι + 1) := by
  rw [Fintype.card_prod, Physical.letter_card, Fintype.card_option]

theorem physical_line (owner n : ℕ) (C : Pool (arity s) (V × Fin Δ) ι) :
    (physical G pf ps U x hΔ hinj s B b S hv owner n C).par =
       Raw.linePar (n := (n+1)*(arity s)+n) :=
  letI : DecidableEq Letter := symbolEq V E Δ (arity s) B
  par_line (Physical.chain G pf ps U x hΔ hinj s B b S hv n) rfl (arity s)

theorem physical_children (owner n : ℕ) (C : Pool (arity s) (V × Fin Δ) ι)
    (i : Pos n (arity s)) :
    ((physical G pf ps U x hΔ hinj s B b S hv owner n C).children i).card ≤ 1 :=
  FiniteTape.line_children _ (physical_line G pf ps U x hΔ hinj s B b S hv owner n C) i

theorem physical_front (owner n k : ℕ) (C : Pool (arity s) (V × Fin Δ) ι) :
    ((physical G pf ps U x hΔ hinj s B b S hv owner n C).front k).card ≤ 1 :=
  FiniteTape.line_front _ (physical_line G pf ps U x hΔ hinj s B b S hv owner n C) k

end Graph

end CriticalCounting.Ising.Spine.Micro
