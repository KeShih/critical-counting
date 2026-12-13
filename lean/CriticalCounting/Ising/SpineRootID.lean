import CriticalCounting.Ising.SpineBuilder

/-!
# Direct sample IDs at a unique frontier vertex

The proof of the earlier joint estimate uses a noncanonical numbering of
a singleton function space. Here the output array is indexed by the raw
ID of the root representative itself. A permutation witnesses agreement
of the estimates; no algorithm needs to construct that permutation.

Integration notes (review). For a single-root forest, namely the unique element r of T.front 0 with r.val = 0, this module shows that SpineBuilder's Classical numbering of the root slots (Positive.numbering = Fintype.equivOfCardEq) is proof-only. The raw row R r none, indexed directly by i : Fin M, is a permutation (ids, noncomputable, used only in proofs) of Positive.sample. Component, being a statement about sums, is permutation invariant (permute). So positive law (raw_support), both Component buckets and any per-slot predicate (transport, e.g. the good/read conjunct of PacketQ.sample_component) hold for the raw array. ancestor discharges SpinePositiveBatch.Packed.root's premise hr. Positive.front_one discharges hf for the micro trace, but that specialisation is not stated here. same_picker holds by definition: Minimizes does not read the Exterior, and ψ relates to E only through the Oracle hypothesis. archive_component concerns X = Positive.tables (integerPick ar) r none, i.e. the root row of the noncomputable mkReps reference table for integerPick. It is not about the compiled archive Packed.stored, whose root row Packed.root identifies with tables (Packed.padded P) r, a different picker. For P = BinaryGram.rows the two pickers coincide, because the cells are exact scaled casts of the kernel and kernel_snapshot holds, but no lemma proves this. The intended corollary is not stated: view d (stored … N) r none has positive law and satisfies Component, obtained from Packed.root + ancestor + raw_support/transport + padded_minimizes. Still open: instantiating T, D (as pair factors), E and computable Inputs I, J and psi for an Ising row; deriving Oracle E ψ ζ (no link to SpineScalar); assembling Components into Pool.Swap (the decoder identity b − a = value − ΣJ/ΣQ, and the floor γ linked to kept_cap); the row chain; and Pool.Hybrid for SpineLayer.canonical_query. This project has no cost model.

Contributed through the Dot helper handoff resumed-forecast-20261213/ising-spine-packet-root-id (sha256 9fe1a326...; 12 #print lines removed); rechecked here.
-/
open Finset
open CriticalCounting.Integration
open CriticalCounting.Integration.Tapes
open CriticalCounting.Integration.Tapes.MarkovForest
set_option linter.unusedSectionVars false

namespace CriticalCounting.Ising.Spine.RootID

variable {N M K L l : ℕ} {σ Z Z' A : Type} [Fintype σ] [DecidableEq σ] [Nonempty σ]
  [NeZero M] [Fintype Z] [Fintype Z'] [DecidableEq A]
  (T : MarkovForest N σ) (r : Fin N) (hr : r.val = 0) (hf : (T.front 0).card = 1)

/-- The actual returned block at the root, without a chosen equivalence. -/
def root (R : Reps N σ M) (a : Fin N) : Fin M → Fin N → σ := R a none

include hr in
theorem mem : r ∈ T.front 0 := by
  simpa only [hr] using T.mem_front_self r

include hr hf in
theorem unique {a : Fin N} (ha : a ∈ T.front 0) : a = r := by
  have hm := mem T r hr
  obtain ⟨w,hw⟩ := card_eq_one.mp hf
  rw [hw, mem_singleton] at ha hm
  exact ha.trans hm.symm

include hr hf in
theorem top_eq (w : Fin N) : T.top 0 w = r :=
  unique T r hr hf (T.top_mem_front (Nat.zero_le w.val))

include hr hf in
theorem ancestor (w : Fin N) : T.anc r w = true := by
  simpa only [top_eq T r hr hf w] using T.anc_top (Nat.zero_le w.val)

include hr in
theorem no_parent : T.par r = none := by
  cases h : T.par r with
  | none => rfl
  | some p =>
    have hp : p.val < r.val := T.par_lt r p h
    omega

/-- Proof-only change of coordinates between analytic and raw IDs. -/
noncomputable def ids (m : ℕ) : Equiv.Perm (Fin m) where
  toFun i := Positive.numbering T hf m i ⟨r,mem T r hr⟩
  invFun j := (Positive.numbering T hf m).symm (fun _ => j)
  left_inv := by
    intro i
    apply (Positive.numbering T hf m).injective
    rw [Equiv.apply_symm_apply]
    funext a
    have ha : a = (⟨r,mem T r hr⟩ : ↥(T.front 0)) :=
      Subtype.ext (unique T r hr hf a.property)
    rw [ha]
  right_inv := by
    intro j
    exact congrFun ((Positive.numbering T hf m).apply_symm_apply (fun _ => j)) ⟨r,mem T r hr⟩

theorem sample_eq (R : Reps N σ M) (i : Fin M) :
    Positive.sample T R hf i = root R r (ids T r hr hf M i) := by
  funext w
  have hm := mem T r hr
  rw [Positive.sample, MarkovForest.decode, if_neg (Nat.not_lt_zero _),
    top_eq T r hr hf w, MarkovForest.pst, no_parent T r hr, Option.map_none,
    Compact.fill, dif_pos hm]
  rfl

include hr hf in
theorem raw_eq (R : Reps N σ M) (X : Fin M → Fin N → σ)
    (hX : X = R r none) (i : Fin M) :
    X i = Positive.sample T R hf ((ids T r hr hf M).symm i) := by
  rw [sample_eq T r hr hf, Equiv.apply_symm_apply, hX]
  rfl

include hr hf in
theorem raw_support (p : Positive.Picker T M) (X : Fin M → Fin N → σ)
    (hX : X = Positive.tables T p r none) (i : Fin M) :
    0 < T.law (X i) := by
  rw [raw_eq T r hr hf (Positive.tables T p) X hX i]
  exact Positive.sample_supported T hf p _

theorem permute {ζ q j : ℝ} (e : Equiv.Perm (Fin M)) (H F : Fin M → ℝ)
    (hc : Positive.Component M l ζ q j H F) :
    Positive.Component M l ζ q j (fun i => H (e i)) (fun i => F (e i)) := by
  refine ⟨fun i => hc.1 _,fun i => hc.2.1 _,?_⟩
  have hd : ∑ i, H (e i)*F (e i) = ∑ i, H i*F i :=
    Equiv.sum_comp e (fun i => H i*F i)
  rw [Equiv.sum_comp e H,hd]
  exact hc.2.2

include hr hf in
/-- The same reindexing transports support, accepted packets, signed
value, unnormalized numerator and unnormalized denominator together. -/
theorem transport {ζ q j : ℝ} (R : Reps N σ M) (X : Fin M → Fin N → σ)
    (hX : X = R r none) (H F : (Fin N → σ) → ℝ) (ok : (Fin N → σ) → Prop)
    (h : Positive.Component M l ζ q j
      (fun i => H (Positive.sample T R hf i)) (fun i => F (Positive.sample T R hf i)) ∧
      ∀ i, H (Positive.sample T R hf i) ≠ 0 → ok (Positive.sample T R hf i)) :
    Positive.Component M l ζ q j (fun i => H (X i)) (fun i => F (X i)) ∧
      ∀ i, H (X i) ≠ 0 → ok (X i) := by
  have e : X = fun i => Positive.sample T R hf ((ids T r hr hf M).symm i) :=
    funext (raw_eq T r hr hf R X hX)
  rw [e]
  exact ⟨permute (ids T r hr hf M).symm _ _ h.1, fun i => h.2 _⟩

variable (D : Positive.Tests N K L σ A) (O : Positive.Exterior Z A)
  (O' : Positive.Exterior Z' A) (ψ : Finset A → ℝ)

/-- The exterior enters the greedy kernel only via ψ. In particular,
changing its carrier or its signed outside function does not alter the
chosen sequence for a fixed archive. -/
theorem same_picker (p : Positive.Picker T M) (h : Positive.Minimizes T D O ψ p) :
    Positive.Minimizes T D O' ψ p := h

include hr hf in
theorem archive_component {ζ : ℝ} (hn : N ≤ l) (ho : Positive.Oracle O' ψ ζ)
    (ar : Positive.Archive T D O ψ M) (X : Fin M → Fin N → σ)
    (hX : X = Positive.tables T (Positive.integerPick T D O ψ ar) r none) :
    (∀ i, 0 < T.law (X i)) ∧
    Positive.Component M l ζ (T.integral (prodFactors D.accept))
      (T.integral (Positive.observable D O'))
      (fun i => prodFactors D.accept (X i)) (fun i => Positive.factor D O' (X i)) := by
  let p := Positive.integerPick T D O ψ ar
  have hp : Positive.Minimizes T D O' ψ p := Positive.integer_minimizes T D O ψ ar
  exact ⟨raw_support T r hr hf p X hX,
    (transport T r hr hf (Positive.tables T p) X hX (prodFactors D.accept)
      (Positive.factor D O') (fun _ => True)
      ⟨Positive.component T D O' ψ hn hf ho p hp,fun _ _ => trivial⟩).1⟩

end CriticalCounting.Ising.Spine.RootID
