import CriticalCounting.HardCore.Forecast.Chronology
import CriticalCounting.HardCore.Forecast.ReadoutBudget

/-!
# Chronology only masks the final observable

The virtual field is defined for every union of erasures, even if the
terminal vertex is itself absent or the words are jointly illegal. The
fixed terminal dart comes from the coarse tag. For a cemetery terminal
we may use zero child angles. No survival indicator occurs inside the
activated observable.

At the end, multiplying by the selector gives exactly the physical
observable cut down by the extra unary tests. The physical observable
already vanishes on dead trajectories. This statement does not bound the
probability of a failed extra test or an ANOVA tail.

Integration notes (review). Status: exact pointwise identities on the block draws of one coarse tag (base σ fixed; virtualState depends on σ only through its tag, virtualState_tag). There is no measure, no estimate and no cost model. virtualState D is the state with set s.S \ D at the tag-fixed terminal dart; it does not test terminal membership and is none at a cemetery terminal. field D is the stAngle tuple of the actual children P.child, so the pivot and earlier-slot last-step erasures come from the child operation. field_mem (2 ≤ d) puts every coordinate in [0,2] for every Finset D, via child_good, even when the virtual parent is not Good. field_activated: for every real g, the readouts g∘field at prior x = anchors ∪ ⋃_j E_j(x_j), and at anchors ∪ erased E x I y with the x-words retained, satisfy ForecastSwap.Activated on all draws, including jointly illegal ones. This is a direct instance of union_activated, so it holds by construction. It discharges exactly the hf premise of SignedSwap.single_Q/replacement_bound and ReadoutBudget.tail_weighted (and, after unfolding Triangular.readout, of tail_of_majorant), and no other premise. field_live (PortInj, 1 ≤ d, Good root, via Chronology.reconstructed) identifies the field at the union prior with the true child-angle tuple on live draws only. physical_identity (PortInj, 2 ≤ d, Good root) gives, for every block draw, gate·angF(λc, z) = 1[all extra]·curAngle and gate·Gf(z) = 1[all extra]·readoutVal for every complex Gf. Off validity it is the identity 0 = 0. This closes SignedSwap's bullet on Activated for the union-extended virtual readout. It closes ReadoutBudget's hypothesis that the fields factor through the erasure union and are cube-valued off validity. It closes Chronology's item on agreement with the target, prospective-child erasures and union factorization. Still open: the glue to screened_recovery/tail_weighted, namely |g∘field| ≤ B from field_mem and boundedness of g on [0,2]^d, the Re/Im split, tag-measurability of erasures, prior and gate (with screens_of_holds supplying hscreen); the substantive ν-tail, i.e. (II)/hC for this union-only field under the screened product, where it is also evaluated on jointly illegal unary-passing draws and activated unions, together with the order induction (I); the raw cost of extra-test failures, since extra is arbitrary and the geometric/score screens are not instantiated; pass-mass bounds including ownStart, discards, profile/score bounds and U; LevelBudget assembly and the forecast theorem. For t ≤ 1 there is no level r and the statements are vacuous.

Contributed through the Dot helper handoff resumed-forecast-20261213/hc-virtual (sha256 9a2c6132...); rechecked here.
-/

noncomputable section

namespace CriticalCounting.ForecastLayers.Dyadic.Chronology

open Finset Fourier

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {d : ℕ} (P : PortNumbering G d) (s : HState V d) (t : ℕ)
  (σ : P.Sd s t)

/-- No membership or chronology gate on the terminal pivot. -/
def virtualState (D : Finset V) : Option (HState V d) :=
  (P.Xs s t σ t).map fun q => ⟨s.S \ D, q.1, q.2⟩

/-- All prospective children, including the true earlier-slot erasures. -/
def field (D : Finset V) (k : Fin d) : ℝ :=
  PortNumbering.stAngle G (lamC d)
    ((virtualState P s t σ D).bind fun st => P.child st k)

theorem field_mem (hd : 2 ≤ d) (D : Finset V) (k : Fin d) :
    0 ≤ field P s t σ D k ∧ field P s t σ D k ≤ 2 := by
  unfold field
  apply P.stAngle_mem hd
  intro st' h
  cases hq : virtualState P s t σ D with
  | none => rw [hq] at h; cases h
  | some st => rw [hq] at h; exact P.child_good h

variable (r : Fin (PortNumbering.padExp t))

theorem virtualState_tag {σ τ : P.Sd s t} (hd : 1 ≤ d)
    (ht : tag (positions r) σ = tag (positions r) τ) (D : Finset V) :
    virtualState P s t σ D = virtualState P s t τ D := by
  have he : P.Xs s t σ t = P.Xs s t τ t := tag_terminal P s t r hd ht
  unfold virtualState
  rw [he]

/-- Applies to angF and to each real component of the analytic observable.
The statement is pointwise on the entire product, with no selector. -/
theorem field_activated (g : (Fin d → ℝ) → ℝ) :
    ForecastSwap.Activated (fun x => g (field P s t σ (prior P s t r σ x)))
      (fun x I y => g (field P s t σ
        (anchors P s t r σ ∪ ForecastSwap.erased (erasures P s t r σ) x I y))) :=
  ForecastSwap.union_activated (erasures P s t r σ)
    (fun D => g (field P s t σ (anchors P s t r σ ∪ D)))

/-- On a successful replay the total virtual state is the true terminal state. -/
theorem virtualState_live (hinj : P.PortInj) (hd : 1 ≤ d) (hs : P.Good s)
    (x : ∀ j, NomBlocks P s t r j) {st : HState V d}
    (h : P.histOf s (P.Xs s t (draw P s t r σ x)) t = some st) :
    virtualState P s t σ (prior P s t r σ x) = some st := by
  obtain ⟨hset, hterm⟩ := reconstructed P s t r σ hinj hd hs x h
  unfold virtualState
  rw [hterm, Option.map_some, ← hset]

theorem field_live (hinj : P.PortInj) (hd : 1 ≤ d) (hs : P.Good s)
    (x : ∀ j, NomBlocks P s t r j) {st : HState V d}
    (h : P.histOf s (P.Xs s t (draw P s t r σ x)) t = some st) :
    field P s t σ (prior P s t r σ x) =
      fun k => P.childAngle G (lamC d) s t (P.Xs s t (draw P s t r σ x)) k := by
  funext k
  unfold field PortNumbering.childAngle
  rw [virtualState_live P s t σ r hinj hd hs x h, h]

variable (extra : ∀ j, NomBlocks P s t r j → Prop)

abbrev gate (x : ∀ j, NomBlocks P s t r j) : ℝ :=
  SelectorCNF.value (tests P s t r σ (fun j z => extra j z ∧ ownStart P s t r σ j z)) x

/-- The loss on live draws is precisely the extra unary rejection, not
failure of an independent repeat of the joint selector. -/
theorem physical_identity (hinj : P.PortInj) (hd : 2 ≤ d) (hs : P.Good s)
    [∀ j, DecidablePred (extra j)] (x : ∀ j, NomBlocks P s t r j) :
    let z := field P s t σ (prior P s t r σ x)
    let p := P.Xs s t (draw P s t r σ x)
    let w := gate P s t σ r extra x
    (w * angF (lamC d) z =
      if ∀ j, extra j (x j) then P.curAngle G (lamC d) s t p else 0) ∧
    ∀ Gf : (Fin d → ℂ) → ℂ, (w : ℂ) * Gf (fun k => (z k : ℂ)) =
      if ∀ j, extra j (x j) then P.readoutVal G (lamC d) s t Gf p else 0 := by
  intro z p w
  have hd' : 1 ≤ d := by omega
  have hw : w = if (∀ j, extra j (x j)) ∧ (P.histOf s p t).isSome = true
      then (1 : ℝ) else 0 := by
    classical
    change gate P s t σ r extra x = _
    unfold gate SelectorCNF.value SelectorCNF.truth
    exact if_congr (selector_with_start P s t r σ extra hinj hd' hs x) rfl rfl
  rw [hw]
  by_cases he : ∀ j, extra j (x j)
  · cases h : P.histOf s p t with
    | none =>
      simp [he, PortNumbering.curAngle, PortNumbering.stAngle, PortNumbering.readoutVal, h]
    | some st =>
      have hz : z = fun k => P.childAngle G (lamC d) s t p k :=
        field_live P s t σ r hinj hd' hs x h
      rw [hz]
      constructor
      · simp [he]
        unfold PortNumbering.curAngle PortNumbering.childAngle
        rw [h]
        simp only [PortNumbering.stAngle, Option.bind_some]
        exact (P.gibbs (lamC_pos hd).le (P.histOf_card hs p t h).1).symm
      · intro Gf
        simp [he, PortNumbering.readoutVal, h]
  · simp [he]

end CriticalCounting.ForecastLayers.Dyadic.Chronology
