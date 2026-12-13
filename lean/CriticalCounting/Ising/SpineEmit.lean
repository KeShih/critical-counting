import CriticalCounting.Ising.SpinePhysical
import CriticalCounting.Ising.SpineSignedRow

/-!
# Exact station emission on the support of the joint graph chain

The entry is a separate constant, not a launch position. At nonreturn positions
the mark already contains the before-slot counter, even for repeated labels.
No running sum must be computed by the station reader. The packed physical
site emits exactly the strict ancestor stamp proved correct by SpineStation.

Integration notes (review). Scope (review 2026-12-13). SpineEmit proves exact root-component site emission on the support of the unsigned denominator integrand: Physical.chain.law u ≠ 0 and the Lift.gates product over Raw.checks U x rank ∅ ∅ ≠ 0. There, the root batch counts sum to arity s, and Station.sites p c s 0 (ports) (counts) equals `localSites`. In `localSites` each nonreturn slot reads only its own symbol: the letter's tag (the fallback x is never used on support), the before-slot index stored in its mark (forced by Moves.kernel) and its batch count. `launches_exact` transfers Station.launches to these sites under Unmasked and counts = batches F. `packet_exact` is `supported` followed by rfl against SignedRow.packet. Descendant records are still the globally recursive `below`, and the stamp is Station.stamp. The link to Station.program/treeRows (SignedRow.packet_eq) and the signed-support variant via FiniteTape.signedChecks_eq are not stated. This partly closes the SpineStation item 'Site fields computed by a chain slot from its own register', for the root component only. The review of this module was joint with SpineMicro.lean; see the open items listed there.

Contributed through the Dot helper handoff resumed-forecast-20261213/ising-spine-micro (sha256 ffaf3090...; trailing #check/#print lines removed); rechecked here.
-/
noncomputable section
open Finset
open CriticalCounting.Integration.Tapes
set_option linter.unusedSectionVars false

namespace CriticalCounting.Ising.Spine.Emit

open AncestorMask Proposal Batch Retain Moves PathMarks Station PortEvents

variable {V : Type*} {m B n : ℕ}

def index : State m B → ℕ
  | none => 0
  | some (i,_) => i.val

def site (p c : ℕ) (s : PlaneShape) (v : V) (u : Mark m B) : Site V :=
  ⟨p,c,s,v,index u.1,u.2.1.val⟩

theorem advance_live (u : Mark m B) (hu : advance u ≠ none) :
    u.1 ≠ none ∧ index (advance u) = index u.1 + u.2.1.val := by
  rcases u with ⟨(_ | ⟨i,h⟩),r,b⟩
  · exact (hu rfl).elim
  · rw [advance, encode] at hu ⊢
    by_cases hi : i.val + r.val ≤ m
    · rw [dif_pos hi] at hu ⊢
      by_cases hh : h.val + (if b then 1 else 0) ≤ B
      · rw [dif_pos hh]
        exact ⟨by simp, rfl⟩
      · rw [dif_neg hh] at hu
        exact (hu rfl).elim
    · rw [dif_neg hi] at hu
      exact (hu rfl).elim

theorem terminal_live (q : State m B) (hq : terminal q ≠ 0) :
    q ≠ none ∧ index q = m := by
  rcases q with _ | ⟨i,h⟩
  · exact (hq rfl).elim
  · refine ⟨by simp, ?_⟩
    by_contra hne
    change i.val ≠ m at hne
    simp [terminal, doneCount, hne] at hq

theorem sites_exact (p c : ℕ) (s : PlaneShape) (z : V → ℕ → ℝ)
    (y : Fin (n+1) → V) (q : State m B) (a : Fin (n+1) → Mark m B)
    (hw : PathMarks.weight z y q a ≠ 0) (he : terminal (a (Fin.last n)).1 ≠ 0) :
    q ≠ none ∧ index q + (counts a).sum = m ∧
    sites p c s (index q) (labels y) (counts a) =
      List.ofFn (fun j : Fin n => site p c s (y j.castSucc) (a j.castSucc)) := by
  induction n generalizing q with
  | zero =>
    have hid : a 0 = idle q := by
      by_contra hne
      simp [PathMarks.weight, tick, before, hne] at hw
    have hp : terminal q ≠ 0 := by simpa [hid, idle] using he
    obtain ⟨hq, hf⟩ := terminal_live q hp
    exact ⟨hq, by simp [counts, hf], by simp [labels, counts, sites]⟩
  | succ n ih =>
    have hx : ∃ (u : Mark m B) (as : Fin (n+1) → Mark m B), a = join u as :=
      ⟨a 0, Fin.tail a, (Fin.cons_self_tail a).symm⟩
    obtain ⟨u, a, rfl⟩ := hx
    rw [weight_succ] at hw
    have h0 := left_ne_zero_of_mul hw
    have hp : u.1 = q := by
      by_contra hne
      simp [kernel, hne] at h0
    have he' : terminal (a (Fin.last n)).1 ≠ 0 := by
      simpa only [← Fin.succ_last, join, Fin.cons_succ] using he
    obtain ⟨ha, ht, hs⟩ := ih (fun i => y i.succ) (advance u) a
      (right_ne_zero_of_mul hw) he'
    obtain ⟨hu, hi⟩ := advance_live u ha
    refine ⟨hp ▸ hu, ?_, ?_⟩
    · rw [counts_succ, List.sum_cons, ← add_assoc, ← hp, ← hi, ht]
    · rw [labels_succ, counts_succ, sites, ← hp, ← hi, hs, List.ofFn_succ]
      simp only [join, Fin.castSucc_zero, Fin.castSucc_succ, Fin.cons_zero, Fin.cons_succ, site]

section Graph
set_option Elab.async false
open WeightedMultigraph

variable {E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {Δ : ℕ} (G : WeightedMultigraph V E) (pf ps : E → Fin Δ)
  (U : Finset (V × Fin Δ)) (x : V × Fin Δ) (rank : XDart V E Δ → ℕ)
  (hΔ : 2 ≤ Δ) (hinj : Function.Injective (G.endPort pf ps))

local notation "X" => G.expand Δ pf ps
local notation "A" => Polymer.ordered G pf ps rank
local notation "Letter" => Option (XDart V E Δ)

/-- The fallback vertex makes the function total; the supported evaluation never
uses it. No neighboring state or past tape is read. -/
def readSite (p c : ℕ) (s : PlaneShape) (u : Lift.Symbol Letter (arity s) B) :
    Site (V × Fin Δ) :=
  site p c s ((Physical.tag G pf ps u.1).getD x) u.2

/-- Reading N-1 live stations only. The entry uses Station.entry separately. -/
def localSites (p c : ℕ) (s : PlaneShape)
    (u : Fin (n+1) → Lift.Symbol Letter (arity s) B) : List (Site (V × Fin Δ)) :=
  List.ofFn fun j : Fin n => readSite G pf ps x p c s (u j.castSucc)

variable (s : PlaneShape) (b : PlaneShape → (V × Fin Δ) → ℝ)
  (S : (V × Fin Δ) → ℝ) (hv : ∀ v, Batch.Valid (table b s v) (S v))


theorem supported (u : Fin (n+1) → Lift.Symbol (Option (XDart V E Δ)) (arity s) B)
  (hw : (Physical.chain G pf ps U x hΔ hinj s B b S hv n).law u ≠ 0)
  (ha : prodFactors (fun i => (Lift.gates
    (Raw.checks G pf ps U x rank ∅ ∅ hΔ n) (arity s) B i).toFactor) u ≠ 0)
    (p c : ℕ) :
    (counts (Lift.marks u)).sum = arity s ∧
    sites p c s 0 (Physical.ports G pf ps (Lift.letters u)) (counts (Lift.marks u)) =
      localSites G pf ps x p c s u := by
  let q := Lift.letters u
  let a := Lift.marks u
  have hgate := ha
  change prodFactors (fun i => (Lift.gates
    (Raw.checks G pf ps U x rank ∅ ∅ hΔ n) (arity s) B i).toFactor) (Lift.zip q a) ≠ 0 at hgate
  rw [Lift.gates_zip] at hgate
  obtain ⟨y, hy, he⟩ := Physical.clean G pf ps U x rank hΔ n q
    (right_ne_zero_of_mul hgate)
  have hraw := hw
  change (Lift.chain (Raw.tape G pf ps U x hΔ hinj n) (Physical.tag G pf ps)
    (table b s) S hv (arity s) B).law (Lift.zip q a) ≠ 0 at hraw
  rw [Lift.law_zip (Raw.tape G pf ps U x hΔ hinj n) (Physical.tag G pf ps)
    (table b s) S hv rfl q a y hy] at hraw
  obtain ⟨_, ht, hs⟩ := sites_exact p c s (table b s) y (encode (arity s) B 0 0) a
    (right_ne_zero_of_mul hraw) (left_ne_zero_of_mul hgate)
  have hi : index (encode (arity s) B 0 0) = 0 := by simp [index, encode]
  rw [hi, Nat.zero_add] at ht
  rw [hi, he] at hs
  refine ⟨ht, hs.trans ?_⟩
  unfold localSites
  apply congrArg (List.ofFn (n := n))
  funext j
  change site p c s (y j.castSucc) (a j.castSucc) =
    site p c s ((Physical.tag G pf ps (q j.castSucc)).getD x) (a j.castSucc)
  rw [hy]
  rfl

theorem launches_exact (u : Fin (n+1) → Lift.Symbol (Option (XDart V E Δ)) (arity s) B)
  (hw : (Physical.chain G pf ps U x hΔ hinj s B b S hv n).law u ≠ 0)
  (ha : prodFactors (fun i => (Lift.gates
    (Raw.checks G pf ps U x rank ∅ ∅ hΔ n) (arity s) B i).toFactor) u ≠ 0)
    (p c : ℕ) (F : CycleForest (XEdge V E Δ))
    (hF : Unmasked A X U (Physical.ports G pf ps (Lift.letters u)) F)
    (hr : counts (Lift.marks u) = batches F) (j : ℕ) (w : V × Fin Δ) :
    Offers (localSites G pf ps x p c s u) j w ↔
      (starts (Physical.ports G pf ps (Lift.letters u)) F)[j]? = some w := by
  rw [← (supported G pf ps U x rank hΔ hinj s b S hv u hw ha p c).2, hr]
  simpa only [Nat.zero_add] using launches hF p c s 0 j w

theorem packet_exact (u : Fin (n+1) → Lift.Symbol (Option (XDart V E Δ)) (arity s) B)
  (hw : (Physical.chain G pf ps U x hΔ hinj s B b S hv n).law u ≠ 0)
  (ha : prodFactors (fun i => (Lift.gates
    (Raw.checks G pf ps U x rank ∅ ∅ hΔ n) (arity s) B i).toFactor) u ≠ 0)
    (F : CycleForest (XEdge V E Δ))
    (hr : counts (Lift.marks u) = batches F) :
    entry x 0 s :: (localSites G pf ps x 0 1 s u ++
      below A 1 (Physical.ports G pf ps (Lift.letters u)) F) =
    SignedRow.packet A s x (Physical.ports G pf ps (Lift.letters u)) F := by
  rw [← (supported G pf ps U x rank hΔ hinj s b S hv u hw ha 0 1).2, hr]
  rfl

end Graph

end CriticalCounting.Ising.Spine.Emit
