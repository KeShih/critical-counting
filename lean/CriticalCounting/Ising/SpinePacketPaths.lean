import CriticalCounting.Ising.SpinePoolMachine
import CriticalCounting.Ising.SpinePathStore
import CriticalCounting.Ising.SpinePacketGram

/-!
# From stored child records and a single scaled column to literal root paths

No analytic representative array or picker is an input. The proof
compares the stored root at its actual IDs, including every empirical
zero, to the reference tables computed with a minimizing picker.

Integration notes (review). Scope (review 2026-12-13). This module instantiates SpinePacketGram.transported over all lengths. For each n, `one n` = outputs with T := machine (rational κ, equal to Micro.physical … hv 0 over PathPay.pool w by machine_eq), I := acceptedInput (SpinePoolMachine), r := graphReader over cleanBuf q s buf, hr := all_signs, code := Code₀, d := Init and u := rootAt n (arity s). `tests_eq` identifies the measured tests with totalTests (B := B) … q s (cleanBuf q s buf). `one_correct` uses front_one and rootAt.val = 0. `directStore` = List.ofFn (rowAt k) is journal of `paths` by rfl (direct_eq), so viewStore s directStore = paths (lookup). `storedPaths_correct`: for every exterior O there is a family of pickers g k (k : Fin N) that Minimize (Prior k (PathPay.pool w), totalTests, O, ψ), and viewStore s directStore k = Positive.tables … (g k) (rootAt k (arity s)) none. The picker is a witness (Packed.padded), not an input. The premises are hb, hv, w, q, buf, e, and ψ, psi with ψ·p = psi and 0 < p; no accuracy of ψ is assumed. The generality in O is definitional: Minimizes reads neither π nor outside, and no congruence lemma is stated. Closed: SpinePacketGram's major finding (the k-family instantiation of the compiled archive with a computably defined forest and acceptance Input, hr wired). Also closed: SpinePathStore's missing link to direct_graph. In substance, this module also closes SpineInstalled open item (1). Draw receives the child sheets C, so draw τ s C x := directStore … (weights C) q (packets C) e (ψ τ x) (psi τ x) hp hψ matches Chosen term for term (N := NP, O := (Route.start x).row x) with no recursion. Still open: (1) that Draw instance and the Chosen corollary are not stated. (2) The integer column with accuracy (psi := SpineGraphColumn.mask, scale 2^p, hψ := mask_eq; ψ := numeric) is not composed here. (3) SpinePoolMachine (machine_eq, acceptedInput, common_pos) is under separate review. (4) Plan.root and the stored_query corollary remain. 'Executable', 'strict', 'no recursive tree' and the cell count N·M·N·(arity s+1) describe definitions and list sizes; the count excludes the archive. 'Handles arbitrary dead child rows' is not a theorem here. This project has no cost model. Review finding (major): The module proves a per-row statement with w, buf, ψ and psi free. SpineInstalled's Chosen quantifies over one draw : Draw. The instance draw τ s C x := directStore … (weights C) q (packets C) e (ψ τ x) (psi τ x) hp hψ is not stated, and neither is the derivation of Chosen from storedPaths_correct (N := NP, O := (Route.start x).row x). The match is term for term, and Draw takes the child sheets C as an argument, so no recursion is needed. Still, Installed open item (1) and README row 252 stay formally open until the corollary is stated.

Contributed through the Dot helper handoff resumed-forecast-20261213/ising-spine-packet-paths (sha256 b29d0d3a...; 12 #print lines removed); rechecked here.
-/
open Finset
open CriticalCounting.Integration
open CriticalCounting.Integration.Tapes
set_option linter.unusedSectionVars false
namespace CriticalCounting.Ising.Spine.PacketQ.Direct

open Proposal Retain PortEvents Denominators

local instance localSymbolEq (V E : Type) [DecidableEq V] [DecidableEq E] (a m t : ℕ) :
    DecidableEq (Lift.Symbol (Option (XDart V E a)) m t) := Micro.symbolEq V E a m t

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {Δ N M : ℕ} [NeZero M] (G : WeightedMultigraph V E) (pf ps : E → Fin Δ)
  (U : Finset (V × Fin Δ)) (x : V × Fin Δ) (rank : XDart V E Δ → ℕ)
  (hΔ : 2 ≤ Δ) (hinj : Function.Injective (G.endPort pf ps))
  (s : PlaneShape) (B : ℕ)
  (b : PlaneShape → V × Fin Δ → ℚ) (z : PlaneShape → V × Fin Δ → ℝ)
  (hb : ∀ a v, (b a v : ℝ) = z a v)
  (S : V × Fin Δ → ℝ) (hv : ∀ v, Batch.Valid (table z s v) (S v))
  (w : Fin (arity s) → V × Fin Δ → Fin N → Fin M → ℕ)
  (q : E → ℚ) (buf : Fin (arity s) → V × Fin Δ → (Fin N × Fin M) → Data (V × Fin Δ))
  (e : Option (XDart V E Δ) ≃ Fin (FiniteTape.width V E Δ + 1))
  (ψ : Finset (V × Fin Δ) → ℝ) (psi : Finset (V × Fin Δ) → ℤ)
  {p : ℕ} (hp : 0 < p) (hψ : ∀ H, ψ H * (p : ℝ) = (psi H : ℝ))

local notation "Letter" => Lift.Symbol (Option (XDart V E Δ)) (arity s) B
local notation "Id" => Fin N × Fin M
local notation "Cell" => Letter × Option (Id)
local notation "Pool₀" => PathPay.pool w
local notation "Accept" => accepts G pf ps U x rank hΔ s B N M
local notation "Reader" => graphReader (B := B) G pf ps x q s (cleanBuf q s buf)
local notation "Prior" => Micro.physical G pf ps U x hΔ hinj s B z S hv 0
local notation "Gates" => totalTests (B := B) G pf ps U x rank hΔ q s (cleanBuf q s buf)
local notation "Code₀" => Micro.Rational.cellCode (Physical.Rational.labelled e (arity s) B)
  (finProdFinEquiv : (Fin N × Fin M) ≃ Fin (N*M))
local notation "Int₀" => acceptedInput G pf ps U x rank hΔ hinj s B b z hb S hv w Pool₀ (fun _ _ _ => rfl)

theorem nn (n : ℕ) (i : Fin ((n+1)*(n+1)+1+1)) (a : Fin ((n+1)*(arity s+1)) → Cell) :
    0 ≤ (Accept n i).toFactor.φ a := by
  rw [accepts_eq]
  exact Bundle.lift_nonneg (arity s) (Fin N × Fin M) _
    (Physical.gates_nonneg G pf ps U x rank hΔ s B n) i a

local notation "NN" => nn (N := N) (M := M) G pf ps U x rank hΔ s B

private theorem compile_eq {A σ : Type} [DecidableEq A] {r k : ℕ}
    (read : Fin r → σ → Bundle.Packet A)
    {f g : Fin k → PairFactor r σ} (he : f = g)
    (hf : ∀ i a, 0 ≤ (f i).toFactor.φ a) (hg : ∀ i a, 0 ≤ (g i).toFactor.φ a) :
    Bundle.compile read f hf = Bundle.compile read g hg := by
  subst g
  rfl

theorem tests_eq (n : ℕ) : measured (Reader n) (Accept n) (NN n) = Gates n := by
  rw [measured_eq]
  have he : Accept n = fun i => Bundle.liftMain (arity s) (Fin N × Fin M)
      (Lift.gates (Raw.checks G pf ps U x rank ∅ ∅ hΔ n) (arity s) B i) :=
    funext (accepts_eq (N := N) (M := M) G pf ps U x rank hΔ s B n)
  exact compile_eq (readBound (Reader n)) he (NN n)
    (Bundle.lift_nonneg (arity s) (Fin N × Fin M) _
      (Physical.gates_nonneg G pf ps U x rank hΔ s B n))

local notation "DenPos" => common_pos s b z hb S hv w
local notation "FPpos" => factorDen_pos Δ (by positivity : 0 < (2:ℕ)^B)
local notation "SigPos" => scale_pos q (s.nodes+1)
local notation "Init" => ((none, (none, 0, false)), none)
local notation "SignClear" => all_signs G pf ps q s buf x

def one (n : ℕ) : Fin M → Fin ((n+1)*(arity s+1)) → Cell :=
  outputs (Reader n) (Int₀ n) SignClear Code₀ Init (NN n) DenPos FPpos SigPos
    ψ psi hp hψ M (rootAt n (arity s))

local notation "One" => one G pf ps U x rank hΔ hinj s B b z hb S hv w q buf e ψ psi hp hψ
variable {W : Type} [Fintype W] (O : Positive.Exterior W (V × Fin Δ))

theorem one_correct (n : ℕ) :
    ∃ g : Positive.Picker (Prior n Pool₀) M, Positive.Minimizes (Prior n Pool₀) (Gates n) O ψ g ∧
      One n = Positive.tables (Prior n Pool₀) g (rootAt n (arity s)) none :=
  transported (Reader n) (Int₀ n) SignClear Code₀ Init (NN n) DenPos FPpos SigPos
    ψ psi hp hψ O (rootAt n (arity s)) rfl (Prior n Pool₀)
    (machine_eq G pf ps U x hΔ hinj s B b z hb S hv w Pool₀ (fun _ _ _ => rfl) n)
    (front_one (B := B) G pf ps U x hΔ hinj s z S hv Pool₀ n)
    (Gates n) (tests_eq G pf ps U x rank hΔ s B q buf n)

def paths : Paths V E (Fin N × Fin M) Δ B N M s :=
  fun k => One k.val

local notation "Emp" => paths G pf ps U x rank hΔ hinj s B b z hb S hv w q buf e ψ psi hp hψ

/-- This supplies the three archive premises of direct_graph together.
No relabelling of the empirical output occurs. -/
theorem paths_correct :
    ∃ g : (k : Fin N) → Positive.Picker (Prior k.val Pool₀) M,
      (∀ k, Positive.Minimizes (Prior k.val Pool₀) (Gates k.val) O ψ (g k)) ∧
      (∀ k, Emp k = Positive.tables (Prior k.val Pool₀) (g k) (rootAt k.val (arity s)) none) := by
  have h := fun k : Fin N =>
    one_correct G pf ps U x rank hΔ hinj s B b z hb S hv w q buf e ψ psi hp hψ O k.val
  choose g hg using h
  exact ⟨g,fun k => (hg k).1,fun k => (hg k).2⟩


/-- One strict first-order list of M root words for a fixed length. -/
@[noinline] def rowAt (n : ℕ) : List (List (Cell)) :=
  record (Reader n) (Int₀ n) SignClear Code₀ Init (NN n) DenPos FPpos SigPos
    ψ psi hp hψ M (rootAt n (arity s))

local notation "RowAt" => rowAt G pf ps U x rank hΔ hinj s B b z hb S hv w q buf e ψ psi hp hψ

/-- Build all the length rows in advance. This first-order list is the
data handed to the costed reader; there is no archive closure in it. -/
@[noinline] def directStore : PathStore V E Δ B N M s :=
  List.ofFn fun k : Fin N => RowAt k.val

local notation "Journal" => directStore G pf ps U x rank hΔ hinj s B b z hb S hv w q buf e ψ psi hp hψ

theorem direct_eq : Journal = journal Emp := rfl

theorem storedPaths_eq : viewStore s Journal = Emp := by
  rw [direct_eq, lookup]

theorem storedPaths_count :
    count Journal ≤ N * (M * (N*(arity s+1))) := by
  rw [direct_eq]
  exact count_bound _

theorem storedPaths_correct :
    ∃ g : (k : Fin N) → Positive.Picker (Prior k.val Pool₀) M,
      (∀ k, Positive.Minimizes (Prior k.val Pool₀) (Gates k.val) O ψ (g k)) ∧
      (∀ k, viewStore s Journal k =
        Positive.tables (Prior k.val Pool₀) (g k) (rootAt k.val (arity s)) none) := by
  rw [storedPaths_eq]
  exact paths_correct G pf ps U x rank hΔ hinj s B b z hb S hv w q buf e ψ psi hp hψ O

end CriticalCounting.Ising.Spine.PacketQ.Direct
