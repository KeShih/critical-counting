import CriticalCounting.Ising.SpineInner
import CriticalCounting.Ising.SpinePostorder
import CriticalCounting.Ising.SpineEmit

/-!
# The actual uncompressed signed parent stage

Each parent state is a main word with its allocated batches and paid counter.
Its probability uses only the unsigned gate, pooled over every length, never
the external obstacle or a signed test. The gate reads the root ratio and
inherited obstacle. Child profiles read precisely the strict-prefix update.

Integration notes (review). Scope (review 2026-12-13). This module instantiates Post.Stage from the graph, for exact child profiles only. Stack.parent at shape s has states World = (length < NP, lifted main word with batch marks). Its kernel is the unsigned Physical.chain × Lift.gates density divided once by Σ_n rowIntegral (zero on rows with z s v = 0, and independent of the obstacle). Its gate is ∏ Raw.signed · avoid(D, {x} ∪ labels). Launch/prior are the j-th scheduled occurrence and its strict-prefix obstacle. actual (orientation, injective rank, 0 < ξ, Down, Capped, |t| ≤ 1/dR, hv at shape s) proves atEntry Y Kids x D = Inner.target … s x D entrywise, dead rows included, with Kids j = Inner.target at topAt s j. full_target gives Post.full e Y Kids = Post.value e (target s) for every Frame e, including pushed frames. At a point frame with empty block this is Retain.mean (Inner.target_root). Closed items: the walk/response congruence recorded in SpineInner (exact_slice), the instantiation of Stage, and the identification of full with mean. The one-level identity value u (target t) = full u Y_t Kids_t needed for a shape recursion (SpinePostorder review) is now available for exact profiles. Not closed: (a) the hybrid-moment side of the law-side identity, i.e. Bundle.momentAt (Micro.physical, pool P/pick, treeValue with exterior O) = Σ_z O.π·O.outside·atEntry Y g x (O.blocked) for pool-induced profiles g. The remark that payoff/active are 'shared with the compressed endpoint' refers to an endpoint that does not exist yet. (b) any Post.postorder/cascade instance, child Hybrids, parent Swaps, shape induction or padding to uniform R. The Pool.Hybrid premise of SpineLayer.canonical_query / SpineAnalytic.canonical_analytic is therefore still unconstructed and still satisfiable by R = 0, est = mean. (c) an explicit link to SignedRow.pooled_mean/suffix: the readout here is the batch walk of Inner.response over Physical.chain. Also, target is the order-0 observation without (−1)^{nodes s}. The orientation hypothesis is dischargeable from hinj and hr by Polymer.admissible, and a shape recursion needs hv at every subshape. 'Operational exterior calculation' (push_avoid with this parent) is an exact transfer identity, not a cost statement; this project has no cost model.

Contributed through the Dot helper handoff resumed-forecast-20261213/ising-spine-stack (sha256 cea71fd7...); rechecked here.
-/
noncomputable section
open Finset
open CriticalCounting.Integration.Tapes
set_option linter.unusedSectionVars false
namespace CriticalCounting.Ising.Spine.Stack
open AncestorMask WeightedMultigraph Device Retain Moves Siblings Bundle
open Post Proposal PortEvents WalkNorm PathMarks _root_.CriticalCounting.Ising.Spine.Inner

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

theorem schedule_union (D A : Finset V) (vs : List V) (rs : List ℕ) :
    schedule (D ∪ A) vs rs =
      (schedule A vs rs).map fun u => (u.1, D ∪ u.2) := by
  induction vs generalizing A rs with
  | nil => simp [schedule]
  | cons v vs ih =>
    cases rs with
    | nil => simp [schedule]
    | cons r rs =>
      rw [schedule, schedule, List.map_append, List.map_replicate,
        ← union_insert, ih]

def event (x : V) (vs : List V) (rs : List ℕ) (j : ℕ) : V × Finset V :=
  ((schedule {x} vs rs)[j]?).getD (x,∅)

theorem event_list (x : V) (D : Finset V) (vs : List V) (rs : List ℕ) (m : ℕ)
    (hl : rs.length = vs.length) (hs : rs.sum = m) :
    schedule (insert x D) vs rs =
      List.ofFn (fun j : Fin m => ((event x vs rs j.val).1,D ∪ (event x vs rs j.val).2)) := by
  have he : insert x D = D ∪ {x} := by simp
  have hn := (schedule_len {x} vs rs hl.symm).trans hs
  rw [he, schedule_union]
  apply List.ext_getElem
  · rw [List.length_map, List.length_ofFn, hn]
  · intro j hj hk
    rw [List.getElem_map, List.getElem_ofFn]
    have h : j < (schedule {x} vs rs).length := by simpa using hj
    simp [event, List.getElem?_eq_getElem h]

variable {Δ : ℕ} (G : WeightedMultigraph V E) (pf ps : E → Fin Δ)
  (U : Finset (V × Fin Δ)) (x : V × Fin Δ) (rank : XDart V E Δ → ℕ)
  (hΔ : 2 ≤ Δ) (hinj : Function.Injective (G.endPort pf ps))
  (ht : ∀ e, |G.t e| ≤ 1 / dR Δ) (s : PlaneShape) (B : ℕ)
  (z : PlaneShape → (V × Fin Δ) → ℝ)
  (S : (V × Fin Δ) → ℝ) (hv : ∀ v, Batch.Valid (table z s v) (S v))
  {n : ℕ} {ξ : ℝ}

local notation "X" => G.expand Δ pf ps
local notation "A" => Polymer.ordered G pf ps rank
local notation "Law" => capLaw A z wEnv ξ B
local notation "Port" => V × Fin Δ
local notation "NP" => Fintype.card (V × Fin Δ)
local notation "Sym" => Lift.Symbol (Option (XDart V E Δ)) (arity s) B
local notation "Main" => Physical.chain G pf ps U x hΔ hinj s B z S hv n
local notation "Accept" => Lift.gates (Raw.checks G pf ps U x rank ∅ ∅ hΔ n) (arity s) B
local notation "Q" => rowIntegral G pf ps U x rank hΔ hinj s B z

abbrev World (V E : Type) [Fintype V] (Δ : ℕ) (s : PlaneShape) (B : ℕ) :=
  Σ i : Fin (Fintype.card (V × Fin Δ)),
    Fin (i.val+1) → Lift.Symbol (Option (XDart V E Δ)) (arity s) B

def density (q : Fin (n+1) → Sym) : ℝ :=
  (Main).law q * prodFactors (fun i => (Accept i).toFactor) q

theorem density_nn (q : Fin (n+1) → Sym) :
    0 ≤ density G pf ps U x rank hΔ hinj s B z S hv q :=
  mul_nonneg ((Main).law_nonneg _) (prod_nonneg fun i _ =>
    Physical.gates_nonneg G pf ps U x rank hΔ s B n i q)

theorem density_total :
    (∑ k : World V E Δ s B, density G pf ps U x rank hΔ hinj s B z S hv k.2) =
      ∑ i : Fin NP, Q i.val := by
  rw [Fintype.sum_sigma]
  exact sum_congr rfl fun i _ => Physical.denominator G pf ps U x rank hΔ hinj s B z S hv i.val

def locations (q : Fin (n+1) → Sym) (j : Fin (arity s)) :=
  event x (Physical.ports G pf ps (Lift.letters q)) (counts (Lift.marks q)) j.val

def rootGate (q : Fin (n+1) → Sym) (D : Finset Port) : ℝ :=
  (∏ i, Raw.signed G pf ps (Lift.letters q i)) *
    avoid D (insert x (Physical.ports G pf ps (Lift.letters q)).toFinset)

/-- A single entry of an arbitrary fixed-arity conditional stage. -/
def atEntry {J K : Type} [Fintype J] [Fintype K]
    (Y : Stage V J K) (f : J → Profile V) (x : V) (D : Finset V) : ℝ :=
  ∑ k, Y.prob x k * (Y.gate x k D *
    ∏ i, f i (Y.launch x k i) (D ∪ Y.prior x k i))

theorem full_value {J K Z : Type} [Fintype J] [Fintype K] [Fintype Z]
    (e : Frame V Z) (Y : Stage V J K) (f : J → Profile V) :
    full e Y f = value e (atEntry Y f) := by
  rw [full, value, Fintype.sum_prod_type]
  refine sum_congr rfl fun v _ => ?_
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => ?_
  rw [atEntry, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  unfold Post.path Post.base Post.edge Post.reach Post.bag
  dsimp only
  ring

/-- The entry x is selected by the parent, not by restricting this row
to an obstacle. Even a positive row may contain zero-integral lengths. -/
def parent : Stage Port (Fin (arity s)) (World V E Δ s B) where
  prob v k := if z s v = 0 then 0 else
    density G pf ps U v rank hΔ hinj s B z S hv k.2 /
      ∑ i : Fin NP, rowIntegral G pf ps U v rank hΔ hinj s B z i.val
  nn v k := by
    split
    · exact le_rfl
    · exact div_nonneg (density_nn G pf ps U v rank hΔ hinj s B z S hv k.2)
        (sum_nonneg fun i _ => rowIntegral_nonneg G pf ps U v rank hΔ hinj s B i.val hv)
  sub v := by
    by_cases h : z s v = 0
    · simp [h]
    simp only [if_neg h, ← sum_div, density_total]
    by_cases hz : (∑ i : Fin NP, rowIntegral G pf ps U v rank hΔ hinj s B z i.val) = 0
    · simp [hz]
    · rw [div_self hz]
  gate v k := rootGate G pf ps v s B k.2
  bounded v k D := by
    rw [rootGate, abs_mul, abs_prod]
    exact mul_le_one₀ (prod_le_one (fun _ _ => abs_nonneg _)
      (fun _ _ => Raw.signed_bound G pf ps hΔ ht _)) (abs_nonneg _) (abs_avoid_le _ _)
  launch v k j := (locations G pf ps v s B k.2 j).1
  prior v k j := (locations G pf ps v s B k.2 j).2

local notation "Y" => parent G pf ps U rank hΔ hinj ht s B z S hv
local notation "fLoc" => locations G pf ps x s B
local notation "Den" => density G pf ps U x rank hΔ hinj s B z S hv

def payoff (f : Fin (arity s) → Profile Port) (D : Finset Port)
    (q : Fin (n+1) → Sym) : ℝ :=
  rootGate G pf ps x s B q D *
    ∏ j, f j (fLoc q j).1 (D ∪ (fLoc q j).2)

theorem dead (hx : z s x = 0) (f : Fin (arity s) → Profile Port) (D : Finset Port) :
    atEntry Y f x D = 0 := by
  simp [atEntry, parent, hx]

theorem active (hx : 0 < z s x) (f : Fin (arity s) → Profile Port) (D : Finset Port) :
    atEntry Y f x D =
      (∑ i : Fin NP, ∑ q : Fin (i.val+1) → Sym,
         Den q * payoff G pf ps x s B f D q) / ∑ i : Fin NP, Q i.val := by
  rw [atEntry, Fintype.sum_sigma, sum_div]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_div]
  refine sum_congr rfl fun q _ => ?_
  simp only [parent, if_neg hx.ne', payoff, div_mul_eq_mul_div]

local notation "Kids" => fun j : Fin (arity s) =>
  target X A U Law z wEnv (topAt s (Fin.val j))
local notation "Labels" => Physical.ports G pf ps
local notation "Response" => response X A U Law z wEnv s x

theorem accepted (q : Fin (n+1) → Sym) (hq : Den q ≠ 0) :
    (counts (Lift.marks q)).length = (Labels (Lift.letters q)).length ∧
    (counts (Lift.marks q)).sum = arity s := by
  obtain ⟨hw,ha⟩ := mul_ne_zero_iff.mp hq
  refine ⟨?_, (Emit.supported G pf ps U x rank hΔ hinj s z S hv q hw ha 0 1).1⟩
  have he : q = Lift.zip (Lift.letters q) (Lift.marks q) := rfl
  rw [he, Lift.gates_zip] at ha
  obtain ⟨y,_,hy⟩ := Physical.clean G pf ps U x rank hΔ n _ (right_ne_zero_of_mul ha)
  rw [← hy, labels, counts, List.length_ofFn, List.length_ofFn]

theorem exact_local (D : Finset Port) (q : Fin (n+1) → Sym) (hq : Den q ≠ 0) :
    payoff G pf ps x s B Kids D q =
      (∏ i, Raw.signed G pf ps (Lift.letters q i)) *
        Response D (Labels (Lift.letters q)) (counts (Lift.marks q)) := by
  obtain ⟨hl,hs⟩ := accepted G pf ps U x rank hΔ hinj s B z S hv q hq
  rw [response_eq _ _ _ _ _ _ _ _ _ _ _ hl hs,
    event_list x D _ _ _ hl hs, combine_ofFn, payoff, rootGate, mul_assoc]
  rfl

def swept (D : Finset Port) (vs : List Port) : ℝ :=
  walk (arity s) B (table z s) vs (Batch.encode (arity s) B 0 0) (Response D vs)

include ht in
theorem exact_slice (D : Finset Port) (n : ℕ) :
    (∑ q : Fin (n+1) → Sym, Den q * payoff G pf ps x s B Kids D q) =
      SignedRow.signedIntegral G pf ps U x rank hΔ hinj
        (swept (ξ := ξ) G pf ps U x rank s B z D) n := by
  let fs := FiniteTape.signedChecks G pf ps U x rank ∅ ∅ hΔ ht n
  calc
    _ = Lift.joint (Raw.tape G pf ps U x hΔ hinj n) (Physical.tag G pf ps)
        (table z s) S hv fs (arity s) B (fun a => Response D (Labels a)) := by
      rw [Lift.joint, MarkovForest.integral]
      refine sum_congr rfl fun q _ => ?_
      dsimp only [fs]
      rw [Physical.gates_split, ← mul_assoc, ← mul_assoc]
      change Den q * _ = (Den q * ∏ i, Raw.signed G pf ps (Lift.letters q i)) *
          Response D (Labels (Lift.letters q)) (counts (Lift.marks q))
      by_cases hq : Den q = 0
      · rw [hq, zero_mul, zero_mul, zero_mul]
      · rw [exact_local (ξ := ξ) G pf ps U x rank hΔ hinj s B z S hv D q hq, mul_assoc]
    _ = _ := by
      rw [Lift.joint_eq (Raw.tape G pf ps U x hΔ hinj n) (Physical.tag G pf ps) (table z s) S hv
        fs rfl (Physical.ports G pf ps) (Physical.clean_signed G pf ps U x rank hΔ ht n),
        SignedRow.signedIntegral]
      apply congrArg (Raw.tape G pf ps U x hΔ hinj n).integral
      funext q
      unfold fs
      rw [FiniteTape.signedChecks_eq, mul_assoc]
      rfl

/-- Entrywise equality, including dropped rows. There is a single shared
denominator across lengths and no inverse child mass in the formula. -/
theorem actual (ho : (X).IsOrientation A) (hr : Function.Injective rank) (hξ : 0 < ξ)
    (hd : Down X A U Law z) (hL : Capped Law ξ wEnv) (D : Finset Port) :
    atEntry Y Kids x D = target X A U Law z wEnv s x D := by
  rcases (hd s x).1.eq_or_lt with hx | hx
  · rw [dead G pf ps U x rank hΔ hinj ht s B z S hv hx.symm,
      target_dead _ _ _ _ _ _ _ _ _ hx.symm]
  rw [active G pf ps U x rank hΔ hinj ht s B z S hv hx]
  simp_rw [exact_slice (ξ := ξ) G pf ps U x rank hΔ hinj ht s B z S hv D]
  have hp : pre X A U Law z s x = ξ * 2^B * (3 * dR Δ * ∑ i : Fin NP, Q i.val) := by
    rw [pre_proposal, canonical_raw G pf ps U x rank hΔ hinj hr, mul_sum]
    exact sum_congr rfl fun C _ => by ring
  have hn := profile_pre ho hd hL hx D
  have hraw := SignedRow.signed_raw G pf ps U x rank hΔ hinj hr
    (swept (ξ := ξ) G pf ps U x rank s B z D)
  conv_rhs at hraw => unfold swept
  rw [hp, ← hraw] at hn
  have hz := hx.trans_le (hd s x).2
  have ht' := dR_pos hΔ
  have he : 0 < ξ * (2:ℝ)^B * (3 * dR Δ) := by positivity
  rw [hp, ← mul_assoc] at hz
  refine (div_eq_iff ((mul_pos_iff_of_pos_left he).mp hz).ne').mpr ?_
  apply mul_left_cancel₀ he.ne'
  rw [mul_assoc (ξ * (2:ℝ)^B), ← hn]
  ring

theorem full_target {Z : Type} [Fintype Z] (e : Frame Port Z)
    (ho : (X).IsOrientation A) (hr : Function.Injective rank) (hξ : 0 < ξ)
    (hd : Down X A U Law z) (hL : Capped Law ξ wEnv) :
    full e Y Kids = value e (target X A U Law z wEnv s) := by
  rw [full_value]
  exact congrArg (value e) (funext fun v => funext fun D =>
    actual G pf ps U v rank hΔ hinj ht s B z S hv ho hr hξ hd hL D)

end CriticalCounting.Ising.Spine.Stack
