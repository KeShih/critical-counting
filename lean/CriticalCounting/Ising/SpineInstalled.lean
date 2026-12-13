import CriticalCounting.Ising.SpineProgram

/-!
# Correctness of the installed rows

The path supplier is fixed before any analysis exterior is introduced.
The individual root tables must equal the tables of a minimizing picker
for the supplied screen. This is tested once, using a single dummy
exterior, because only the numerical column enters the score.

Integration notes (review). Scope (review 2026-12-13). `certify` derives, and does not assume, Supported ∧ Checks for the program's own table `catalogue r` (SpineProgram). For 0 < z r p it also gives (solve dom r p : ℝ) = output (catalogue r) [] p ∅ (solve_eq composed with read_cast). Hypotheses: injective rank, 0 < ξ, Down, Capped, valid; hb : (b : ℝ) = z; hψ, accuracy ζ of a supplied real column ψ against Φ τ x on visited live rows; Chosen; hlen NP·(arity s+1) ≤ L; 0 ≤ ζ; 0 < γ; the floor hQ (all s with z > 0); hs. `Chosen` is direct_graph's hp ∧ hu, stated per visited live row. The root tables of decoded draw τ s (kids r τ s) x must equal the tables of a picker family that Minimizes the kernel over PathPay.pool (weights C) and cleanBuf (packets C), at the Unit dummy exterior (Route.start x).row x and the oracle ψ τ x. Transport to every exterior O with exactAvoid O = Φ τ x is by DEFINITIONAL unfolding: Minimizes/kernel/jointCut.table read neither π nor outside. No congruence lemma is stated, so this step breaks silently if the kernel ever reads π. The bridge childPool (catalogue r) τ s = PathPay.pool (weights (kids r τ s)) is likewise used by defeq. `installed` builds the children's Catalogue ∧ Packaged by induction on s.nodes. `has_frame` (a proof device: a pushed frame with zero profiles) supplies one exterior with the exact column. Dead rows use zero_step. Satisfiability: draw := journal of the realPick tables (PathStore.lookup, real_minimizes), z := Z₀, b := Z₀, ψ := Φ, hQ from stored_floor, large M. For that table, Supported ∧ Checks is a genuine sampled statement: an M-slot greedy table, not an exact enumeration. With z ≡ 0 all of it is vacuous. Closed: SpineProgram's items Supported/Checks for catalogue r (conditional on Chosen), the child Catalogue ∧ Packaged induction, the childPool bridge, the solve_eq ∘ read_cast composition, and the b↔z link (as hypothesis hb); also, in substance, the SpinePlan/SpineCascade congruence item. Plan.root therefore applies to catalogue r. Still open: (1) discharge Chosen with a computable supplier (integerPick + Archive or Packed.padded/padded_minimizes, journaled) instead of the noncomputable realPick witness; (2) a computed ψ with Oracle accuracy (SpineRoute (B)) — ψ does not enter solve; (3) apply Plan.root (SpineSolver); (4) the stored_query corollary with z := Z₀, b := Z₀, est s := solve dom s p, R = L = (k+1)·NP, γ = the stored_floor bound, and M, ζ from SpineSchedule.charges, plus Capped/valid for Z₀. The short names Plan.Chosen and Plan.installed coincide with Positive.Chosen (SpineJoint) and Positive.installed (SpineBuilder), which are different notions. This project has no cost model. Review finding (major, scope): `Chosen` (direct_graph's hp ∧ hu per row) is the remaining open item, not closed: draw is still a free input whose only known witness is the noncomputable realPick journal, and ψ is a free real column constrained only by hψ.

Contributed through the Dot helper handoff resumed-forecast-20261213/ising-spine-installed (sha256 a3500257...); rechecked here.
-/

noncomputable section
open Finset
set_option linter.unusedSectionVars false
namespace CriticalCounting.Ising.Spine.Plan
open Retain Bundle Route Device AncestorMask Siblings Proposal PortEvents
open WeightedMultigraph Stack Post

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- A carrier for the unsigned exterior always exists. It is a proof
device only. The path supplier never constructs or traverses it. -/
theorem has_frame {W : PlaneShape → Type} [∀ s, Fintype (W s)]
    (Y : ∀ s, Stage V (Fin (arity s)) (W s)) (p : V) (τ : Address) :
    ∃ Z : Type, ∃ _ : Fintype Z, ∃ e : Frame V Z, fits e (phi Y p τ) := by
  induction τ with
  | nil => exact ⟨Unit,inferInstance,Route.start p,fits_start Y p⟩
  | cons a τ ih =>
    obtain ⟨s,i⟩ := a
    obtain ⟨Z,inst,e,he⟩ := ih
    let q : Fin (arity s) → Profile V := fun _ _ _ => 0
    have hq (j) : UnitBound (q j) := fun _ _ => by simp [q]
    exact ⟨Post.State V Z (W s), inferInstance, Post.push e (Y s) i q hq,
      fits_push e _ he (Y s) i q hq⟩

local instance localSymEq (V E : Type) [DecidableEq V] [DecidableEq E] (a m t : ℕ) :
    DecidableEq (Lift.Symbol (Option (XDart V E a)) m t) := Micro.symbolEq V E a m t

variable {Δ B M L : ℕ} [NeZero M] {ξ ζ γ : ℝ}
  (G : WeightedMultigraph V E) (pf ps : E → Fin Δ)
  (U : Finset (V × Fin Δ)) (p : V × Fin Δ) (rank : XDart V E Δ → ℕ)
  (hΔ : 2 ≤ Δ) (hinj : Function.Injective (G.endPort pf ps))
  (ht : ∀ e, |G.t e| ≤ 1 / dR Δ)
  (q : E → ℚ) (hq : ∀ e, (q e : ℝ) = G.t e)
  (b : PlaneShape → (V × Fin Δ) → ℚ)
  (z : PlaneShape → (V × Fin Δ) → ℝ)
  (S : (V × Fin Δ) → ℝ)
  (valid : ∀ s v, Batch.Valid (table z s v) (S v))
  (r : PlaneShape) (draw : Draw V E Δ B M)
  (ψ : Address → (V × Fin Δ) → Finset (V × Fin Δ) → ℝ)

local notation "Port" => V × Fin Δ
local notation "NP" => Fintype.card (V × Fin Δ)
local notation "X" => G.expand Δ pf ps
local notation "A" => Polymer.ordered G pf ps rank
local notation "Law" => capLaw A z wEnv ξ B
local notation "Y" => stages G pf ps U rank hΔ hinj ht B z S valid
local notation "Φ" => Route.phi (W := fun t => World V E Δ t B) Y p
local notation "Cells" => sheet G pf ps U rank q b draw r
local notation "Children" => kids G pf ps U rank q b draw r
local notation "T" => catalogue G pf ps U rank q b draw r

/-- Only concrete path words, not the mean or its approximation, enter
this premise. It can be discharged one port at a time. -/
def Chosen : Prop :=
  ∀ {τ s}, Visit r τ s → ∀ x, 0 < z s x →
    let C := Children τ s
    let P := PathPay.pool (weights C)
    let H := Micro.physical G pf ps U x hΔ hinj s B z S (valid s) 0
    let F := PacketQ.totalTests (B := B) G pf ps U x rank hΔ q s
      (PacketQ.cleanBuf q s (packets C))
    ∃ pick : (k : Fin NP) → Positive.Picker (H k.val P) M,
      (∀ k, Positive.Minimizes (H k.val P) (F k.val) ((Route.start x).row x) (ψ τ x) (pick k)) ∧
      ∀ k, decoded draw τ s C x k = Positive.tables (H k.val P) (pick k)
        (PacketQ.rootAt k.val (arity s)) none

def Active (ξ : ℝ) (τ : Address) (s : PlaneShape) (x : Port) : Prop :=
  (∑ i, (T).prob τ x i) = 1 ∧
  ∀ i, (T).prob τ x i ≠ 0 →
    (T).pick τ x i ∈ candidates X A U x s ∧
    0 < law X A U (capLaw A z wEnv ξ B) z s x ((T).pick τ x i) ∧
    PacketQ.Stored X A wEnv x ((T).pick τ x i) (packetAt (Cells τ) x i)

local notation "Live" => Active G pf ps U rank q b z r draw ξ

def Swapped (L : ℕ) (ζ γ : ℝ) (τ : Address) (s : PlaneShape) (x : Port) : Prop :=
  ∀ {Z : Type} [Fintype Z] (O : Positive.Exterior Z Port),
    Positive.exactAvoid O = Φ τ x →
    Pool.Swap NP M L ζ γ
      ((∑ i : Fin NP, momentAt G pf ps U x rank hΔ hinj ht s B z S (valid s)
        (childPool T τ s) (childIds T τ s) O i.val) /
        ∑ i : Fin NP, rowIntegral G pf ps U x rank hΔ hinj s B z i.val)
      (∑ i, (T).prob τ x i * treeValue G pf ps x rank O ((T).pick τ x i))

local notation "Sw" => Swapped G pf ps U p rank hΔ hinj ht q b z S valid r draw L ζ γ

variable (hr : Function.Injective rank) (hξ : 0 < ξ)
  (hd : Down (G.expand Δ pf ps) (Polymer.ordered G pf ps rank) U
    (capLaw (Polymer.ordered G pf ps rank) z wEnv ξ B) z) (hL : Capped (capLaw (Polymer.ordered G pf ps rank) z wEnv ξ B) ξ wEnv)
  (hb : ∀ a y, (b a y : ℝ) = z a y)
  (hψ : ∀ {τ s}, Visit r τ s → ∀ x, 0 < z s x → ∀ D, |ψ τ x D - Route.phi (W := fun t => World V E Δ t B)
      (stages G pf ps U rank hΔ hinj ht B z S valid) p τ x D| ≤ ζ)
  (choice : Chosen G pf ps U rank hΔ hinj q b z S valid r draw ψ)
  (hlen : ∀ {τ s}, Visit r τ s → (Fintype.card (V × Fin Δ)) * (arity s+1) ≤ L)
  (hζ : 0 ≤ ζ) (hγ : 0 < γ)
  (hQ : ∀ s x, 0 < z s x → γ ≤ ∑ k : Fin (Fintype.card (V × Fin Δ)), rowIntegral G pf ps U x rank hΔ hinj s B z k.val)
  (hs : 2 * ((Fintype.card (V × Fin Δ)) * Pool.cost L M ζ) ≤ γ)

include hq hr hξ hd hL hb hψ choice hlen hζ hγ hQ hs in
theorem installed_one {τ : Address} {s : PlaneShape} (h : Visit r τ s) (x : Port)
    (hx : 0 < z s x)
    (hc : Bundle.Catalogue (ξ := ξ) G pf ps U rank s B z (childPool T τ s) (childIds T τ s))
    (hdp : PacketQ.Packaged G pf ps rank s z (childPool T τ s) (childIds T τ s)
      (packets (Children τ s))) :
    Live τ s x ∧ Sw τ s x := by
  have hx' : b s x ≠ 0 := by
    intro hz
    exact hx.ne' (by rw [← hb,hz,Rat.cast_zero])
  have hp := prob_step G pf ps U rank q b draw h x hx'
  have ht' := decode_step G pf ps U rank q b draw h x
  have ha := packet_step G pf ps U rank q b draw h x hx'
  obtain ⟨g,hg,hu⟩ := choice h x hx
  have joint {Z : Type} [Fintype Z] (O : Positive.Exterior Z Port)
      (he : Positive.exactAvoid O = Φ τ x) :
      Live τ s x ∧ Pool.Swap NP M L ζ γ
        ((∑ i : Fin NP, momentAt G pf ps U x rank hΔ hinj ht s B z S (valid s)
          (childPool T τ s) (childIds T τ s) O i.val) /
          ∑ i : Fin NP, rowIntegral G pf ps U x rank hΔ hinj s B z i.val)
        (∑ i, (T).prob τ x i * treeValue G pf ps x rank O ((T).pick τ x i)) := by
    have ho : Positive.Oracle O (ψ τ x) ζ := by
      intro D
      rw [he]
      exact hψ h x hx D
    have htape := PacketQ.direct_graph G pf ps U x rank hΔ hinj ht q hq s z S (valid s)
      (childPool T τ s) (childIds T τ s) (packets (Children τ s)) O (ψ τ x)
      hr hξ hd hL hx hc hdp ho g (fun k => hg k)
      (decoded draw τ s (Children τ s) x) hu (hlen h) hζ hγ (hQ s x hx) hs
    refine ⟨⟨?_,?_⟩, ?_⟩
    · rw [hp]
      exact htape.2.1
    · intro i hi
      rw [hp] at hi
      rw [ht' i, ha i]
      exact htape.2.2.2.1 i hi
    · simp only [hp,ht']
      exact htape.2.2.2.2.2
  obtain ⟨Z,inst,e,he⟩ := has_frame Y p τ
  exact ⟨(joint (e.row x) (he x)).1, fun O he' => (joint O he').2⟩

include hq hr hξ hd hL hb hψ choice hlen hζ hγ hQ hs in
theorem installed {τ : Address} {s : PlaneShape} (h : Visit r τ s) :
    ∀ x, 0 < z s x → Live τ s x ∧ Sw τ s x := by
  have child (j : Fin (arity s)) (y : Port) (hy : 0 < z (topAt s j.val) y) :
      Live (Route.next τ s j) (topAt s j.val) y :=
    (installed (h.child j) y hy).1
  have hc : Bundle.Catalogue (ξ := ξ) G pf ps U rank s B z (childPool T τ s) (childIds T τ s) :=
    fun j v hv => ⟨(child j v hv).1, fun i hi =>
      ⟨((child j v hv).2 i hi).1, ((child j v hv).2 i hi).2.1⟩⟩
  have hp : PacketQ.Packaged G pf ps rank s z (childPool T τ s) (childIds T τ s)
      (packets (Children τ s)) :=
    fun j v hv i hi => ((child j v hv).2 i hi).2.2
  exact fun x hx => installed_one G pf ps U p rank hΔ hinj ht q hq b z S valid r draw ψ
    hr hξ hd hL hb hψ choice hlen hζ hγ hQ hs h x hx hc hp
termination_by s.nodes
decreasing_by exact Route.top_lt s _

include hq hr hξ hd hL hb hψ choice hlen hζ hγ hQ hs in
theorem certify (dom : List Port) (cover : ∀ v, v ∈ dom) :
    Supported G pf ps U rank B z r T ξ ∧
    Checks G pf ps U p rank hΔ hinj ht B z S valid r T L ζ γ ∧
    (0 < z r p → (solve G pf ps U rank q b draw dom r p : ℝ) = output G pf ps rank T [] p ∅) := by
  have good {τ s} (h : Visit r τ s) (x : Port) (hx : 0 < z s x) : Live τ s x ∧ Sw τ s x :=
    installed G pf ps U p rank hΔ hinj ht q hq b z S valid r draw ψ
      hr hξ hd hL hb hψ choice hlen hζ hγ hQ hs h x hx
  refine ⟨?_,fun h x hx => (good h x hx).2,?_⟩
  · intro τ s h x
    refine ⟨fun hx => ?_, fun hx => ⟨(good h x hx).1.1,fun i hi =>
      ⟨((good h x hx).1.2 i hi).1, ((good h x hx).1.2 i hi).2.1⟩⟩⟩
    have hz : b s x = 0 := Rat.cast_injective (α := ℝ) (by rw [hb,hx,Rat.cast_zero])
    exact zero_step G pf ps U rank q b draw h x hz
  · intro hx
    rw [solve_eq G pf ps U rank q b draw dom cover]
    exact read_cast X A wEnv p (Cells []) ((T).pick []) (fun i hi =>
      (((good Visit.start p hx).1.2 i hi).2.2))

end CriticalCounting.Ising.Spine.Plan
