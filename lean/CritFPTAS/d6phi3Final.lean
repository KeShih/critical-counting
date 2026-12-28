import CritFPTAS.d6phi3Defs
import CritFPTAS.d6phi3N_redraw_law_given_status
import CritFPTAS.d6phi3N_obs_nonvacuous
import CritFPTAS.d6phi3N_selfhit_valid3
import CritFPTAS.d6phi3N_g9_instance_K0

/-!
# D6 round 3: the assembly (`d6phi3Final`, sorry-free)

Obligation `d6phi3`.  Design log: `reports/SCPHI3-design.md`.  This file is the frozen skeleton
`d6phi3Nodes` (sha256 in the design log) with every node body `sorry` replaced by the proof of its node
file (namespace `CritFPTAS.SC.Phi.N3`); the statements and the target proofs are identical (checked by
`diff`).  It has no `sorry`.

## Nodes (frozen statements, proved in `d6phi3N_<node>.lean`)

* `redraw_law_given_status` (**D3-8**, D6-LV4) — under `muPhi2`, the redrawn configuration `σ′` is
  independent of the status table and the continuous part `(u, ρ, θ)`, with law `μ`: given
  `(u, status)`, `σ′ ∼ μ`;
* `obs_nonvacuous` (**D3-2** non-vacuity, W3X §3.5) — a configuration with a decorated wall, a
  wall-terminated stretch and a free piece at gap exactly `g` from a permanent site is `ValidR3`; the
  wall's span meets the obstacles; the same free piece at gap `g − 1` is `ValidR2` but not `ValidR3`;
* `selfhit_valid3` (**D3-1** non-vacuity and teeth) — a self-hit record is `ValidR3` and has a row
  targeting its own mark; a record whose self-target is a set demand is `ValidR2` but not `ValidR3`;
* `g9_instance_K0` (d6phi2 statement review **NIT (7)**) — at the d6phi2 constants `K0`
  (`D_c = 13`), a filter record satisfying the construction invariants `FFacts` with a genuine (G9)
  record and the (I4) input at its receiving end.

## Targets (assembled)

* `redraw_law_v3` ⇐ `redraw_law_given_status` — the same at the v3 index (keys, D3-7) and its
  marginal form at a fixed status table;
* `valid3_nonvacuous` ⇐ `obs_nonvacuous`, `selfhit_valid3`;
* `filter_exact2_K0` ⇐ `g9_instance_K0`, root `Filter.FGeom.filter_exact2`, `N2.K0_ok` — FILTER v2's
  hypotheses are jointly satisfiable at `K0`, with the (G9) factor present and the filter equal to one.
-/

namespace CritFPTAS.SC.Phi

open Finset MeasureTheory

variable {d : ℕ}

/-! ## Nodes -/

section Nodes

variable {V : Type} [Fintype V] [DecidableEq V]

/-- **Node REDRAW-LAW** (frozen; D3-8 = D6-LV4).  LEVELS-VERDICT §5.2 D6-LV4: "The levels 'operating
sample' is the redraw with law μ given τ"; PROBE3-SYNTHESIS §2.5: "This holds under `muPhi2` and
should be a proved lemma … σ ∼ μ is independent of (u, status, ρ, θ, Z12) by the product structure.
The active set `act P K.hProm u` is a function of u alone. `redrawK` is the μ-conditional on 𝒜(u)
given σ off 𝒜(u): a block heat-bath, which preserves μ. Hence, given (u, status), σ′ ∼ μ";
`levels.md:3`: "The operating sample in this file has the original critical law μ. It will be the
resampled configuration in (K10)".  For every configuration `τ`, status table `s` and measurable set
`B` of continuous parts `(u, ρ, θ)`: `P(σ′ = τ, status = s, (u,ρ,θ) ∈ B) = μ(τ) · P(status = s,
(u,ρ,θ) ∈ B)`. -/
theorem redraw_law_given_status (K : PhiConst2) (hK : K.Ok) (P : DirectedProblem V d)
    (hd : 2 ≤ d) (X : Hid2.HidIdx V d) (hℓ : ∀ a, 1 ≤ Hid2.ℓA X a) (τ : Finset V)
    (s : X.St → Bool) (B : Set (Hid2.Cont V X.St)) (hB : MeasurableSet B) :
    Hid2.muPhi2 K P X
        {η | Hid2.spinRedraw K X η = τ ∧ Hid2.status K X η = s ∧ Hid3.cont K X η ∈ B} =
      ENNReal.ofReal (Hid2.spinLaw P τ) *
        Hid2.muPhi2 K P X {η | Hid2.status K X η = s ∧ Hid3.cont K X η ∈ B} := by
  exact N3.redraw_law_given_status K hK P hd X hℓ τ s B hB

end Nodes

/-- **Node OBS-NONVACUOUS** (frozen; D3-2).  W3X-VERDICT §3.5: "D6 must carry a non-vacuity lemma:
some valid configuration contains a decorated wall, a wall-terminated stretch, and a free piece at
gap exactly `g`"; "So (V0) as written deletes every decorated wall and every wall-terminated stretch.
That breaks K-ID in the opposite direction"; X-3 (B, adopted): "Frozen v1/v2 validity tests recorded
pieces against no permanent obstacle"; `packets.md:86`: "A permanent obstacle with no decoration,
multiplier or preceding stretch need not be selected. It acts in tests as a fixed wall".  For every
gap constant `g ≥ 1` there are a horizon `t`, a permanent set `Π`, a decorated wall record `W`
terminating a nonempty stretch, a permanent site `o`, a free record `F` at gap exactly `g` after `o`,
and the same free record `F′` one position closer, all well-formed (`WF2`), such that
* `{W, F}` is `ValidR3` against `Π`, and the wall's padded span meets `obs = X_Π` (the scoping of (V0)
  to non-wall records is used);
* `{W, F′}` is `ValidR2` (v2 tests no permanent obstacle) but not `ValidR3` (the obstacle test bites at
  gap `g − 1`). -/
theorem obs_nonvacuous (K : PhiConst2) (hg : 1 ≤ K.g) :
    ∃ (t : ℕ) (Pi : Finset ℕ) (W F F' : IRec2 3) (o : ℕ),
      W.base.tkind = OKind.wall ∧ 0 < W.base.dec ∧ W.base.str ≠ [] ∧
      o ∈ Pi ∧ F.base.tkind ≠ OKind.wall ∧ F.base.first = o + K.g + 1 ∧
      WF2 K t W ∧ WF2 K t F ∧ ValidR3 K id (fun _ _ => True) Pi {W, F} ∧
      ¬ Disjoint (W.base.pad K.toV1) (obsOf K.g Pi) ∧
      F'.base.tkind ≠ OKind.wall ∧ F'.base.first + 1 = F.base.first ∧ WF2 K t F' ∧
      ValidR2 K id (fun _ _ => True) {W, F'} ∧ ¬ ValidR3 K id (fun _ _ => True) Pi {W, F'} := by
  exact N3.obs_nonvacuous K hg

/-- **Node SELFHIT-V3** (frozen; D3-1).  W3X-VERDICT §3.4: "The source allows a demand of the terminal
word to hit its *own* preceding stretch. See `cover.md:60` ('such a self-hit, if any, is strictly back
into the stretch'), `cover.md:50` ('A loop can occur through the preceding stretch')"; repair: "For
every row `r` of record `i` with `r.tgt = some a`, require `∃ j ∈ R` with `(π j).tmark = a` and
(`j ≠ i` ∨ `r`'s declared set is `i`'s own preceding-stretch set)"; PROBE3-SYNTHESIS §2.4: "The live
clause allows **any** self-target".  For every choice of the constants:
* there is a well-formed record with a nonempty stretch that alone is `ValidR3` (against the empty
  permanent set), has an arrow to itself, and has a row whose target is its own mark;
* there is a well-formed record that alone is `ValidR2` but not `ValidR3`: its self-target is a set
  demand, not a demand into its own preceding stretch (the narrow clause bites). -/
theorem selfhit_valid3 (K : PhiConst2) :
    (∃ (t : ℕ) (I : IRec2 3),
      I.base.str ≠ [] ∧ WF2 K t I ∧ ValidR3 K id (fun _ _ => True) ∅ ({I} : Finset (IRec2 3)) ∧
        arr2 I I ∧ ∃ q ∈ I.base.rows.zip I.rx, q.1.tgt = some I.base.tmark) ∧
    ∃ (t : ℕ) (J : IRec2 3), WF2 K t J ∧ ValidR2 K id (fun _ _ => True) ({J} : Finset (IRec2 3)) ∧
      ¬ ValidR3 K id (fun _ _ => True) ∅ ({J} : Finset (IRec2 3)) := by
  exact N3.selfhit_valid3 K

/-- **Node G9-K0** (frozen; d6phi2 statement review NIT (7): "tiny (G9) instance at `K0` with
`FFacts`"; LOCAL_WORKFLOW §2 rule 5: specifications must be satisfiable non-trivially).  R04 §1.5
(quoted in `Filter.FGeom.IsG9W`): "kept only for an ordinary arriving row with arm length `m` at an
unshifted witness of receiving depth `t`"; R04 §2 (the construction invariants `FFacts`).  At the
d6phi2 witness constants `K0` (`D_c = 13`) there is a filter record on `ℕ` satisfying `FFacts K0.Dc G0 β`
with a genuine (G9) record whose receiving end satisfies the (I4) input. -/
theorem g9_instance_K0 : ∃ (X : Filter.FGeom ℕ) (G0 β : ℕ), X.FFacts N2.K0.Dc G0 β ∧
    ∃ (ra rr : X.Row) (A L : List ℕ), X.IsG9W N2.K0.Dc ra A rr L ∧
      ∀ w, L.getLast? = some w →
        X.I4At N2.K0.deltaZ1 N2.K0.CZ (X.pos ra) w (L.length - 1) := by
  exact N3.g9_instance_K0

/-! ## Targets (assembled from the nodes) -/

section Targets

variable {V : Type} [Fintype V] [DecidableEq V]

/-- **Target REDRAW-LAW v3** (assembled; D3-8 at the v3 index of D3-7): under D6-HID v3 (`muPhi3`, the
v2 law at the keyed index), given the status table and `(u, ρ, θ)`, the redrawn configuration has the
hard-core law; in particular `P(σ′ = τ, status = s) = μ(τ) P(status = s)`. -/
theorem redraw_law_v3 (K : PhiConst2) (hK : K.Ok) (P : DirectedProblem V d) (hd : 2 ≤ d)
    (X : Hid3.HidIdx3 V d) (hℓ : ∀ a, 1 ≤ Hid2.ℓA X.toV2 a) (τ : Finset V)
    (s : X.toV2.St → Bool) :
    (∀ B : Set (Hid2.Cont V X.toV2.St), MeasurableSet B →
      X.muPhi3 K P {η | Hid2.spinRedraw K X.toV2 η = τ ∧ Hid2.status K X.toV2 η = s ∧
          Hid3.cont K X.toV2 η ∈ B} =
        ENNReal.ofReal (Hid2.spinLaw P τ) *
          X.muPhi3 K P {η | Hid2.status K X.toV2 η = s ∧ Hid3.cont K X.toV2 η ∈ B}) ∧
    X.muPhi3 K P {η | Hid2.spinRedraw K X.toV2 η = τ ∧ Hid2.status K X.toV2 η = s} =
      ENNReal.ofReal (Hid2.spinLaw P τ) * X.muPhi3 K P {η | Hid2.status K X.toV2 η = s} := by
  refine ⟨fun B hB => redraw_law_given_status K hK P hd X.toV2 hℓ τ s B hB, ?_⟩
  have h := redraw_law_given_status K hK P hd X.toV2 hℓ τ s Set.univ MeasurableSet.univ
  simp only [Set.mem_univ, and_true] at h
  exact h

/-- **Target VALID3-NONVACUOUS** (assembled; LOCAL_WORKFLOW §2 rule 5 for `ValidR3`): v3 validity has
a self-hit model (D3-1) and a model with a decorated wall, a wall-terminated stretch and a free piece
at gap exactly `g` (D3-2); both new clauses exclude configurations that v2 admits. -/
theorem valid3_nonvacuous (K : PhiConst2) (hg : 1 ≤ K.g) :
    ((∃ (t : ℕ) (I : IRec2 3),
      I.base.str ≠ [] ∧ WF2 K t I ∧ ValidR3 K id (fun _ _ => True) ∅ ({I} : Finset (IRec2 3)) ∧
        arr2 I I ∧ ∃ q ∈ I.base.rows.zip I.rx, q.1.tgt = some I.base.tmark) ∧
    ∃ (t : ℕ) (J : IRec2 3), WF2 K t J ∧ ValidR2 K id (fun _ _ => True) ({J} : Finset (IRec2 3)) ∧
      ¬ ValidR3 K id (fun _ _ => True) ∅ ({J} : Finset (IRec2 3))) ∧
    ∃ (t : ℕ) (Pi : Finset ℕ) (W F F' : IRec2 3) (o : ℕ),
      W.base.tkind = OKind.wall ∧ 0 < W.base.dec ∧ W.base.str ≠ [] ∧
      o ∈ Pi ∧ F.base.tkind ≠ OKind.wall ∧ F.base.first = o + K.g + 1 ∧
      WF2 K t W ∧ WF2 K t F ∧ ValidR3 K id (fun _ _ => True) Pi {W, F} ∧
      ¬ Disjoint (W.base.pad K.toV1) (obsOf K.g Pi) ∧
      F'.base.tkind ≠ OKind.wall ∧ F'.base.first + 1 = F.base.first ∧ WF2 K t F' ∧
      ValidR2 K id (fun _ _ => True) {W, F'} ∧ ¬ ValidR3 K id (fun _ _ => True) Pi {W, F'} :=
  ⟨selfhit_valid3 K, obs_nonvacuous K hg⟩

/-- **Target FILTER-K0** (assembled; NIT (7) of d6phi2): FILTER v2 (`filter_exact2`) applies at the
constants `K0` to a record satisfying the construction invariants with a genuine (G9) record: the
filter indicator with that (G9) record is one. -/
theorem filter_exact2_K0 : ∃ (X : Filter.FGeom ℕ) (G0 β : ℕ), X.FFacts N2.K0.Dc G0 β ∧
    ∃ (ra rr : X.Row) (A L : List ℕ), X.IsG9W N2.K0.Dc ra A rr L ∧
      X.filterInd2 N2.K0.Dc N2.K0.S9 N2.K0.K9 [] [] [(ra, A, rr, L)] = 1 := by
  obtain ⟨X, G0, β, hX, ra, rr, A, L, hg9, hI4⟩ := g9_instance_K0
  refine ⟨X, G0, β, hX, ra, rr, A, L, hg9, ?_⟩
  refine Filter.FGeom.filter_exact2 X N2.K0 N2.K0_ok hX [] [] [(ra, A, rr, L)]
    (fun x hx => by simp at hx) (fun y hy => by simp at hy) ?_ ?_
  · intro z hz
    rw [List.mem_singleton] at hz
    subst hz
    exact hg9
  · intro z hz w hw
    rw [List.mem_singleton] at hz
    subst hz
    exact hI4 w hw

end Targets

end CritFPTAS.SC.Phi
