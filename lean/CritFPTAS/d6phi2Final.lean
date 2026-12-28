import CritFPTAS.d6phi2Defs
import CritFPTAS.d6phi2N_layoutT0_last_le
import CritFPTAS.d6phi2N_muPhi2_isProb
import CritFPTAS.d6phi2N_phi2_z12_integrated
import CritFPTAS.d6phi2N_ok_satisfiable
import CritFPTAS.d6phi2N_valid_z12_disjoint
import CritFPTAS.d6phi2N_arr2_view
import CritFPTAS.d6phi2N_selfhit_instance
import CritFPTAS.d6phi2N_phaseLaw1_moments

/-!
# D6 round 2: the assembly (`d6phi2Final`) — **complete** (assembly round 1 after the statement review of 2026-12-23)

Obligation `d6phi2`.  Design log: `reports/SCPHI2-design.md` §§13–15.  This file restates the
re-frozen skeleton `d6phi2Nodes.lean` (sha256 `263dad4c…`) **verbatim** (same eight node statements
with the same docstrings, same three targets with the same proofs), with every node discharged by
its node file (namespace `CritFPTAS.SC.Phi.N2`):
* `muPhi2_isProb` ⇐ `d6phi2N_muPhi2_isProb`;
* `phi2_z12_integrated` ⇐ `d6phi2N_phi2_z12_integrated`;
* `valid_z12_disjoint` ⇐ `d6phi2N_valid_z12_disjoint` (`N2.valid_z12_disjoint`);
* `layoutT0_last_le` ⇐ `d6phi2N_layoutT0_last_le`;
* `arr2_view` ⇐ `d6phi2N_arr2_view` (`N2.arr2_view`);
* `selfhit_instance` ⇐ `d6phi2N_selfhit_instance` (`N2.selfhit_instance`);
* `ok_satisfiable` ⇐ `d6phi2N_ok_satisfiable`;
* `phaseLaw1_moments` ⇐ `d6phi2N_phaseLaw1_moments` (`N2.phaseLaw1_moments_proof`).
No node carries a `may_assume` hypothesis, so the targets `phiHidM2_isProb`, `phi2_z12_direct` and
`layout_last_h0` are sorry-free.  This file must never be imported together with the skeleton (same
declaration names).
-/

namespace CritFPTAS.SC.Phi

open Finset

variable {d : ℕ}

/-! ## Nodes -/

section Nodes

variable {V : Type} [Fintype V] [DecidableEq V]

/-- **Node D6-HID-PROB** (frozen). W-L §4.2: "All are mutually independent and independent of
`(P, J, π)`, except as stated in the table" — the table's laws (hard-core `μ_{G,λ_c}`; "i.i.d.
`U[0,1]` (the cube)"; "given `u`: independent Bernoulli(`h(u_{va})`) promotions"; "given `σ|_{V∖𝒜}`
and `u`: `μ(·|σ_{V∖𝒜})`"; "i.i.d. `2e^{iφ}`, density `(1+cos φ)/2π`"; "i.i.d., fixed smooth density
on `[1/2,1]`") and the (Z12) trial law (`shortening.md:150`: "an independent trial at each possible
`a`") are probability laws, so their joint law `muPhi2` is a probability measure. -/
theorem muPhi2_isProb (K : PhiConst2) (hK : K.Ok) (P : DirectedProblem V d) (hd : 2 ≤ d)
    (X : Hid2.HidIdx V d) (hℓ : ∀ a, 1 ≤ Hid2.ℓA X a) :
    MeasureTheory.IsProbabilityMeasure (Hid2.muPhi2 K P X) :=
  N2.muPhi2_isProb K hK P hd X hℓ

variable {m t : ℕ} {Tag : Type} [Fintype Tag] [DecidableEq Tag]

/-- **Node D-10** (frozen). Round-1 synthesis D-10: "Expose the (Z12)-integrated form of Φ as a lemma
(integrate the (Z12) trials before the rest of H). Φ itself is unchanged"; W-L §4.2: "Including them
yields the **same** Φ, because (Z12) is an exact identity for each term"; A6/A4 FIX-4: "Average the
(Z12) trials by the per-term identity before combination §1 fixes the hidden data".  Under the
integrability that makes Φ's expectation meaningful (as in M2's `phidef`), Φ v2 equals its form with
the (Z12) factors of every placement replaced by their trial average. -/
theorem phi2_z12_integrated (K : PhiConst2) (hK : K.Ok) (P : DirectedProblem V d)
    (X : Hid2.HidIdx V d) (hℓ : ∀ a, 1 ≤ Hid2.ℓA X a) (Gn : UnivGen d)
    (Vl : Vals2.Vals d m t (Hid2.Hid0 X) Tag) (obs : Word d t × (Fin t → Fin m) → Finset ℕ)
    (tt : ℕ) (ext : ℝ) (p : Word d t × (Fin t → Fin m)) (u : Fin 3 → ℂ) (z v : ℂ)
    (hint : MeasureTheory.Integrable (fun η => ∑ a : Tag → Fin (2 * K.M20 + 1) × Fin (2 * K.M20 + 1),
        ((In2 K P X Gn Vl obs).a20Law K a : ℂ) *
          MvPolynomial.aeval (PhiIn.evalAt u z v) ((In2 K P X Gn Vl obs).phiPoly K tt p η a v))
      (Hid2.muPhi2 K P X)) :
    (In2 K P X Gn Vl obs).phi K tt ext p u z v = phiZ K P X Gn Vl obs tt ext p u z v :=
  N2.phi2_z12_integrated K hK P X hℓ Gn Vl obs tt ext p u z v hint

/-- **Node D6-UNIV-CODE** (frozen; **restated** in the statement review, HIGH-2). W-D §2.1 (V1): "the
padded spans are pairwise disjoint"; W-D (L2): "`D(𝔭)` is padded-disjoint; no member of `D(𝔭)` is
forbidden by the recorded part"; FIX-1: "The global product splits over disjoint label sets
(`emitProd_union`)"; A6/A4 derivation B: "On a simple path a physical issuer determines its time, so
a physical index suffices"; R-A6-2: "physical issuing data … with no time index".  On a simple
path, with the physical (Z12) coding of the universe (`Z12CodeAt`: every code determines its
physical issuer, a path vertex at a padded position of its record), in a valid placement of the
universe the recorded and implicit records are disjoint families and all their records have pairwise
disjoint physical (Z12) reads and emitting labels. -/
theorem valid_z12_disjoint (K : PhiConst2) (P : DirectedProblem V d) (X : Hid2.HidIdx V d)
    (Gn : UnivGen d) (Vl : Vals2.Vals d m t (Hid2.Hid0 X) Tag)
    (obs : Word d t × (Fin t → Fin m) → Finset ℕ) (tt : ℕ) (p : Word d t × (Fin t → Fin m))
    (η : Hid2.Hid K X) {R D : Finset (IRec2 d)} (hR : R ⊆ (In2 K P X Gn Vl obs).pieceSet K tt)
    (hD : D ⊆ (In2 K P X Gn Vl obs).nameSet K tt)
    (hv : PValidR2 K id id ((In2 K P X Gn Vl obs).filt p η) ((In2 K P X Gn Vl obs).obs p) R D)
    (hsimp : Vals2.PathSimple P p.1) (hcode : Vals2.Z12CodeAt K P X Vl p (univ2 K Gn t)) :
    Disjoint R D ∧
      ((R ∪ D : Finset (IRec2 d)) : Set (IRec2 d)).PairwiseDisjoint
        (fun I => Vals2.readsA X (Vl.rdCode p I)) ∧
      ((R ∪ D : Finset (IRec2 d)) : Set (IRec2 d)).PairwiseDisjoint (Vl.emCode p) :=
  N2.valid_z12_disjoint K P X Gn Vl obs tt p η hR hD hv hsimp hcode

end Nodes

/-- **Node LAYOUT-LAST** (frozen). LAYOUT-VERDICT (1c): "Last pieces have depth `≤ B` … holds only
with `B ≥ B_last := 4(L+b+1)`. The bound is attained"; `projection.md:19`: "For balanced trees the rule
to use a regular block if the minimum pin depth is at least `L+b+2`, and a last piece otherwise,
suffices. The local ratio of maximum to minimum remaining depth bounds the depth of the last piece";
`cuts.md:47` (4-balance): every last piece of the layout of a 4-balanced tree has depth at most
`4(L+b+1)`. -/
theorem layoutT0_last_le {n L b : ℕ} (hL : 1 ≤ L) {t : Probe2Layout.PTree n}
    (hbal : Probe2Layout.PTree.Balanced 4 t) {p : List (Fin (n + 1))}
    (hp : (p, Probe2Layout.PieceKind.last) ∈ Layout2.layoutT0 L b t) {s : Probe2Layout.PTree n}
    (hs : t.sub p = some s) : s.mx ≤ Probe2Layout.Blast L b :=
  N2.layoutT0_last_le hL hbal hp hs

/-- **Node ARROW-BRIDGE** (frozen; new in the statement review, HIGH-1 (c): "Prove a bridge
`arr2 I J ↔ ∃ a b, edge a b ∧ a ∈ rows I ∧ b ∈ rows J`"). J6 (v1 design log): "An arrow is the
receiving owner's mark"; `cover.md:10–13`: every demand and every matrix row draws one arrow to a
receiving row; `cover.md:22`: walls are sinks.  In a valid placement (`ValidR2`) of well-formed
records (`WF2`, with the arrow coupling `RowCouple`), a record `π i` has an arrow to a **non-wall**
record `π j` of the placement exactly when some row of `π i` has an arrow of the `ArrowData` view to
some row of `π j`; so the conventions of the view (Lemma E, `lemmaE_valid`) constrain Φ's arrows. -/
theorem arr2_view {ι : Type*} (K : PhiConst2) (t : ℕ) (π : ι → IRec2 d)
    (filt : IRec2 d → IRec2 d → Prop) (R : Finset ι) (hv : ValidR2 K π filt R)
    (hwf : ∀ i ∈ R, WF2 K t (π i)) {i j : ι} (hi : i ∈ R) (hj : j ∈ R)
    (hJ : (π j).base.tkind ≠ OKind.wall) :
    arr2 (π i) (π j) ↔ ∃ a ∈ (π i).rids, ∃ b ∈ (π j).rids,
      (arrowView (rowsOf π R)).edge (Sum.inl a) (Sum.inl b) :=
  N2.arr2_view K t π filt R hv hwf hi hj hJ

/-- **Node SELF-HIT instance** (frozen; new in the statement review, HIGH-1 (d): "Add a non-vacuous
instance with a same-word stretch hit landing on the carrier").  `cover.md:62`: "Both members of an
ordinary pair can hit their own stretch"; `cover.md:32`: "Assign a hit on the stretch to the first
carrier row of the terminal word"; `cover.md:50`: "A loop can occur through the preceding stretch".
For every choice of the constants there is a well-formed record (`WF2`, arrow coupling included)
with a nonempty preceding stretch and an `O` terminal which alone forms a valid placement
(`ValidR2`), has an arrow to itself (`arr2 I I`), and in whose `ArrowData` view one row sends a
stretch demand to a **different row of its own word** — the hypothesis of Lemma E holds
non-vacuously. -/
theorem selfhit_instance (K : PhiConst2) : ∃ (t : ℕ) (I : IRec2 3),
    I.base.str ≠ [] ∧ I.base.tkind = OKind.O ∧ WF2 K t I ∧
      ValidR2 K id (fun _ _ => True) ({I} : Finset (IRec2 3)) ∧ arr2 I I ∧
      ∃ a b : ℕ ⊕ ℕ, ∃ w : ℕ,
        (arrowView I.rx).out a = Probe2A2.Out.demand (Probe2A2.Tgt.stretch w) b ∧ a ≠ b ∧
          (arrowView I.rx).word a = (arrowView I.rx).word b :=
  N2.selfhit_instance K

/-- **Node OK-SAT** (frozen; new in the statement review, MEDIUM: "add `K.Blast + 1 ≤ K.Dc` to `Ok`
and re-witness, e.g. `Dc = 13`, `Bbuf = 25`, `g = 105`"; LOCAL_WORKFLOW §2 rule 5: "Specifications
must be satisfiable non-trivially … by a witness").  The side conditions `PhiConst2.Ok` (v1
constants, block constants, (G9)/(K4) rates, (Z12) constants, the fixed smooth `h` with plateaux,
the threshold density on `[1/2,1]`, A20-POS, PARAMS-SC #47) are jointly satisfiable. -/
theorem ok_satisfiable : ∃ K : PhiConst2, K.Ok :=
  N2.ok_satisfiable

/-- **Node PHASE-MOMENTS** (frozen; new in the statement review, NIT (6): "D6-HID uses the continuous
phase density, while the root SNCUBE (K10) `PhaseLaw`/`rhoAvg` uses a finite law … a bridge lemma is
needed").  W-L §4.2: "`ρ_q` i.i.d. `2e^{iφ}`, density `(1+cos φ)/2π`"; SNCUBE `SCCube.PhaseLaw`:
"`E W = 1`, `E W^b = 0` for `2 ≤ b ≤ N`".  The phase value `ρ = 2e^{iφ}` under `phaseLaw1` has mean
one and vanishing moments of every order `b ≥ 2`. -/
theorem phaseLaw1_moments : (∫ φ, Hid2.phaseVal φ ∂Hid2.phaseLaw1) = 1 ∧
    ∀ b : ℕ, 2 ≤ b → (∫ φ, Hid2.phaseVal φ ^ b ∂Hid2.phaseLaw1) = 0 :=
  N2.phaseLaw1_moments_proof

/-! ## Targets (assembled from the nodes) -/

section Targets

variable {V : Type} [Fintype V] [DecidableEq V] {m t : ℕ} {Tag : Type} [Fintype Tag]
  [DecidableEq Tag]

/-- **Target D6-HID** (assembled): the law of Φ's hidden data **with** the (A20)-fin atoms — the
measure that fills M2's `ΦHid := Hid × A20H`, `[probΦ : IsProbabilityMeasure μΦ]` — is a probability
measure. -/
theorem phiHidM2_isProb (K : PhiConst2) (hK : K.Ok) (P : DirectedProblem V d) (hd : 2 ≤ d)
    (X : Hid2.HidIdx V d) (hℓ : ∀ a, 1 ≤ Hid2.ℓA X a) (Gn : UnivGen d)
    (Vl : Vals2.Vals d m t (Hid2.Hid0 X) Tag) (obs : Word d t × (Fin t → Fin m) → Finset ℕ) :
    MeasureTheory.IsProbabilityMeasure
      (Hid2.withA20 (Hid2.muPhi2 K P X) ((In2 K P X Gn Vl obs).a20Law K)) := by
  have := muPhi2_isProb K hK P hd X hℓ
  obtain ⟨h0, h1⟩ := a20Law_prob K hK (In2 K P X Gn Vl obs)
  exact withA20_isProb _ _ h0 h1

/-- **Target D-10/P-Z12** (assembled; restated in the statement review, HIGH-2): on a simple path with
the physical (Z12) coding of the universe, Φ v2 equals its O_*-direct form (the (Z12) trials
integrated first and replaced by `∏_a ∏_{j∈D∩J_a} u_{aj}` on every valid placement, over the
physical codes). -/
theorem phi2_z12_direct (K : PhiConst2) (hK : K.Ok) (P : DirectedProblem V d)
    (X : Hid2.HidIdx V d) (hℓ : ∀ a, 1 ≤ Hid2.ℓA X a) (Gn : UnivGen d)
    (Vl : Vals2.Vals d m t (Hid2.Hid0 X) Tag) (obs : Word d t × (Fin t → Fin m) → Finset ℕ)
    (tt : ℕ) (ext : ℝ) (p : Word d t × (Fin t → Fin m)) (u : Fin 3 → ℂ) (z v : ℂ)
    (hint : MeasureTheory.Integrable (fun η => ∑ a : Tag → Fin (2 * K.M20 + 1) × Fin (2 * K.M20 + 1),
        ((In2 K P X Gn Vl obs).a20Law K a : ℂ) *
          MvPolynomial.aeval (PhiIn.evalAt u z v) ((In2 K P X Gn Vl obs).phiPoly K tt p η a v))
      (Hid2.muPhi2 K P X))
    (hsimp : Vals2.PathSimple P p.1) (hcode : Vals2.Z12CodeAt K P X Vl p (univ2 K Gn t)) :
    (In2 K P X Gn Vl obs).phi K tt ext p u z v = phiD K P X Gn Vl obs tt ext p u z v := by
  rw [phi2_z12_integrated K hK P X hℓ Gn Vl obs tt ext p u z v hint]
  exact phiW_congr K P X Gn Vl obs _ _ tt ext p u z v fun η R D hR hD hv =>
    have hdis := valid_z12_disjoint K P X Gn Vl obs tt p η hR hD hv hsimp hcode
    z12Avg_eq_zDirect K X Vl hK hℓ p η hdis.1 hdis.2.1 hdis.2.2

/-- **Target LAYOUT-h₀** (assembled): every vertex of a last piece of the layout of a 4-balanced `T⁰`
at the block constants of `PhiConst2` lies within depth `< h₀ = B_last + 1` of its root (G9's
`h₀ ≤ B_last + 1`; LAYOUT L1). -/
theorem layout_last_h0 (K : PhiConst2) (hK : K.Ok) {n : ℕ} {T0 : Probe2Layout.PTree n}
    (hbal : Probe2Layout.PTree.Balanced 4 T0) {p : List (Fin (n + 1))}
    (hp : (p, Probe2Layout.PieceKind.last) ∈ Layout2.layoutT0 K.Lblk K.bblk T0)
    {s : Probe2Layout.PTree n} (hs : T0.sub p = some s) : s.mx < K.h0 := by
  have h1 := layoutT0_last_le hK.2.1 hbal hp hs
  have h2 := hK.2.2.1
  unfold PhiConst2.h0
  omega

end Targets

end CritFPTAS.SC.Phi
