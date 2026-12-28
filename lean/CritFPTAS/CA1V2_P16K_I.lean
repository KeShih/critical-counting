import CritFPTAS.CA1V2_P16_core
import CritFPTAS.CA1V2_P16_alt_agy_W2_Sites

/-!
# P16K-I. The pieces of `altCore.FineCoreInterior` (p16k-freeze, 2026-12-26)

reports/P16K-pieces.md (statements, SHA-256, truth checks); reports/P16-core-report.md;
reports/P16K-plan.md §4; proof sources combination.md §§1–3, ties.md (M2)–(M3),
words.md:136–140 ((W2): factorization of histories and coefficients).

## The concrete component system (§1, definitions only)

All data below are fixed Lean definitions at one `(hd, Q, ε, h, p, x, w)`; the weights also
depend on `(η, a, u, z, v, θ)`. `C₀ = D8.placements L₀ p x w`.

* **Sites.** Time sites `Fibre.footprint` (`fp`) and matrix output darts `altAgy.matDarts`
  (`dts`): agy's `Site' = Fin (t+1) ⊕ D8.Dart x`, footprint `altAgy.footprint'`.
* **Optional = `altAgy.isOpt`** (directional, no emissions, unmarked, `.z4`-free).
* **Links.** `Linked c₁ c₂`: Site'-footprints meet, or one side `Reads` the other (a `.z4` row
  of one side has a root at which an emission of the other side has nonzero `D8.massAt`).
  This is the reader–emitter coupling of P16-core-report §1, made part of the cluster relation.
* **Components** `Comp`: indices `j` of `C₀` whose placement is nonempty, not optional and
  `LinkConnected` (no split into two nonempty unlinked parts). Marks, singleton marks and the
  permanent signature are read off `Copies.label`/`Copies.signature` of `j`.
* **Envelope** `WC γ = ‖raw γ‖ · e^{δK |fp γ|} · 2^{|dts γ|}`, `δK = ηE = min (τ.η/2) (small / 2)`
  (D0's source constants).
* **Classes** `clsC D k`: all component sets with pairwise disjoint marks and signatures,
  signature union `D`, key `keyOf ρ = k`, and `Allows k` read off the components (so every
  `FineSys` field except `dom` holds by construction; `clsC` may contain unrealized sets, which
  only enlarges the right side of `dom`).
* **Required configurations** `reqIdx D k`: indices of class `(D, k)` whose placement is
  `PureReq` (no nonempty optional sub-placement Site'-disjoint from the rest).
* **Dart-avoiding optional gas** `optAvoid E U`: optional placements with time footprint in
  `U` and no matrix output dart in `E` (`optAvoid ∅ = Fibre.optional` by agy's
  `optional_eq_isOpt`).

## The pieces (§2, named `Prop`s; none is proved here)

* `P1a` (structural (W2), required/optional): `Fibre.restrict D k S =
  Σ_{i ∈ reqIdx D k, fp i ⊆ S} raw i · optAvoid (dts i) (S \ fp i)`.
* `P1b` (structural (W2), components and multiplicities): every required configuration maps
  injectively to a component set in `clsC D k` with `‖raw‖ ≤ Π ‖raw γ‖` and subadditive time
  footprints and darts.
* `P2` (dart envelope): `cost(Z, optAvoid E, δK) ≤ 2^{|E|}`.
* `P3` (R5 at components): `∃ r, exponent(Z, δK) + unmarkedC ≤ linear + χℰ/2 + log B₀`;
  optional split `P3a` (optional gas absorbed by the predictor, `≤ linear + χℰ/4`) and `P3b`
  (unmarked components `≤ χℰ/4 + log B₀`), `p3_of_split`.
* `P4` (R2 at components): `Σ_j markedAtC j ² ≤ (C_PI ρu)² ℰ`.

## Proved (§3)

* `fineSys_dom`: `P1a`, `P1b`, `P2` give `FineSys.dom` for the concrete system
  (via `altCore.cost_le_cond` with the touched family `required Z (optAvoid E)`).
* `sysOf`, `sysOf_unmarked`, `sysOf_markedAt`: the concrete `altCore.Fine` system.
* **`fineCoreInterior_of_pieces`**: `P1a → P1b → P2 → P3 → P4 → ∀ …, OK … →
  FineCoreInterior hd Q ε h p x (C_PI hd ε h)`; `fineCoreInterior_of_pieces'` with `P3a, P3b`.

No `sorry`, no new axioms. Hypotheses of the assembly: exactly `P1a, P1b, P2, P3, P4`.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K
open Finset MeasureTheory AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words Predict P16
open Classical

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

/-! ## 1. The concrete component system -/

section Defs
variable {d m : ℕ}

/-- The (B21) support rate: D0's enlargement rate `ηE = min (τ.η / 2) (small / 65536)` of the source
constants, the rate at which D0's activity (hence the tube) is calibrated; it is at most the
(B30) required-support price `τ.η` (combination.md:85, :97). -/
def δK (hd : 2 ≤ d) (ε : ℝ) (h : 0 < ε) : ℝ := (D0.source hd ε h (D0.tolerance hd ε h)).ηE

theorem δK_pos (hd : 2 ≤ d) (ε : ℝ) (h : 0 < ε) : 0 < δK hd ε h :=
  (D0.source_ok hd ε h _ (D0.tolerance_pos hd ε h)).2.2.2.2.1

/-- **Reading link**: a `.z4` row of `c₁` has a root at which an emission of `c₂` has nonzero
mass (`D8.massAt`; the only coupling of `D8.stoppedProb` to other parts, through
`P7.deliveries`). -/
def Reads (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (x : Instc d)
    (w : Word d x.t) (c₁ c₂ : List (Part d x.t)) : Prop :=
  ∃ e ∈ P7.ordered x c₁, e.2.1.term = .z4 ∧
    ∃ zz ∈ D8.roots (plan hd Q ε h) x (P7.ask x w hd e), ∃ lab ∈ P7.deliveries x w c₂,
      D8.massAt (plan hd Q ε h) x (P7.ask x w hd e) zz lab ≠ 0

/-- **Linked**: the Site' footprints (time sites and matrix output darts) meet, or one side
reads the other. -/
def Linked (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (x : Instc d)
    (w : Word d x.t) (c₁ c₂ : List (Part d x.t)) : Prop :=
  ¬ Disjoint (altAgy.footprint' (plan hd Q ε h) x c₁) (altAgy.footprint' (plan hd Q ε h) x c₂) ∨
    Reads hd Q ε h x w c₁ c₂ ∨ Reads hd Q ε h x w c₂ c₁

/-- No split of `c` (up to order) into two nonempty unlinked sub-placements. -/
def LinkConnected (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (x : Instc d)
    (w : Word d x.t) (c : List (Part d x.t)) : Prop :=
  ∀ c₁ c₂ : List (Part d x.t), c.Perm (c₁ ++ c₂) → c₁ ≠ [] → c₂ ≠ [] →
    Linked hd Q ε h x w c₁ c₂

/-- A **required component**: nonempty, not optional, link-connected. -/
def IsComp (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d)
    (w : Word d x.t) (c : List (Part d x.t)) : Prop :=
  c ≠ [] ∧ ¬ altAgy.isOpt (plan hd Q ε h) p x c ∧ LinkConnected hd Q ε h x w c

/-- A **required configuration**: no nonempty optional sub-placement is Site'-disjoint from
the rest. -/
def PureReq (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d)
    (c : List (Part d x.t)) : Prop :=
  ∀ c₁ c₂ : List (Part d x.t), c.Perm (c₁ ++ c₂) → c₂ ≠ [] →
    altAgy.isOpt (plan hd Q ε h) p x c₂ →
    ¬ Disjoint (altAgy.footprint' (plan hd Q ε h) x c₁) (altAgy.footprint' (plan hd Q ε h) x c₂)

/-- The components: indices of `D8.placements` carrying a required component. -/
abbrev Comp (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d)
    (w : Word d x.t) :=
  {j : Fin (D8.placements (plan hd Q ε h) p x w).length //
    IsComp hd Q ε h p x w ((D8.placements (plan hd Q ε h) p x w).get j)}

/-- Time footprint of a placement index. -/
def fp (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d)
    (w : Word d x.t) (i : Fin (D8.placements (plan hd Q ε h) p x w).length) :
    Finset (Fin (x.t + 1)) :=
  Fibre.footprint (plan hd Q ε h) ((D8.placements (plan hd Q ε h) p x w).get i)

/-- Matrix output darts of a placement index. -/
def dts (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d)
    (w : Word d x.t) (i : Fin (D8.placements (plan hd Q ε h) p x w).length) :
    Finset (D8.Dart x) :=
  altAgy.matDarts x ((D8.placements (plan hd Q ε h) p x w).get i)

section Comp
variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d)
  (w : Word d x.t)

/-- Free marked times of a component (support of its key). -/
def marksC (γ : Comp hd Q ε h p x w) : Finset (Fin x.t) :=
  univ.filter fun j => Copies.label hd Q ε h p x w γ.1 j ≠ []

/-- Free times carrying exactly one label. -/
def singlesC (γ : Comp hd Q ε h p x w) : Finset (Fin x.t) :=
  univ.filter fun j => (Copies.label hd Q ε h p x w γ.1 j).length = 1

/-- Permanent signature of a component. -/
def sigC (γ : Comp hd Q ε h p x w) : Finset ℕ :=
  (Copies.signature hd Q ε h p x w γ.1).val

/-- The key of a component set (concatenated labels). -/
def keyOf (ρ : Finset (Comp hd Q ε h p x w)) : Copies.Key d x.t :=
  fun j => (ρ.toList.map fun γ => Copies.label hd Q ε h p x w γ.1 j).flatten

/-- **The component configurations of a class** `(D, k)`: pairwise disjoint marks and
signatures, signature union `D`, key `k`, and `Allows k` read off the components. -/
def clsC (D : Witness.Sig (permBare x.P w)) (k : Copies.Key d x.t) :
    Finset (Finset (Comp hd Q ε h p x w)) :=
  univ.filter fun ρ =>
    (∀ γ ∈ ρ, ∀ γ' ∈ ρ, γ ≠ γ' →
      Disjoint (marksC hd Q ε h p x w γ) (marksC hd Q ε h p x w γ') ∧
        Disjoint (sigC hd Q ε h p x w γ) (sigC hd Q ε h p x w γ')) ∧
    D.val = ρ.biUnion (sigC hd Q ε h p x w) ∧
    k = keyOf hd Q ε h p x w ρ ∧
    ∀ J, Copies.Allows x.P w k J ↔
      (ρ.biUnion (singlesC hd Q ε h p x w) ⊆ J ∧ J ⊆ ρ.biUnion (marksC hd Q ε h p x w))

/-- **The required configurations of a class**: placements of label `k` and signature `D`
with no separable optional sub-placement. -/
def reqIdx (D : Witness.Sig (permBare x.P w)) (k : Copies.Key d x.t) :
    Finset (Fin (D8.placements (plan hd Q ε h) p x w).length) :=
  univ.filter fun i => Copies.label hd Q ε h p x w i = k ∧
    Copies.signature hd Q ε h p x w i = D ∧
    PureReq hd Q ε h p x ((D8.placements (plan hd Q ε h) p x w).get i)

variable (η : D6.Sample (plan hd Q ε h) p x) (a : D7.Cover (plan hd Q ε h) p x) (u : U3)
  (z v : ℂ) (θ : Fin x.t → Fin m)

/-- **The component envelope**: the exact D8 weight, the support price `e^{δK |fp|}` and a
fixed price `2` per matrix output dart (paid by `P2`). -/
def WC (γ : Comp hd Q ε h p x w) : ℝ :=
  ‖Fibre.raw hd Q ε h p x w η a u z v θ γ.1‖ *
    Real.exp (δK hd ε h * ((fp hd Q ε h p x w γ.1).card : ℝ)) *
      2 ^ (dts hd Q ε h p x w γ.1).card

theorem WC_nonneg (γ : Comp hd Q ε h p x w) : 0 ≤ WC hd Q ε h p x w η a u z v θ γ := by
  unfold WC
  positivity

/-- **The optional gas avoiding the darts `E`** (the conditional optional gas of (W2′)). -/
def optAvoid (E : Finset (D8.Dart x)) (U : Finset (Fin (x.t + 1))) : ℂ :=
  ∑ i ∈ univ.filter (fun i : Fin (D8.placements (plan hd Q ε h) p x w).length =>
      altAgy.isOpt (plan hd Q ε h) p x ((D8.placements (plan hd Q ε h) p x w).get i) ∧
        fp hd Q ε h p x w i ⊆ U ∧ Disjoint (dts hd Q ε h p x w i) E),
    Fibre.raw hd Q ε h p x w η a u z v θ i

/-- The unmarked component sum (R5 load), as `FineSys.unmarked`. -/
def unmarkedC (c : ℝ) : ℝ :=
  ∑ γ : Comp hd Q ε h p x w, if singlesC hd Q ε h p x w γ = ∅ then
    WC hd Q ε h p x w η a u z v θ γ * c ^ (sigC hd Q ε h p x w γ).card else 0

/-- The component sum marked at `j` (R2 load), as `FineSys.markedAt`. -/
def markedAtC (c : ℝ) (j : Fin x.t) : ℝ :=
  ∑ γ : Comp hd Q ε h p x w, ∑ A : Finset (Fin x.t),
    if j ∈ A ∧ singlesC hd Q ε h p x w γ ⊆ A ∧ A ⊆ marksC hd Q ε h p x w γ then
      WC hd Q ε h p x w η a u z v θ γ * c ^ (sigC hd Q ε h p x w γ).card else 0

end Comp

/-- The score `ℰ` of the target (`altCore` notation `E₀`). -/
abbrev scoreE (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d)
    (w : Word d x.t) (η : D6.Sample (plan hd Q ε h) p x) (a : D7.Cover (plan hd Q ε h) p x) :
    ℝ :=
  scoreB26 (D6.Grid (plan hd Q ε h) p x) x.P (D6.hidden x (plan hd Q ε h) p)
    (pay hd Q ε h p x (altAgy.euStatic hd Q ε h p x)) (D0.obstacle hd ε) w η a

end Defs

/-! ## 2. The pieces -/

/-- **(P1a) Structural (W2), required/optional.** Each class sum is the sum over its required
configurations of the configuration weight times the optional gas on the complement of its
time footprint avoiding its matrix output darts (words.md:136–140, combination.md:38). -/
def P1a : Prop :=
  ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d),
  OK (plan hd Q ε h).K ε p x → (plan hd Q ε h).block.g < x.t → x.t < x.P.S.card →
  ∀ w : Word d x.t, x.P.live w → maskBare x.P x.n x.T w ≠ 0 →
  ∀ η : D6.Sample (plan hd Q ε h) p x, η.1 ∈ indepSets x.P.G x.P.S →
  ∀ (a : D7.Cover (plan hd Q ε h) p x) (u : U3) (z v : ℂ) (θ : Fin x.t → Fin m)
    (D : Witness.Sig (permBare x.P w)) (k : Copies.Key d x.t) (S : Finset (Fin (x.t + 1))),
    Fibre.restrict hd Q ε h p x w η a u z v θ D k S =
      ∑ i ∈ (reqIdx hd Q ε h p x w D k).filter (fun i => fp hd Q ε h p x w i ⊆ S),
        Fibre.raw hd Q ε h p x w η a u z v θ i *
          optAvoid hd Q ε h p x w η a u z v θ (dts hd Q ε h p x w i) (S \ fp hd Q ε h p x w i)

/-- **(P1b) Structural (W2), components and multiplicities.** Every required configuration of
a class maps injectively to a component configuration of the class, with its weight at most the
product of the component weights and subadditive time footprints and darts. -/
def P1b : Prop :=
  ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d),
  OK (plan hd Q ε h).K ε p x → (plan hd Q ε h).block.g < x.t → x.t < x.P.S.card →
  ∀ w : Word d x.t, x.P.live w → maskBare x.P x.n x.T w ≠ 0 →
  ∀ η : D6.Sample (plan hd Q ε h) p x, η.1 ∈ indepSets x.P.G x.P.S →
  ∀ (a : D7.Cover (plan hd Q ε h) p x) (u : U3) (z v : ℂ) (θ : Fin x.t → Fin m)
    (D : Witness.Sig (permBare x.P w)) (k : Copies.Key d x.t),
  ∃ dec : Fin (D8.placements (plan hd Q ε h) p x w).length → Finset (Comp hd Q ε h p x w),
    Set.InjOn dec ↑(reqIdx hd Q ε h p x w D k) ∧
    ∀ i ∈ reqIdx hd Q ε h p x w D k, dec i ∈ clsC hd Q ε h p x w D k ∧
      ‖Fibre.raw hd Q ε h p x w η a u z v θ i‖ ≤
        ∏ γ ∈ dec i, ‖Fibre.raw hd Q ε h p x w η a u z v θ γ.1‖ ∧
      (fp hd Q ε h p x w i).card ≤ ∑ γ ∈ dec i, (fp hd Q ε h p x w γ.1).card ∧
      (dts hd Q ε h p x w i).card ≤ ∑ γ ∈ dec i, (dts hd Q ε h p x w γ.1).card

/-- **(P2) The dart envelope.** Removing the optional placements that use any dart of `E`
costs at most `2` per dart, relative to the fixed optional gas, at the support rate `δK`. -/
def P2 : Prop :=
  ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d),
  OK (plan hd Q ε h).K ε p x → (plan hd Q ε h).block.g < x.t → x.t < x.P.S.card →
  ∀ u : U3, u ≠ 0 → (∀ j, ‖u j‖ ≤ (plan hd Q ε h).K.ρu) →
  ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ Real.exp (plan hd Q ε h).K.ν →
  ∀ v ∈ InterpLog.tube (plan hd Q ε h).K.rv,
  ∀ w : Word d x.t, x.P.live w → maskBare x.P x.n x.T w ≠ 0 →
  ∀ η : D6.Sample (plan hd Q ε h) p x, η.1 ∈ indepSets x.P.G x.P.S →
  ∀ (a : D7.Cover (plan hd Q ε h) p x) (θ : Fin x.t → Fin m) (E : Finset (D8.Dart x)),
    Connected.cost (Fibre.optional hd Q ε h p x w η a u z v θ)
      (optAvoid hd Q ε h p x w η a u z v θ E) (δK hd ε h) ≤ 2 ^ E.card

/-- **(P3) R5 at components.** One predictor input for all words, samples, covers and orders:
the optional exponent at `δK` plus the unmarked component sum (priced `cperm` per permanent
site) is at most the linear predictor sum plus `χℰ/2 + log B₀`. -/
def P3 : Prop :=
  ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d),
  OK (plan hd Q ε h).K ε p x → (plan hd Q ε h).block.g < x.t → x.t < x.P.S.card →
  (∃ w : Word d x.t, x.P.live w ∧ maskBare x.P x.n x.T w ≠ 0) →
  ∀ u : U3, u ≠ 0 → (∀ j, ‖u j‖ ≤ (plan hd Q ε h).K.ρu) →
  ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ Real.exp (plan hd Q ε h).K.ν →
  ∀ v ∈ InterpLog.tube (plan hd Q ε h).K.rv,
  ∃ r : Input hd Q ε h p x,
  ∀ w : Word d x.t, x.P.live w → maskBare x.P x.n x.T w ≠ 0 →
  ∀ η : D6.Sample (plan hd Q ε h) p x, η.1 ∈ indepSets x.P.G x.P.S →
  ∀ (a : D7.Cover (plan hd Q ε h) p x) (θ : Fin x.t → Fin m),
    Connected.exponent (Fibre.optional hd Q ε h p x w η a u z v θ) (δK hd ε h) +
        unmarkedC hd Q ε h p x w η a u z v θ (altCore.cperm hd ε h) ≤
      linear (play hd Q ε h p x (altAgy.euStatic hd Q ε h p x) r
          (Score.view hd Q ε h p x η) a u z v) w +
        (D0.tolerance hd ε h).χ * scoreE hd Q ε h p x w η a / 2 + Real.log (D0.base0 hd ε h)

/-- **(P3a) The optional gas and the predictor** (combination.md §2.2, (B27)–(B29)): one
predictor input absorbs the first-order optional sum; the rest of the optional exponent at
`δK` is at most `χℰ/4`. -/
def P3a : Prop :=
  ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d),
  OK (plan hd Q ε h).K ε p x → (plan hd Q ε h).block.g < x.t → x.t < x.P.S.card →
  (∃ w : Word d x.t, x.P.live w ∧ maskBare x.P x.n x.T w ≠ 0) →
  ∀ u : U3, u ≠ 0 → (∀ j, ‖u j‖ ≤ (plan hd Q ε h).K.ρu) →
  ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ Real.exp (plan hd Q ε h).K.ν →
  ∀ v ∈ InterpLog.tube (plan hd Q ε h).K.rv,
  ∃ r : Input hd Q ε h p x,
  ∀ w : Word d x.t, x.P.live w → maskBare x.P x.n x.T w ≠ 0 →
  ∀ η : D6.Sample (plan hd Q ε h) p x, η.1 ∈ indepSets x.P.G x.P.S →
  ∀ (a : D7.Cover (plan hd Q ε h) p x) (θ : Fin x.t → Fin m),
    Connected.exponent (Fibre.optional hd Q ε h p x w η a u z v θ) (δK hd ε h) ≤
      linear (play hd Q ε h p x (altAgy.euStatic hd Q ε h p x) r
          (Score.view hd Q ε h p x η) a u z v) w +
        (D0.tolerance hd ε h).χ * scoreE hd Q ε h p x w η a / 4

/-- **(P3b) The unmarked components** (ties.md (M2), combination.md §3): the unmarked
component sum, priced `cperm` per permanent site, is at most `χℰ/4 + log B₀`. -/
def P3b : Prop :=
  ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d),
  OK (plan hd Q ε h).K ε p x → (plan hd Q ε h).block.g < x.t → x.t < x.P.S.card →
  ∀ u : U3, u ≠ 0 → (∀ j, ‖u j‖ ≤ (plan hd Q ε h).K.ρu) →
  ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ Real.exp (plan hd Q ε h).K.ν →
  ∀ v ∈ InterpLog.tube (plan hd Q ε h).K.rv,
  ∀ w : Word d x.t, x.P.live w → maskBare x.P x.n x.T w ≠ 0 →
  ∀ η : D6.Sample (plan hd Q ε h) p x, η.1 ∈ indepSets x.P.G x.P.S →
  ∀ (a : D7.Cover (plan hd Q ε h) p x) (θ : Fin x.t → Fin m),
    unmarkedC hd Q ε h p x w η a u z v θ (altCore.cperm hd ε h) ≤
      (D0.tolerance hd ε h).χ * scoreE hd Q ε h p x w η a / 4 + Real.log (D0.base0 hd ε h)

/-- **(P4) R2 at components** (ties.md (M3), words.md (W3)): the squared component loads
marked at each free time, priced `cperm` per permanent site, total at most `(C_PI ρu)² ℰ`. -/
def P4 : Prop :=
  ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d),
  OK (plan hd Q ε h).K ε p x → (plan hd Q ε h).block.g < x.t → x.t < x.P.S.card →
  ∀ u : U3, u ≠ 0 → (∀ j, ‖u j‖ ≤ (plan hd Q ε h).K.ρu) →
  ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ Real.exp (plan hd Q ε h).K.ν →
  ∀ v ∈ InterpLog.tube (plan hd Q ε h).K.rv,
  ∀ w : Word d x.t, x.P.live w → maskBare x.P x.n x.T w ≠ 0 →
  ∀ η : D6.Sample (plan hd Q ε h) p x, η.1 ∈ indepSets x.P.G x.P.S →
  ∀ (a : D7.Cover (plan hd Q ε h) p x) (θ : Fin x.t → Fin m),
    ∑ j, markedAtC hd Q ε h p x w η a u z v θ (altCore.cperm hd ε h) j ^ 2 ≤
      (altOpusPI.C_PI hd ε h * (plan hd Q ε h).K.ρu) ^ 2 * scoreE hd Q ε h p x w η a

/-- The split of (P3). -/
theorem p3_of_split (h3a : P3a) (h3b : P3b) : P3 := by
  intro d m hd Q ε h p x hx ht hn hex u hu hu' z hz hz' v hv
  obtain ⟨r, hr⟩ := h3a hd Q ε h p x hx ht hn hex u hu hu' z hz hz' v hv
  refine ⟨r, fun w hw hm η hη a θ => ?_⟩
  have h1 := hr w hw hm η hη a θ
  have h2 := h3b hd Q ε h p x hx ht hn u hu hu' z hz hz' v hv w hw hm η hη a θ
  linarith

/-! ## 2b. Sanity checks of the definitions (proved) -/

section Sanity
variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par)
  (x : Instc d) (w : Word d x.t) (η : D6.Sample (plan hd Q ε h) p x)
  (a : D7.Cover (plan hd Q ε h) p x) (u : U3) (z v : ℂ) (θ : Fin x.t → Fin m)

/-- `optAvoid ∅` is the fixed optional gas (agy's `optional_eq_isOpt`). -/
theorem optAvoid_empty (hx : OK (plan hd Q ε h).K ε p x) (hw : x.P.live w)
    (U : Finset (Fin (x.t + 1))) :
    optAvoid hd Q ε h p x w η a u z v θ ∅ U = Fibre.optional hd Q ε h p x w η a u z v θ U := by
  rw [altAgy.optional_eq_isOpt hd Q ε h p x w η a u z v θ hx hw U]
  unfold optAvoid fp
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext i
  simp only [mem_filter, mem_univ, true_and, disjoint_empty_right, and_true]

/-- (P2) holds at `E = ∅`: the conditional gas with no dart removed costs exactly one. -/
theorem p2_empty (hx : OK (plan hd Q ε h).K ε p x) (hw : x.P.live w) (δ : ℝ) :
    Connected.cost (Fibre.optional hd Q ε h p x w η a u z v θ)
      (optAvoid hd Q ε h p x w η a u z v θ ∅) δ ≤ 2 ^ (∅ : Finset (D8.Dart x)).card := by
  have he : optAvoid hd Q ε h p x w η a u z v θ ∅ = Fibre.optional hd Q ε h p x w η a u z v θ :=
    funext (optAvoid_empty hd Q ε h p x w η a u z v θ hx hw)
  rw [he, altOpusPI.Decomp.cost_self _ (Fibre.background hd Q ε h p x w η a u z v θ hx hw)]
  simp

end Sanity

/-! ## 3. The assembly -/

/-- An injective reindexing of a nonnegative sum into a larger index set. -/
theorem sum_le_of_injOn {α β : Type} {s : Finset α} {T : Finset β} {dec : α → β}
    {f : β → ℝ} (hinj : Set.InjOn dec ↑s) (hmem : ∀ i ∈ s, dec i ∈ T)
    (hf : ∀ b ∈ T, 0 ≤ f b) : ∑ i ∈ s, f (dec i) ≤ ∑ b ∈ T, f b := by
  rw [← Finset.sum_image hinj]
  refine sum_le_sum_of_subset_of_nonneg (fun b hb => ?_) (fun b hb _ => hf b hb)
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hb
  exact hmem i hi

/-- **(W2′) with the touched family of all subsets**: under the conditional form, the cost
is at most the required weights with their support price times the conditional costs
(`altCore.cost_le_cond` with `t ρ = univ`, `G ρ T = T`, `v ρ = required Z (Zc ρ)`). -/
theorem cost_le_condCost {ι R : Type} [Fintype ι] [DecidableEq ι] [DecidableEq R]
    {s : Finset R} {F : R → Finset ι} {w : R → ℂ} {Zc : R → Finset ι → ℂ}
    {A Z : Finset ι → ℂ} (hZ : Z ∅ = 1) (hA : altCore.CondForm s F w Zc A) (δ : ℝ) :
    Connected.cost Z A δ ≤
      ∑ ρ ∈ s, ‖w ρ‖ * Real.exp (δ * ((F ρ).card : ℝ)) * Connected.cost Z (Zc ρ) δ := by
  have hZc : ∀ ρ ∈ s, altOpusPI.Decomp.HardCoreForm (univ : Finset (Finset ι)) (fun T => T)
      (Connected.required Z (Zc ρ)) Z (Zc ρ) := by
    intro ρ _ S
    rw [Connected.separate Z (Zc ρ) hZ S]
    have hp : (univ : Finset (Finset ι)).filter (fun T => T ⊆ S) = S.powerset := by
      ext T
      simp
    rw [hp]
  exact altCore.cost_le_cond (t := fun _ => (univ : Finset (Finset ι))) (G := fun _ T => T)
    hZ hA hZc δ

/-- One term of `dom`: weight, support price and dart price of a configuration against the
product of its component envelopes. -/
theorem term_le {κ : Type} (s : Finset κ) {δ rw cst : ℝ} {f e : ℕ} {rγ : κ → ℝ}
    {fγ eγ : κ → ℕ} (hδ : 0 ≤ δ) (hr : rw ≤ ∏ γ ∈ s, rγ γ) (hrγ : ∀ γ, 0 ≤ rγ γ)
    (hf : f ≤ ∑ γ ∈ s, fγ γ) (he : e ≤ ∑ γ ∈ s, eγ γ) (hc : cst ≤ 2 ^ e) (hc0 : 0 ≤ cst) :
    rw * Real.exp (δ * (f : ℝ)) * cst ≤
      ∏ γ ∈ s, (rγ γ * Real.exp (δ * (fγ γ : ℝ)) * 2 ^ eγ γ) := by
  rw [prod_mul_distrib, prod_mul_distrib, ← Real.exp_sum, ← Finset.mul_sum,
    prod_pow_eq_pow_sum]
  have hP1 : 0 ≤ ∏ γ ∈ s, rγ γ := prod_nonneg fun γ _ => hrγ γ
  have hexp : Real.exp (δ * (f : ℝ)) ≤ Real.exp (δ * ∑ γ ∈ s, (fγ γ : ℝ)) := by
    refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ hδ)
    exact_mod_cast hf
  have h2 : cst ≤ (2 : ℝ) ^ (∑ γ ∈ s, eγ γ) :=
    hc.trans (pow_le_pow_right₀ (by norm_num) he)
  have hrw : rw * Real.exp (δ * (f : ℝ)) ≤
      (∏ γ ∈ s, rγ γ) * Real.exp (δ * ∑ γ ∈ s, (fγ γ : ℝ)) :=
    mul_le_mul hr hexp (Real.exp_pos _).le hP1
  calc rw * Real.exp (δ * (f : ℝ)) * cst
      ≤ (∏ γ ∈ s, rγ γ) * Real.exp (δ * ∑ γ ∈ s, (fγ γ : ℝ)) * cst :=
        mul_le_mul_of_nonneg_right hrw hc0
    _ ≤ (∏ γ ∈ s, rγ γ) * Real.exp (δ * ∑ γ ∈ s, (fγ γ : ℝ)) * 2 ^ (∑ γ ∈ s, eγ γ) :=
        mul_le_mul_of_nonneg_left h2 (mul_nonneg hP1 (Real.exp_pos _).le)

section Assembly
variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par)
  (x : Instc d)

/-- **`FineSys.dom` for the concrete system from `P1a`, `P1b`, `P2`.** -/
theorem fineSys_dom (h1a : P1a) (h1b : P1b) (h2 : P2) (hx : OK (plan hd Q ε h).K ε p x)
    (ht : (plan hd Q ε h).block.g < x.t) (hn : x.t < x.P.S.card)
    {u : U3} (hu : u ≠ 0) (hu' : ∀ j, ‖u j‖ ≤ (plan hd Q ε h).K.ρu)
    {z : ℂ} (hz : z ≠ 0) (hz' : ‖z‖ ≤ Real.exp (plan hd Q ε h).K.ν)
    {v : ℂ} (hv : v ∈ InterpLog.tube (plan hd Q ε h).K.rv)
    {w : Word d x.t} (hw : x.P.live w) (hm : maskBare x.P x.n x.T w ≠ 0)
    {η : D6.Sample (plan hd Q ε h) p x} (hη : η.1 ∈ indepSets x.P.G x.P.S)
    (a : D7.Cover (plan hd Q ε h) p x) (θ : Fin x.t → Fin m)
    (D : Witness.Sig (permBare x.P w)) (k : Copies.Key d x.t) :
    Connected.cost (Fibre.optional hd Q ε h p x w η a u z v θ)
        (Fibre.restrict hd Q ε h p x w η a u z v θ D k) (δK hd ε h) ≤
      ∑ ρ ∈ clsC hd Q ε h p x w D k, ∏ γ ∈ ρ, WC hd Q ε h p x w η a u z v θ γ := by
  have hZ := Fibre.background hd Q ε h p x w η a u z v θ hx hw
  have hA : altCore.CondForm (reqIdx hd Q ε h p x w D k) (fp hd Q ε h p x w)
      (Fibre.raw hd Q ε h p x w η a u z v θ)
      (fun i => optAvoid hd Q ε h p x w η a u z v θ (dts hd Q ε h p x w i))
      (Fibre.restrict hd Q ε h p x w η a u z v θ D k) := fun S =>
    h1a hd Q ε h p x hx ht hn w hw hm η hη a u z v θ D k S
  obtain ⟨dec, hinj, hdec⟩ := h1b hd Q ε h p x hx ht hn w hw hm η hη a u z v θ D k
  refine (cost_le_condCost hZ hA (δK hd ε h)).trans ((sum_le_sum fun i hi => ?_).trans
    (sum_le_of_injOn hinj (fun i hi => (hdec i hi).1)
      (fun ρ _ => prod_nonneg fun γ _ => WC_nonneg hd Q ε h p x w η a u z v θ γ)))
  obtain ⟨-, hr, hf, hd'⟩ := hdec i hi
  exact term_le (dec i) (δK_pos hd ε h).le hr (fun _ => norm_nonneg _) hf hd'
    (h2 hd Q ε h p x hx ht hn u hu hu' z hz hz' v hv w hw hm η hη a θ _)
    (Connected.cost_nonneg _ _ _)

/-- **The concrete component system** at one `(w, η, a, u, z, v, θ)`, given its `dom`. -/
def sysOf {w : Word d x.t} {η : D6.Sample (plan hd Q ε h) p x} {a : D7.Cover (plan hd Q ε h) p x}
    {u : U3} {z v : ℂ} {θ : Fin x.t → Fin m}
    (hdom : ∀ D k, Connected.cost (Fibre.optional hd Q ε h p x w η a u z v θ)
        (Fibre.restrict hd Q ε h p x w η a u z v θ D k) (δK hd ε h) ≤
      ∑ ρ ∈ clsC hd Q ε h p x w D k, ∏ γ ∈ ρ, WC hd Q ε h p x w η a u z v θ γ) :
    altCore.Fine hd Q ε h p x w η a u z v θ (δK hd ε h) where
  Γ := Comp hd Q ε h p x w
  marks := marksC hd Q ε h p x w
  singles := singlesC hd Q ε h p x w
  sig := sigC hd Q ε h p x w
  W := WC hd Q ε h p x w η a u z v θ
  W_nonneg := WC_nonneg hd Q ε h p x w η a u z v θ
  singles_sub := by
    intro γ j hj
    simp only [singlesC, marksC, mem_filter, mem_univ, true_and] at hj ⊢
    intro he
    rw [he] at hj
    simp at hj
  cls := clsC hd Q ε h p x w
  cls_sep := fun _ _ _ hρ γ hγ γ' hγ' hne => (mem_filter.mp hρ).2.1 γ hγ γ' hγ' hne
  cls_sig := fun _ _ _ hρ => (mem_filter.mp hρ).2.2.1
  cls_allows := fun _ _ _ hρ => (mem_filter.mp hρ).2.2.2.2
  cls_key := fun _ _ _ _ hρ hρ' => (mem_filter.mp hρ).2.2.2.1.trans (mem_filter.mp hρ').2.2.2.1.symm
  dom := hdom

theorem sysOf_unmarked {w : Word d x.t} {η : D6.Sample (plan hd Q ε h) p x}
    {a : D7.Cover (plan hd Q ε h) p x} {u : U3} {z v : ℂ} {θ : Fin x.t → Fin m}
    (hdom : ∀ D k, Connected.cost (Fibre.optional hd Q ε h p x w η a u z v θ)
        (Fibre.restrict hd Q ε h p x w η a u z v θ D k) (δK hd ε h) ≤
      ∑ ρ ∈ clsC hd Q ε h p x w D k, ∏ γ ∈ ρ, WC hd Q ε h p x w η a u z v θ γ) (c : ℝ) :
    (sysOf hd Q ε h p x hdom).unmarked c = unmarkedC hd Q ε h p x w η a u z v θ c := rfl

theorem sysOf_markedAt {w : Word d x.t} {η : D6.Sample (plan hd Q ε h) p x}
    {a : D7.Cover (plan hd Q ε h) p x} {u : U3} {z v : ℂ} {θ : Fin x.t → Fin m}
    (hdom : ∀ D k, Connected.cost (Fibre.optional hd Q ε h p x w η a u z v θ)
        (Fibre.restrict hd Q ε h p x w η a u z v θ D k) (δK hd ε h) ≤
      ∑ ρ ∈ clsC hd Q ε h p x w D k, ∏ γ ∈ ρ, WC hd Q ε h p x w η a u z v θ γ) (c : ℝ)
    (j : Fin x.t) :
    (sysOf hd Q ε h p x hdom).markedAt c j = markedAtC hd Q ε h p x w η a u z v θ c j := rfl

end Assembly

/-- **The interior from the pieces**: `P1a, P1b, P2, P3, P4` give
`FineCoreInterior hd Q ε h p x (C_PI hd ε h)` at every instance with `OK`. -/
theorem fineCoreInterior_of_pieces (h1a : P1a) (h1b : P1b) (h2 : P2) (h3 : P3) (h4 : P4) :
    ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par)
      (x : Instc d), OK (plan hd Q ε h).K ε p x →
        altCore.FineCoreInterior hd Q ε h p x (altOpusPI.C_PI hd ε h) := by
  intro d m hd Q ε h p x hx ht hn hex u hu hu' z hz hz' v hv
  obtain ⟨r, hr⟩ := h3 hd Q ε h p x hx ht hn hex u hu hu' z hz hz' v hv
  refine ⟨r, fun w hw hm η hη a θ => ?_⟩
  have hdom := fineSys_dom hd Q ε h p x h1a h1b h2 hx ht hn hu hu' hz hz' hv hw hm hη a θ
  refine ⟨δK hd ε h, δK_pos hd ε h, sysOf hd Q ε h p x hdom, ?_, ?_⟩
  · rw [sysOf_unmarked]
    exact hr w hw hm η hη a θ
  · simp_rw [sysOf_markedAt]
    exact h4 hd Q ε h p x hx ht hn u hu hu' z hz hz' v hv w hw hm η hη a θ

/-- The same with (P3) split into (P3a) and (P3b). -/
theorem fineCoreInterior_of_pieces' (h1a : P1a) (h1b : P1b) (h2 : P2) (h3a : P3a) (h3b : P3b)
    (h4 : P4) :
    ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par)
      (x : Instc d), OK (plan hd Q ε h).K ε p x →
        altCore.FineCoreInterior hd Q ε h p x (altOpusPI.C_PI hd ε h) :=
  fineCoreInterior_of_pieces h1a h1b h2 (p3_of_split h3a h3b) h4

end CritFPTAS.CA1V2J.P16.P16K
end
