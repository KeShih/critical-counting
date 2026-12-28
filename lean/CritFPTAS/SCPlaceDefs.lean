import CritFPTAS.sncubeFinal
import CritFPTAS.snprobFinal
import CritFPTAS.d6phi3Final
import CritFPTAS.SCCoverDefs
import CritFPTAS.SCStopsDefs
import CritFPTAS.SCShortDefs

/-!
# SC-PLACEMENT: definitions, upstream interfaces, and statement shapes (`SCPlaceDefs`, sorry-free)

Obligation `scplace` = DAG node `SC-PLACEMENT` (`reports/simplify/phase0/CORRECTED-DAG.md:138`).
Design log: `formalization/reports/SCPLACE-design.md`. Source: `proof/placement.md` §§1–4.
v1 (independent statement review 2026-12-25, design log §9): `B21WithRequiredStmt` (degree on the
entire product), `B23ExistsStmt`, `B23OfU1U3Stmt`, `B23OfZ10Stmt` (quantifier order); shared
helpers `bPt_ne_zero`, `div_max_one_eq_inv_mul_min`, `one_le_firstGap`,
`disjoint_forb_iff_lt_firstGap` moved here from the node proofs.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.SCPlace

open Finset Real
open CritFPTAS.SCCube (PlacementSys b20C b24C)
open CritFPTAS.SC.Phi (RowD)

/-! ## 1. Verbatim frozen upstream interfaces (LOCAL_WORKFLOW §4c) -/

/-- Frozen `SC-COVER` `(A20)` exactness (`frozen/sccover/SCCoverDefs.lean:154`, sha256 `ba856154…`). -/
abbrev A20ExactIface : Prop := SC.Cover.A20ExactStmt

/-- Frozen `SC-COVER` termwise `(A20)` price (`frozen/sccover/SCCoverDefs.lean:206`, sha256 `ba856154…`). -/
abbrev PricePlaceIface : Prop := SC.Cover.PricePlaceStmt

/-- Frozen `SC-STOPS` pathwise `(U3)` (`frozen/scstops/SCStopsDefs.lean:546`, sha256 `aac50cc9…`). -/
abbrev U3PathIface (d : ℕ) : Prop := SCStops.U3PathStmt d

/-- Frozen `SC-SHORTENING` `(Z6)` (`frozen/scshort/SCShortDefs.lean:995`, sha256 `859382bd…`). -/
abbrev Z6Iface (n : ℕ) : Prop := SCShort.Z6Stmt n

/-- Frozen `SC-SHORTENING` `(Z10)` (`frozen/scshort/SCShortDefs.lean:1087`, sha256 `859382bd…`). -/
abbrev Z10Iface (n : ℕ) : Prop := SCShort.Z10Stmt n

/-! ## 2. Marker polynomials for `(B21)` (`placement.md:33–45`, FIX-6′) -/

section Markers

variable {Site : Type*} [DecidableEq Site]

/-- The `(B21)` evaluation point `b_i = max(1, α H_i)` as a complex number (`placement.md:38`). -/
def bPt (α : ℝ) (H : Site → ℝ) (i : Site) : ℂ := ((max 1 (α * H i) : ℝ) : ℂ)

/-- The marker point `b_i = max(1, α H_i)` is nonzero (`placement.md:38`). -/
theorem bPt_ne_zero (α : ℝ) (H : Site → ℝ) (i : Site) : bPt α H i ≠ 0 := by
  unfold bPt
  have h1 : (0 : ℝ) < max 1 (α * H i) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  exact_mod_cast h1.ne'

/-- `H / max(1, αH) = α⁻¹ min(1, αH)` for `α > 0`, `H ≥ 0` (`placement.md:45`). -/
theorem div_max_one_eq_inv_mul_min {α x : ℝ} (hα : 0 < α) (hx : 0 ≤ x) :
    x / max 1 (α * x) = α⁻¹ * min 1 (α * x) := by
  rcases le_total (α * x) 1 with h | h
  · rw [max_eq_left h, min_eq_right h, div_one, inv_mul_cancel_left₀ hα.ne']
  · have hxpos : 0 < x := by nlinarith
    rw [max_eq_right h, min_eq_left h, mul_one]
    field_simp [hα.ne', hxpos.ne']

/-- Multi-issuance `(B21)` marker polynomial `c₀ ∏_{j ∈ iss} (u_j + (e_j / b_{s_j}) X_{s_j})` (`placement.md:45`). -/
def markerPoly {Iss : Type*} (α : ℝ) (H : Site → ℝ) (c0 : ℂ) (iss : Finset Iss)
    (siteOf : Iss → Site) (u e : Iss → ℂ) : MvPolynomial Site ℂ :=
  MvPolynomial.C c0 *
    ∏ j ∈ iss, (MvPolynomial.C (u j) +
      MvPolynomial.C (e j / bPt α H (siteOf j)) * MvPolynomial.X (siteOf j))

/-- Deterministic normalized FIX-6′ envelope `‖c₀‖ ∏_{j ∈ iss} (U_j + E_j / α)` (`placement.md:45`). -/
def markerEnv {Iss : Type*} (α : ℝ) (c0 : ℂ) (iss : Finset Iss) (U E : Iss → ℝ) : ℝ :=
  ‖c0‖ * ∏ j ∈ iss, (U j + E j / α)

/-- Atomic marked error monomial `c ∏_{i ∈ E} (X_i / b_i)` (`placement.md:45`; `A6A4-VERDICT` §5.2). -/
def atomicErrPoly (α : ℝ) (H : Site → ℝ) (c : ℂ) (E : Finset Site) : MvPolynomial Site ℂ :=
  MvPolynomial.C c * ∏ i ∈ E, (MvPolynomial.C ((bPt α H i)⁻¹) * MvPolynomial.X i)

/-- Atomic FIX-6′ normalized price `P · α^{-|E|}` (`A6A4-VERDICT` §5.1). -/
def atomicErrEnv (α P : ℝ) (E : Finset Site) : ℝ := P * (α⁻¹) ^ E.card

end Markers

/-! ## 3. `(B22)` windows, choices, base items, and expanded `PlacementSys` (`placement.md:47–61`) -/

/-- `(B22)` support window `[pos + 1, pos + h]` for finite `h`, empty for `none` (`placement.md:59`). -/
def suppWinAlt (pos : ℕ) : Option (ℕ × Bool) → Finset ℕ
  | some (h, _) => Icc (pos + 1) (pos + h)
  | none => ∅

/-- `(B22)` forbidden window: `[pos+1, pos+h-1]` (`+`), `[pos+1, pos+h]` (`-`), `∅` (`none`) (`placement.md:59`). -/
def forbWinAlt (pos : ℕ) : Option (ℕ × Bool) → Finset ℕ
  | some (h, true) => Icc (pos + 1) (pos + h - 1)
  | some (h, false) => Icc (pos + 1) (pos + h)
  | none => ∅

/-- Horizon distance `h` of a `(B22)` choice (`0` for `none`) (`placement.md:59`). -/
def altHor : Option (ℕ × Bool) → ℕ
  | some (h, _) => h
  | none => 0

/-- `suppWinAlt` matches root `SC.Phi.RowD.suppWin` (`SCPhiPlace.lean:189`). -/
theorem suppWinAlt_eq (r : RowD) : suppWinAlt r.pos r.alt = r.suppWin := by
  cases h : r.alt with
  | none => simp [suppWinAlt, RowD.suppWin, h]
  | some p => cases p with | mk a b => simp [suppWinAlt, RowD.suppWin, h]

/-- `forbWinAlt` matches root `SC.Phi.RowD.forbWin` (`SCPhiPlace.lean:194`). -/
theorem forbWinAlt_eq (r : RowD) : forbWinAlt r.pos r.alt = r.forbWin := by
  cases h : r.alt with
  | none => simp [forbWinAlt, RowD.forbWin, h]
  | some p => cases p with | mk a b => cases b <;> simp [forbWinAlt, RowD.forbWin, h]

/-- Every forbidden `(B22)` window lies in its support window (`placement.md:59`). -/
theorem forbWinAlt_subset_suppWinAlt (pos : ℕ) (α : Option (ℕ × Bool)) :
    forbWinAlt pos α ⊆ suppWinAlt pos α := by
  cases α with
  | none => exact Subset.rfl
  | some p =>
    cases p with
    | mk h b =>
      cases b with
      | false => exact Subset.rfl
      | true =>
        intro x hx
        simp only [forbWinAlt, suppWinAlt, mem_Icc] at hx ⊢
        omega

/-- Cardinality of `suppWinAlt` equals `altHor` (`placement.md:59`). -/
theorem card_suppWinAlt (pos : ℕ) (α : Option (ℕ × Bool)) :
    (suppWinAlt pos α).card = altHor α := by
  cases α with
  | none => simp [suppWinAlt, altHor]
  | some p =>
    cases p with
    | mk h b =>
      simp only [suppWinAlt, altHor, Nat.card_Icc]
      omega

/-- First mark gap in `[1, n]` strictly after `pos`, or `n + 1` if none (`placement.md:52`). -/
def firstGap (pos n : ℕ) (M : Finset ℕ) : ℕ :=
  if h : ((Icc 1 n).filter fun g => pos + g ∈ M).Nonempty then
    ((Icc 1 n).filter fun g => pos + g ∈ M).min' h
  else n + 1

/-- `firstGap ≥ 1` (`placement.md:52`). -/
theorem one_le_firstGap (pos n : ℕ) (M : Finset ℕ) : 1 ≤ firstGap pos n M := by
  unfold firstGap
  split_ifs with h
  · exact (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.min'_mem _ h)).1).1
  · omega

/-- No mark in `[pos+1, pos+k]` iff `k < firstGap` (for `k ≤ n`) (`placement.md:51–52`). -/
theorem disjoint_forb_iff_lt_firstGap (pos n : ℕ) (M : Finset ℕ) {k : ℕ} (hk : k ≤ n) :
    Disjoint M (Icc (pos + 1) (pos + k)) ↔ k < firstGap pos n M := by
  unfold firstGap
  split_ifs with h
  · set S := (Icc 1 n).filter fun g => pos + g ∈ M
    set g0 := S.min' h
    have hg0_mem : g0 ∈ S := Finset.min'_mem S h
    have hg0_Icc : 1 ≤ g0 ∧ g0 ≤ n := Finset.mem_Icc.mp (Finset.mem_filter.mp hg0_mem).1
    have hg0_M : pos + g0 ∈ M := (Finset.mem_filter.mp hg0_mem).2
    constructor
    · intro hdis
      by_contra hle
      have hg0k : g0 ≤ k := Nat.le_of_not_lt hle
      have hmem : pos + g0 ∈ Icc (pos + 1) (pos + k) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      exact Finset.disjoint_left.mp hdis hg0_M hmem
    · intro hlt
      rw [Finset.disjoint_left]
      intro x hxM hxIcc
      have hx := Finset.mem_Icc.mp hxIcc
      set g := x - pos
      have hgx : pos + g = x := by omega
      have hgS : g ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hgx ▸ hxM⟩
      have hle : g0 ≤ g := Finset.min'_le S g hgS
      omega
  · constructor
    · intro _; omega
    · intro _
      rw [Finset.disjoint_left]
      intro x hxM hxIcc
      have hx := Finset.mem_Icc.mp hxIcc
      apply h
      refine ⟨x - pos, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩⟩
      have : pos + (x - pos) = x := by omega
      rwa [this]

/-- Short-label coefficient evaluated at the first mark after `pos`, over any `CommRing` (`placement.md:52`). -/
def kAtFirstMark {R : Type*} [CommRing R] (pos n : ℕ) (M : Finset ℕ) (Kf : ℕ → R) (Kinf : R) : R :=
  if firstGap pos n M ≤ n then Kf (firstGap pos n M) else Kinf

/-- All `(B22)` summand choices for horizon `n`: `none` plus `(h, ±)` for `1 ≤ h ≤ n` (`placement.md:59`). -/
def b22Choices (n : ℕ) : Finset (Option (ℕ × Bool)) :=
  insert none ((Icc 1 n).biUnion fun h => {some (h, true), some (h, false)})

/-- Summand weight of a `(B22)` choice: `K(∞)`, `+Δ(h)`, or `-Δ(h)` (`placement.md:55, 59`). -/
def choiceW {R : Type*} [CommRing R] (Kf : ℕ → R) (Kinf : R) : Option (ℕ × Bool) → R
  | none => Kinf
  | some (h, true) => Kf h - Kinf
  | some (h, false) => -(Kf h - Kinf)

/-- Isolated (unpaired) `(B22)` choices for a label given own marks `M`: `none`, or `(g, +)` when `g ≤ n` (`placement.md:61`). -/
def isIsoChoice (pos n : ℕ) (M : Finset ℕ) (α : Option (ℕ × Bool)) : Prop :=
  α = none ∨ (firstGap pos n M ≤ n ∧ α = some (firstGap pos n M, true))

instance instDecIsIsoChoice (pos n : ℕ) (M : Finset ℕ) (α : Option (ℕ × Bool)) :
    Decidable (isIsoChoice pos n M α) := by
  unfold isIsoChoice; infer_instance

/-- Sign-flipping operation on a single `(B22)` choice (`placement.md:61`). -/
def flipChoice : Option (ℕ × Bool) → Option (ℕ × Bool)
  | none => none
  | some (h, b) => some (h, !b)

/-- A base item (optional or required component) before `(B22)` expansion (`placement.md:49–59`). -/
structure BaseItem (R : Type*) [CommRing R] where
  origSupp : Finset ℕ
  origSupp_nonempty : origSupp.Nonempty
  marks : Finset ℕ
  marks_subset : marks ⊆ origSupp
  nLab : ℕ
  labPos : Fin nLab → ℕ
  labHor : Fin nLab → ℕ
  labKf : Fin nLab → ℕ → R
  labKinf : Fin nLab → R
  baseW : R

namespace BaseItem

variable {R : Type*} [CommRing R] (b : BaseItem R)

/-- Enlarged support of a `(B22)` alternative `σ` of `b` (`placement.md:59`). -/
def enlSupp (σ : Fin b.nLab → Option (ℕ × Bool)) : Finset ℕ :=
  b.origSupp ∪ Finset.univ.biUnion fun ℓ => suppWinAlt (b.labPos ℓ) (σ ℓ)

/-- Forbidden mark positions of a `(B22)` alternative `σ` of `b` (`placement.md:59`). -/
def forb (σ : Fin b.nLab → Option (ℕ × Bool)) : Finset ℕ :=
  Finset.univ.biUnion fun ℓ => forbWinAlt (b.labPos ℓ) (σ ℓ)

/-- `origSupp ⊆ enlSupp` (`placement.md:59`). -/
theorem origSupp_subset_enlSupp (σ : Fin b.nLab → Option (ℕ × Bool)) :
    b.origSupp ⊆ b.enlSupp σ := subset_union_left

/-- `marks ⊆ enlSupp` (`placement.md:49, 59`). -/
theorem marks_subset_enlSupp (σ : Fin b.nLab → Option (ℕ × Bool)) :
    b.marks ⊆ b.enlSupp σ := b.marks_subset.trans (b.origSupp_subset_enlSupp σ)

/-- `forb ⊆ enlSupp` (`placement.md:59`). -/
theorem forb_subset_enlSupp (σ : Fin b.nLab → Option (ℕ × Bool)) :
    b.forb σ ⊆ b.enlSupp σ := by
  intro x hx
  obtain ⟨ℓ, _, hℓ⟩ := mem_biUnion.mp hx
  exact mem_union_right _ (mem_biUnion.mpr ⟨ℓ, mem_univ ℓ, forbWinAlt_subset_suppWinAlt _ _ hℓ⟩)

/-- `enlSupp` is always nonempty (`placement.md:7, 59`). -/
theorem enlSupp_nonempty (σ : Fin b.nLab → Option (ℕ × Bool)) :
    (b.enlSupp σ).Nonempty := b.origSupp_nonempty.mono (b.origSupp_subset_enlSupp σ)

/-- Internal `(B22)` admissibility: valid choice range and forbids no own mark (`placement.md:59`). -/
def InternOK (σ : Fin b.nLab → Option (ℕ × Bool)) : Prop :=
  (∀ ℓ, σ ℓ ∈ b22Choices (b.labHor ℓ)) ∧ Disjoint b.marks (b.forb σ)

instance instDecInternOK (σ : Fin b.nLab → Option (ℕ × Bool)) : Decidable (b.InternOK σ) := by
  unfold InternOK; infer_instance

/-- Finite set of all internally valid `(B22)` alternatives of `b` (`placement.md:59`). -/
def internChoices : Finset (Fin b.nLab → Option (ℕ × Bool)) :=
  (Fintype.piFinset fun ℓ => b22Choices (b.labHor ℓ)).filter fun σ => Disjoint b.marks (b.forb σ)

/-- Membership in `internChoices` is `InternOK` (`placement.md:59`). -/
theorem mem_internChoices (σ : Fin b.nLab → Option (ℕ × Bool)) :
    σ ∈ b.internChoices ↔ b.InternOK σ := by
  simp only [internChoices, mem_filter, Fintype.mem_piFinset, InternOK]

instance instFintypeInternOK : Fintype {σ // b.InternOK σ} :=
  Fintype.ofFinset b.internChoices b.mem_internChoices

/-- True weight of `b` in a placement with total mark set `M` (`placement.md:52`). -/
def trueW (M : Finset ℕ) : R :=
  b.baseW * ∏ ℓ : Fin b.nLab, kAtFirstMark (b.labPos ℓ) (b.labHor ℓ) M (b.labKf ℓ) (b.labKinf ℓ)

/-- Alternative weight of `(b, σ)`, independent of other items and walls (`placement.md:59`). -/
def altW (σ : Fin b.nLab → Option (ℕ × Bool)) : R :=
  b.baseW * ∏ ℓ : Fin b.nLab, choiceW (b.labKf ℓ) (b.labKinf ℓ) (σ ℓ)

/-- All-isolated `(B22)` alternative predicate on `b` (`placement.md:61`). -/
def AllIso (σ : Fin b.nLab → Option (ℕ × Bool)) : Prop :=
  ∀ ℓ : Fin b.nLab, isIsoChoice (b.labPos ℓ) (b.labHor ℓ) b.marks (σ ℓ)

instance instDecAllIso (σ : Fin b.nLab → Option (ℕ × Bool)) : Decidable (b.AllIso σ) := by
  unfold AllIso isIsoChoice; infer_instance

end BaseItem

section AltSystem

variable {Opt Req R : Type*} [CommRing R]

/-- Expanded `(B22)` alternative item: a base item paired with an internally valid choice (`placement.md:59`). -/
abbrev AltItem (opt : Opt → BaseItem R) := {p : (c : Opt) × (Fin (opt c).nLab → Option (ℕ × Bool)) // (opt p.1).InternOK p.2}

/-- Fintype instance on `AltItem opt` when `Opt` is finite (`placement.md:59`). -/
def altItemFinset [Fintype Opt] [DecidableEq Opt] (opt : Opt → BaseItem R) :
    Finset ((c : Opt) × (Fin (opt c).nLab → Option (ℕ × Bool))) :=
  Finset.univ.sigma fun c => (opt c).internChoices

/-- Membership in `altItemFinset` is `InternOK` (`placement.md:59`). -/
theorem mem_altItemFinset [Fintype Opt] [DecidableEq Opt] (opt : Opt → BaseItem R)
    (p : (c : Opt) × (Fin (opt c).nLab → Option (ℕ × Bool))) :
    p ∈ altItemFinset opt ↔ (opt p.1).InternOK p.2 := by
  simp only [altItemFinset, mem_sigma, mem_univ, true_and, BaseItem.internChoices, mem_filter,
    Fintype.mem_piFinset, BaseItem.InternOK]

instance instFintypeAltItem [Fintype Opt] [DecidableEq Opt] (opt : Opt → BaseItem R) :
    Fintype (AltItem opt) :=
  Fintype.ofFinset (altItemFinset opt) (mem_altItemFinset opt)

/-- Alternative weight of an `AltItem` (`placement.md:59`). -/
def altItemW (opt : Opt → BaseItem R) (x : AltItem opt) : R := (opt x.1.1).altW x.1.2

/-- Isolated-stop alternatives `Iso ⊆ univ` of `AltItem opt` (`placement.md:61`). -/
def isoAlt [Fintype Opt] [DecidableEq Opt] (opt : Opt → BaseItem R) : Finset (AltItem opt) :=
  Finset.univ.filter fun x => (opt x.1.1).AllIso x.1.2

/-- Explicit `(B22)` sign-flipping map on `AltItem opt`: flips the sign at the first non-isolated label (`placement.md:61`). -/
def b22Flip (opt : Opt → BaseItem R) (x : AltItem opt) : AltItem opt :=
  let b := opt x.1.1
  let σ := x.1.2
  let bad := Finset.univ.filter fun ℓ : Fin b.nLab => ¬ isIsoChoice (b.labPos ℓ) (b.labHor ℓ) b.marks (σ ℓ)
  if h : bad.Nonempty then
    let ℓ₀ := bad.min' h
    let σ' := Function.update σ ℓ₀ (flipChoice (σ ℓ₀))
    if hok : b.InternOK σ' then ⟨⟨x.1.1, σ'⟩, hok⟩ else x
  else x

/-- Lift a subset of a finite site universe `U : Finset ℕ` into `Finset ↥U` (Mathlib `Finset.subtype`; `placement.md:7`). -/
def liftU (U S : Finset ℕ) : Finset ↥U := S.subtype (· ∈ U)

/-- `liftU` preserves membership (Mathlib `Finset.mem_subtype`). -/
theorem mem_liftU {U S : Finset ℕ} {u : ↥U} : u ∈ liftU U S ↔ u.1 ∈ S := Finset.mem_subtype

/-- `liftU` preserves cardinality for `S ⊆ U`. -/
theorem card_liftU {U S : Finset ℕ} (hS : S ⊆ U) : (liftU U S).card = S.card := by
  rw [liftU, Finset.card_subtype, Finset.filter_true_of_mem fun x hx => hS hx]

/-- `liftU` preserves nonemptiness of intersections for subsets of `U`. -/
theorem inter_liftU_nonempty {U A B : Finset ℕ} (hA : A ⊆ U) (hB : B ⊆ U) :
    (liftU U A ∩ liftU U B).Nonempty ↔ (A ∩ B).Nonempty := by
  constructor
  · rintro ⟨u, hu⟩
    rw [mem_inter, mem_liftU, mem_liftU] at hu
    exact ⟨u.1, mem_inter.mpr hu⟩
  · rintro ⟨a, ha⟩
    rw [mem_inter] at ha
    exact ⟨⟨a, hA ha.1⟩, mem_inter.mpr ⟨mem_liftU.mpr ha.1, mem_liftU.mpr ha.2⟩⟩

/-- Conflict between two `(B22)` alternatives: same base item, overlapping original supports, or mutual mark forbiddance (`placement.md:59`). -/
def altConflict (opt : Opt → BaseItem R) (x y : AltItem opt) : Prop :=
  x.1.1 = y.1.1 ∨
  ¬ Disjoint (opt x.1.1).origSupp (opt y.1.1).origSupp ∨
  ¬ Disjoint (opt x.1.1).marks ((opt y.1.1).forb y.1.2) ∨
  ¬ Disjoint (opt y.1.1).marks ((opt x.1.1).forb x.1.2)

/-- The expanded `(B22)` `PlacementSys` on site universe `U : Finset ℕ` (`placement.md:59`). -/
def altPlacementSys (U : Finset ℕ) (opt : Opt → BaseItem R)
    (hU : ∀ x : AltItem opt, (opt x.1.1).enlSupp x.1.2 ⊆ U) :
    PlacementSys ↥U (AltItem opt) where
  supp x := liftU U ((opt x.1.1).enlSupp x.1.2)
  supp_nonempty x := by
    obtain ⟨a, ha⟩ := (opt x.1.1).enlSupp_nonempty x.1.2
    exact ⟨⟨a, hU x ha⟩, mem_liftU.mpr ha⟩
  conflict := altConflict opt
  conflict_refl _ := Or.inl rfl
  conflict_symm _ _ h := by
    rcases h with h | h | h | h
    · exact Or.inl h.symm
    · exact Or.inr (Or.inl fun hd => h hd.symm)
    · exact Or.inr (Or.inr (Or.inr h))
    · exact Or.inr (Or.inr (Or.inl h))
  conflict_meet x y h := by
    rw [inter_liftU_nonempty (hU x) (hU y)]
    rcases h with heq | horig | hmf | hfm
    · obtain ⟨a, ha⟩ := (opt x.1.1).origSupp_nonempty
      have ha' : a ∈ (opt y.1.1).origSupp := heq ▸ ha
      exact ⟨a, mem_inter.mpr ⟨(opt x.1.1).origSupp_subset_enlSupp _ ha,
        (opt y.1.1).origSupp_subset_enlSupp _ ha'⟩⟩
    · rw [Finset.not_disjoint_iff] at horig
      obtain ⟨a, ha1, ha2⟩ := horig
      exact ⟨a, mem_inter.mpr ⟨(opt x.1.1).origSupp_subset_enlSupp _ ha1,
        (opt y.1.1).origSupp_subset_enlSupp _ ha2⟩⟩
    · rw [Finset.not_disjoint_iff] at hmf
      obtain ⟨a, ha1, ha2⟩ := hmf
      exact ⟨a, mem_inter.mpr ⟨(opt x.1.1).marks_subset_enlSupp _ ha1,
        (opt y.1.1).forb_subset_enlSupp _ ha2⟩⟩
    · rw [Finset.not_disjoint_iff] at hfm
      obtain ⟨a, ha1, ha2⟩ := hfm
      exact ⟨a, mem_inter.mpr ⟨(opt x.1.1).forb_subset_enlSupp _ ha2,
        (opt y.1.1).marks_subset_enlSupp _ ha1⟩⟩

/-- Originally allowed optional subsets `A ⊆ Opt`: pairwise disjoint `origSupp`, avoiding every required `origSupp` (`placement.md:49`). -/
def OrigAllowed [Fintype Req] (opt : Opt → BaseItem R) (req : Req → BaseItem R) (A : Finset Opt) :
    Prop :=
  (∀ c ∈ A, ∀ c' ∈ A, c ≠ c' → Disjoint (opt c).origSupp (opt c').origSupp) ∧
  (∀ c ∈ A, ∀ r : Req, Disjoint (opt c).origSupp (req r).origSupp)

open Classical in
/-- Finite set of originally allowed optional placements (`placement.md:49`). -/
def origAllowedSet [Fintype Opt] [Fintype Req] (opt : Opt → BaseItem R) (req : Req → BaseItem R) :
    Finset (Finset Opt) :=
  Finset.univ.powerset.filter (OrigAllowed opt req)

/-- Total mark set of a placement `(A, req, W)` (`placement.md:52`). -/
def totMarks [Fintype Req] (opt : Opt → BaseItem R) (req : Req → BaseItem R) (W : Finset ℕ)
    (A : Finset Opt) : Finset ℕ :=
  W ∪ (Finset.univ.biUnion fun r => (req r).marks) ∪ (A.biUnion fun c => (opt c).marks)

/-- Compatible `(B22)` choices for the fixed required items against wall marks `W` and required marks (`placement.md:59`). -/
def reqCompatChoices [Fintype Req] [DecidableEq Req] (req : Req → BaseItem R) (W : Finset ℕ) :
    Finset (∀ r : Req, Fin (req r).nLab → Option (ℕ × Bool)) :=
  (Fintype.piFinset fun r => (req r).internChoices).filter fun σR =>
    ∀ r : Req, Disjoint W ((req r).forb (σR r)) ∧
      ∀ r' : Req, Disjoint (req r').marks ((req r).forb (σR r))

/-- Deletion set `Del` of optional alternatives incompatible with walls `W` or required choices `σR` (`placement.md:59`). -/
def delReqWall [Fintype Opt] [DecidableEq Opt] [Fintype Req]
    (opt : Opt → BaseItem R) (req : Req → BaseItem R) (W : Finset ℕ)
    (σR : ∀ r : Req, Fin (req r).nLab → Option (ℕ × Bool)) : Finset (AltItem opt) :=
  Finset.univ.filter fun x =>
    ¬ Disjoint W ((opt x.1.1).forb x.1.2) ∨
    ∃ r : Req,
      ¬ Disjoint (opt x.1.1).origSupp (req r).origSupp ∨
      ¬ Disjoint (req r).marks ((opt x.1.1).forb x.1.2) ∨
      ¬ Disjoint (opt x.1.1).marks ((req r).forb (σR r))

/-- Exclusion set `X` charged in `(B20)`/`(B21)`: walls plus enlarged required supports (`placement.md:31, 59`). -/
def reqWallX [Fintype Req] (req : Req → BaseItem R) (W : Finset ℕ)
    (σR : ∀ r : Req, Fin (req r).nLab → Option (ℕ × Bool)) : Finset ℕ :=
  W ∪ Finset.univ.biUnion fun r => (req r).enlSupp (σR r)

end AltSystem

/-! ## 4. Enlarged-support radius for `(B24)` (`placement.md:74–78`) -/

/-- Enlarged `(B24)` radius covering `origSupp` (at `rad₀`) and all `(B22)` windows of `(c, σ)` (`placement.md:78`). -/
def radEnl {Opt R : Type*} [CommRing R] (opt : Opt → BaseItem R) (rad₀ : Opt → ℕ → ℝ)
    (x : AltItem opt) (j : ℕ) : ℝ :=
  rad₀ x.1.1 j + ∑ ℓ : Fin (opt x.1.1).nLab, (altHor (x.1.2 ℓ) : ℝ)

/-! ## 5. Target statement shapes (constants before inputs, P16) -/

/-- Target 1a: `(B21)` with a required polynomial weight `R`, degree `≤ D` on the entire product (`placement.md:45`). -/
def B21WithRequiredStmt : Prop :=
  ∀ {Site Item : Type*} [Fintype Site] [DecidableEq Site] [Fintype Item] [DecidableEq Item]
    (S : PlacementSys Site Item) (a : Item → MvPolynomial Site ℂ) (w : Item → ℝ)
    (η α : ℝ), 0 < η → 0 < α →
    ∀ (H : Site → ℝ), (∀ i, 0 ≤ H i) →
    ∀ (D : ℕ) (R : MvPolynomial Site ℂ) (WR : ℝ),
    (∀ C (z : Site → ℂ), (∀ i, ‖z i‖ ≤ 1) → ‖MvPolynomial.eval z (a C)‖ ≤ w C) →
    (∀ C (z : Site → ℂ), (∀ i, ‖z i‖ ≤ 1) →
      ‖MvPolynomial.eval z (a C) - MvPolynomial.eval 0 (a C)‖ ≤
        w C * ∑ i ∈ S.supp C, min 1 (α * H i)) →
    (∀ A : Finset Item, S.Allowed A → ∀ i, MvPolynomial.degreeOf i (R * ∏ C ∈ A, a C) ≤ D) →
    (∀ z : Site → ℂ, (∀ i, ‖z i‖ ≤ 1) → ‖MvPolynomial.eval z R‖ ≤ WR) →
    ∀ (X : Finset Site) (Del : Finset Item), (∀ C ∈ Del, (S.supp C ∩ X).Nonempty) →
    ‖MvPolynomial.eval (bPt α H) (R * S.partSumPoly a (Finset.univ \ Del))‖ ≤
      WR * Real.exp ((∑ C, MvPolynomial.eval 0 (a C)).re + (b20C η + 1) * S.Qsum η w Finset.univ +
        η * X.card + (1 + D) * α ^ 2 * ∑ i, H i ^ 2)

/-- Target 1b: Multi-issuance `(B21)` marker instantiation (`placement.md:45`; `combination.md:36–50`). -/
def B21MarkerInstStmt : Prop :=
  ∀ {Site Item Iss : Type*} [Fintype Site] [DecidableEq Site] [Fintype Item] [DecidableEq Item]
    (S : PlacementSys Site Item) (η α : ℝ), 0 < η → 0 < α →
    ∀ (H : Site → ℝ), (∀ i, 0 ≤ H i) → ∀ (D : ℕ)
    (c0 : Item → ℂ) (iss : Item → Finset Iss) (siteOf : Item → Iss → Site)
    (u e : Item → Iss → ℂ) (U E : Item → Iss → ℝ),
    (∀ C, ∀ j ∈ iss C, siteOf C j ∈ S.supp C) →
    (∀ C, Set.InjOn (siteOf C) (iss C)) →
    (∀ C, ∀ j ∈ iss C, 0 ≤ U C j ∧ ‖u C j‖ ≤ U C j) →
    (∀ C, ∀ j ∈ iss C, 0 ≤ E C j ∧ ‖e C j‖ ≤ E C j * H (siteOf C j)) →
    (∀ A : Finset Item, S.Allowed A → ∀ i : Site,
      (A.filter fun C => ∃ j ∈ iss C, siteOf C j = i).card ≤ D) →
    ∀ (X : Finset Site) (Del : Finset Item), (∀ C ∈ Del, (S.supp C ∩ X).Nonempty) →
    ‖S.partSum (fun C => c0 C * ∏ j ∈ iss C, (u C j + e C j)) (Finset.univ \ Del)‖ ≤
      Real.exp ((∑ C, c0 C * ∏ j ∈ iss C, u C j).re +
        (b20C η + 1) * S.Qsum η (fun C => markerEnv α (c0 C) (iss C) (U C) (E C)) Finset.univ +
        η * X.card + (1 + D) * α ^ 2 * ∑ i, H i ^ 2)

/-- Target 2b: Full `(B22)` exact placement sum identity + wall/required deletion bound (`placement.md:59`). -/
def B22PlacementExactStmt : Prop :=
  ∀ {Opt Req : Type*} [Fintype Opt] [DecidableEq Opt] [Fintype Req] [DecidableEq Req]
    (U : Finset ℕ) (opt : Opt → BaseItem ℂ) (req : Req → BaseItem ℂ) (W : Finset ℕ)
    (hU : ∀ x : AltItem opt, (opt x.1.1).enlSupp x.1.2 ⊆ U)
    (hUW : W ⊆ U) (hUR : ∀ r σ, (req r).InternOK σ → (req r).enlSupp σ ⊆ U),
    (∑ A ∈ origAllowedSet opt req,
      (∏ r : Req, (req r).trueW (totMarks opt req W A)) *
      (∏ c ∈ A, (opt c).trueW (totMarks opt req W A))) =
    (∑ σR ∈ reqCompatChoices req W,
      (∏ r : Req, (req r).altW (σR r)) *
      (altPlacementSys U opt hU).partSum (altItemW opt)
        (Finset.univ \ delReqWall opt req W σR)) ∧
    (∀ σR ∈ reqCompatChoices req W,
      (∀ x ∈ delReqWall opt req W σR,
        ((altPlacementSys U opt hU).supp x ∩ liftU U (reqWallX req W σR)).Nonempty) ∧
      (liftU U (reqWallX req W σR)).card ≤ W.card + ∑ r : Req, ((req r).enlSupp (σR r)).card)

/-- Target 2d: `(B22)` linear-sum involution and isolated-stop reduction over any `CommRing` (`placement.md:61`). -/
def B22LinearCancelStmt : Prop :=
  ∀ {Opt R : Type*} [Fintype Opt] [DecidableEq Opt] [CommRing R] (opt : Opt → BaseItem R),
    isoAlt opt ⊆ Finset.univ ∧
    (∀ x ∈ Finset.univ \ isoAlt opt, b22Flip opt x ∈ Finset.univ \ isoAlt opt) ∧
    (∀ x ∈ Finset.univ \ isoAlt opt, b22Flip opt (b22Flip opt x) = x) ∧
    (∀ x ∈ Finset.univ \ isoAlt opt, b22Flip opt x ≠ x) ∧
    (∀ x ∈ Finset.univ \ isoAlt opt, altItemW opt (b22Flip opt x) = -altItemW opt x) ∧
    ∑ x : AltItem opt, altItemW opt x = ∑ x ∈ isoAlt opt, altItemW opt x ∧
    ∑ x ∈ isoAlt opt, altItemW opt x = ∑ c : Opt, (opt c).trueW (opt c).marks

/-- Target 3a: `(B23)` exponential decay; `ε, c` before `C_B` (blocks), `C` after (`placement.md:65–70`). -/
def B23ExistsStmt : Prop :=
  ∀ (d : ℕ) (ω ε' : ℝ), 2 ≤ d → 0 ≤ ω → ω < 1 → 0 < ε' →
    ∃ ε c : ℝ, 0 < ε ∧ 0 < c ∧ ∀ CB : ℝ, 0 ≤ CB → ∃ C : ℝ, 1 ≤ C ∧
      ∀ m m₀ h : ℕ, m₀ ≤ m → (1 - ω) * (h : ℝ) - CB ≤ (m : ℝ) →
        ((d : ℝ)⁻¹) ^ m * Real.exp (ε * (m : ℝ)) ≤
          C * ((d : ℝ)⁻¹) ^ m₀ * Real.exp (ε' * (m₀ : ℝ) - c * (h : ℝ))

/-- Target 3b: `(B23)` from frozen `SCStops.U3PathStmt` + `(U1)`; `eps, c` before `C_B`, the stops constants and `C_e` (`placement.md:65–67`). -/
def B23OfU1U3Stmt (d : ℕ) : Prop :=
  2 ≤ d → U3PathIface d →
  ∀ (ω ε' β : ℝ), 0 ≤ ω → ω < 1 → 0 < ε' → 0 ≤ β → β < min ε' (Real.log d) →
    ∃ eps c : ℝ, 0 < eps ∧ 0 < c ∧
    ∀ (CB_u M Nst : ℕ) (CB κ κ₁ Ce : ℝ), 0 ≤ CB → 0 < κ → 2 * κ < κ₁ → 0 ≤ Ce →
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {Ω ι Λ Y Ex P K : Type} [Fintype Ω] [Fintype Λ] (X : SCStops.Sys Ω ι Λ Y Ex P K),
        X.K6Bd d Ce eps → X.U1Diff d CB_u M Nst Ce eps →
        ∀ (Γ : Λ) (σ : Ω) (m₀ h : ℕ),
          m₀ ≤ X.m Γ → (1 - ω) * (h : ℝ) - CB ≤ (X.m Γ : ℝ) →
          |X.Aref CB_u M Nst Γ σ| ≤
            C * ((d : ℝ)⁻¹) ^ m₀ * Real.exp (ε' * (m₀ : ℝ) - c * (h : ℝ)) ∧
          |X.Clo CB_u M Nst Γ σ| + ∑ r ∈ Ico (X.NL CB_u M Nst Γ) (X.R (X.slot Γ)),
              Real.exp (κ * r) * |X.Chi CB_u M Nst Γ r σ| ≤
            C * ((d : ℝ)⁻¹) ^ m₀ * Real.exp (ε' * (m₀ : ℝ) - c * (h : ℝ)) *
              X.dsc CB_u M Nst β κ κ₁ (X.slot Γ) σ

/-- Target 3c: `(B23)` fed by frozen `SCShort.Z6Stmt` on concrete `switchUnionLen` (`placement.md:67`). -/
def B23OfZ6Stmt (n : ℕ) : Prop :=
  2 ≤ n + 1 → Z6Iface n →
  SCShort.IfK1Holo n → SCShort.IfK1OfReal n → SCShort.IfK6 n →
  SCShort.IfLayoutPiecesOK n → SCShort.IfK4cReach n →
  ∀ (lam ω ε' : ℝ), 0 < lam → lam < 1 → 0 ≤ ω → ω < 1 → 0 < ε' →
    ∃ c : ℝ, 0 < c ∧
      ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
        ∃ b₀ : ℕ, 2 ≤ b₀ ∧ ∀ b : ℕ, b₀ ≤ b →
          ∃ τ : ℝ, 0 < τ ∧
            ∀ (Bbuf : ℕ), ∃ C : ℝ, 0 ≤ C ∧
              ∀ (T0 : Probe2Layout.PTree n), Probe2Layout.PTree.Balanced 4 T0 →
              ∀ (Ostar : Finset ℕ) (mult : ℕ → ℕ) (isWit : SC.Proj.Pos n → ℕ → Prop)
                (θ : SC.Proj.Pos n → ℝ),
                SCShort.ThOK θ → SCShort.MultOK Ostar mult →
                let W := SCShort.z1W (n + 1) (Probe2Layout.Blast L b) lam T0 Ostar mult isWit
                let stopped := SCShort.stoppedFn L b T0 W θ
                ∀ (J : ℕ → Fin (n + 1)) (st : SC.Proj.Pos n → Bool) (σu : Bool)
                  (σs : SC.Proj.Pos n → Bool),
                  SC.Proj.TFeas T0 σu σs →
                  ∀ w : ℂ, ‖w‖ ≤ 1 + τ →
                  (∀ (g : ℕ) (z : SC.Proj.Pos n),
                    ‖SCShort.z4Delta L b Bbuf ω g T0 J stopped st σu σs w z‖ ≤
                      C * (((n + 1 : ℕ) : ℝ)⁻¹) ^ (SC.Proj.unionLen [z]) *
                        Real.exp (ε' * (SC.Proj.unionLen [z] : ℝ) - c * (g : ℝ))) ∧
                  (∀ (q : SC.Proj.Pos n), q ∈ SC.Proj.leaves (SC.Proj.shortAt b T0 stopped) →
                    ∀ (g : ℕ) (z : SC.Proj.Pos n),
                      ‖SCShort.nablaQ
                          (fun st' => SCShort.z4Delta L b Bbuf ω g T0 J stopped st' σu σs w z) st q‖ ≤
                        C * (((n + 1 : ℕ) : ℝ)⁻¹) ^ (SC.Proj.unionLen [z, q]) *
                          Real.exp (ε' * (SC.Proj.unionLen [z, q] : ℝ) - c * (g : ℝ)))

/-- Target 3d: `(B23)` from frozen `SCShort.Z10Stmt`; `ε, c` before `C_B`, `a, D₁` and the `ε`-dependent `C₆, C₈` (`placement.md:65–67`). -/
def B23OfZ10Stmt (n : ℕ) : Prop :=
  2 ≤ n + 1 → Z10Iface n →
  ∀ (ω ε' : ℝ), 0 ≤ ω → ω < 1 → 0 < ε' →
    ∃ ε c : ℝ, 0 < ε ∧ 0 < c ∧
    ∀ (a D1 C6 C8 CB : ℝ),
      0 < a → 4 * (Real.log (n + 1 : ℕ) + 1) / a < D1 → 0 ≤ C6 → 0 ≤ C8 → 0 ≤ CB →
      ∃ τ2 C : ℝ, 0 < τ2 ∧ 0 ≤ C ∧
      ∀ (R m m₀ h : ℕ) (Dval Wx bstar : ℝ),
        m₀ ≤ m → (1 - ω) * (h : ℝ) - CB ≤ (m : ℝ) →
        0 ≤ Dval → 0 ≤ Wx → Real.exp (a * (R : ℝ)) * Wx ≤ bstar →
        Dval ≤ C6 * SC.Proj.dpow n ((1 - ε) * (m : ℝ)) →
        Dval ≤ C8 * Real.exp ((a / 4) * (R : ℝ)) * Wx →
        Real.exp (τ2 * (R : ℝ)) * Dval ≤
          C * (((n + 1 : ℕ) : ℝ)⁻¹) ^ m₀ * Real.exp (ε' * (m₀ : ℝ) - c * (h : ℝ)) *
            (if (R : ℝ) ≤ D1 * (m : ℝ) then 1 else bstar)

/-- Target 5: P16 non-vacuity witnesses (`placement.md` §§2–4). -/
def NonVacStmt : Prop :=
  (∃ (U : Finset ℕ) (opt : Fin 2 → BaseItem ℂ) (req : Fin 1 → BaseItem ℂ) (W : Finset ℕ)
      (hU : ∀ x : AltItem opt, (opt x.1.1).enlSupp x.1.2 ⊆ U),
      (Finset.univ \ isoAlt opt).Nonempty ∧
      (∃ x ∈ Finset.univ \ isoAlt opt, b22Flip opt x ≠ x) ∧
      (∃ σR ∈ reqCompatChoices req W, (delReqWall opt req W σR).Nonempty) ∧
      (∃ x y : AltItem opt, x ≠ y ∧ ¬ (altPlacementSys U opt hU).conflict x y ∧
        ((altPlacementSys U opt hU).supp x ∩ (altPlacementSys U opt hU).supp y).Nonempty)) ∧
  (∃ (α H : ℝ) (c0 u e : ℂ), 0 < α ∧ 0 < H ∧
      MvPolynomial.eval (bPt α (fun _ : Unit => H))
        (markerPoly α (fun _ : Unit => H) c0 {()} (fun _ => ()) (fun _ => u) (fun _ => e)) =
        c0 * (u + e) ∧
      markerPoly α (fun _ : Unit => H) c0 {()} (fun _ => ()) (fun _ => u) (fun _ => e) ≠
        MvPolynomial.C (c0 * u)) ∧
  (∃ (d m m₀ h : ℕ) (ω CB : ℝ), 2 ≤ d ∧ 0 ≤ ω ∧ ω < 1 ∧ 0 ≤ CB ∧
      m₀ ≤ m ∧ (1 - ω) * (h : ℝ) - CB ≤ (m : ℝ) ∧ m < m₀ + h)

end CritFPTAS.SCPlace
