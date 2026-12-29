import CritFPTAS.SCPlaceDefs
import CritFPTAS.SCPlaceN_b21_atomic_fix6
import CritFPTAS.SCPlaceN_b21_marker_poly_bounds
import CritFPTAS.SCPlaceN_b21_with_required
import CritFPTAS.SCPlaceN_b22_change_and_arrow
import CritFPTAS.SCPlaceN_b22_del_meets_X
import CritFPTAS.SCPlaceN_b22_flip_involution
import CritFPTAS.SCPlaceN_b22_item_factor
import CritFPTAS.SCPlaceN_b22_linear_iso
import CritFPTAS.SCPlaceN_b22_placement_expand
import CritFPTAS.SCPlaceN_b22_single_expand
import CritFPTAS.SCPlaceN_b22_stretch_invar
import CritFPTAS.SCPlaceN_b23_decay_explicit
import CritFPTAS.SCPlaceN_b23_sum_signs
import CritFPTAS.SCPlaceN_b23_switch_union_len
import CritFPTAS.SCPlaceN_b24_alt_cover_and_load
import CritFPTAS.SCPlaceN_place_nonvac

/-!
# SC-PLACEMENT: assembly (`SCPlaceFinal`)

Restates the 16 frozen nodes of `SCPlaceNodes.lean` verbatim, each proved from its `SCPlaceN_<node>.lean`
proof, and the 16 frozen targets of `SCPlace.lean` verbatim with their frozen proofs. No skeleton import.
Design log: `formalization/reports/SCPLACE-design.md`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.SCPlace.N

open Finset Real
open CritFPTAS.SCCube (PlacementSys b20C b24C)

/-! ## Cluster 1: `(B20)` / `(B21)` markers & required weights -/

/-- `(B21)` with an additional required polynomial factor bounded on the unit polydisk (`placement.md:31, 45`). -/
theorem b21_with_required : B21WithRequiredStmt := by
  exact @b21_with_required_proof 

/-- Multi-issuance `(B21)` marker polynomial recovery, polydisk bound, FIX-6′ difference, and degree (`placement.md:45`). -/
theorem b21_marker_poly_bounds {Site Iss : Type*} [Fintype Site] [DecidableEq Site]
    (S_C : Finset Site) (α : ℝ) (hα : 0 < α) (H : Site → ℝ) (hH : ∀ i, 0 ≤ H i)
    (c0 : ℂ) (iss : Finset Iss) (siteOf : Iss → Site) (u e : Iss → ℂ) (U E : Iss → ℝ)
    (hsupp : ∀ j ∈ iss, siteOf j ∈ S_C) (hinj : Set.InjOn siteOf iss)
    (hU : ∀ j ∈ iss, 0 ≤ U j ∧ ‖u j‖ ≤ U j)
    (hE : ∀ j ∈ iss, 0 ≤ E j ∧ ‖e j‖ ≤ E j * H (siteOf j)) :
    MvPolynomial.eval (bPt α H) (markerPoly α H c0 iss siteOf u e) =
      c0 * ∏ j ∈ iss, (u j + e j) ∧
    MvPolynomial.eval 0 (markerPoly α H c0 iss siteOf u e) =
      c0 * ∏ j ∈ iss, u j ∧
    (∀ z : Site → ℂ, (∀ i, ‖z i‖ ≤ 1) →
      ‖MvPolynomial.eval z (markerPoly α H c0 iss siteOf u e)‖ ≤ markerEnv α c0 iss U E) ∧
    (∀ z : Site → ℂ, (∀ i, ‖z i‖ ≤ 1) →
      ‖MvPolynomial.eval z (markerPoly α H c0 iss siteOf u e) -
          MvPolynomial.eval 0 (markerPoly α H c0 iss siteOf u e)‖ ≤
        markerEnv α c0 iss U E * ∑ i ∈ S_C, min 1 (α * H i)) ∧
    (∀ i : Site, MvPolynomial.degreeOf i (markerPoly α H c0 iss siteOf u e) ≤
      if ∃ j ∈ iss, siteOf j = i then 1 else 0) := by
  exact @b21_marker_poly_bounds_proof _ _ _ _ S_C α hα H hH c0 iss siteOf u e U E hsupp hinj hU hE

/-- Atomic FIX-6′ marked error monomial recovery, zero at `0`, polydisk/difference bounds, and degree (`placement.md:45`; `A6A4-VERDICT` §5.1). -/
theorem b21_atomic_fix6 {Site : Type*} [DecidableEq Site]
    (S_C E : Finset Site) (hES : E ⊆ S_C) (hEne : E.Nonempty)
    (α P : ℝ) (hα : 0 < α) (hP : 0 ≤ P) (H : Site → ℝ) (hH : ∀ i, 0 ≤ H i)
    (c : ℂ) (hc : ‖c‖ ≤ P * ∏ i ∈ E, H i) :
    MvPolynomial.eval (bPt α H) (atomicErrPoly α H c E) = c ∧
    MvPolynomial.eval 0 (atomicErrPoly α H c E) = 0 ∧
    (∀ z : Site → ℂ, (∀ i, ‖z i‖ ≤ 1) →
      ‖MvPolynomial.eval z (atomicErrPoly α H c E)‖ ≤ atomicErrEnv α P E ∧
      ‖MvPolynomial.eval z (atomicErrPoly α H c E) - MvPolynomial.eval 0 (atomicErrPoly α H c E)‖ ≤
        atomicErrEnv α P E * ∑ i ∈ S_C, min 1 (α * H i)) ∧
    (∀ i : Site, MvPolynomial.degreeOf i (atomicErrPoly α H c E) ≤ if i ∈ E then 1 else 0) := by
  exact @b21_atomic_fix6_proof _ _ S_C E hES hEne α P hα hP H hH c hc

/-! ## Cluster 2: `(B22)` exact expansion, expanded `PlacementSys`, stretch invariance, & cancellation -/

/-- Single-label `(B22)` telescoping and `b22Choices` sum over any `CommRing` (`placement.md:51–57`). -/
theorem b22_single_expand {R : Type*} [CommRing R] (pos n : ℕ) (M : Finset ℕ)
    (Kf : ℕ → R) (Kinf : R) :
    kAtFirstMark pos n M Kf Kinf =
      Kinf + ∑ h ∈ Icc 1 n, (Kf h - Kinf) *
        ((if Disjoint M (forbWinAlt pos (some (h, true))) then (1 : R) else 0) -
          (if Disjoint M (forbWinAlt pos (some (h, false))) then (1 : R) else 0)) ∧
    kAtFirstMark pos n M Kf Kinf =
      ∑ α ∈ b22Choices n, if Disjoint M (forbWinAlt pos α) then choiceW Kf Kinf α else 0 := by
  exact @b22_single_expand_proof _ _ pos n M Kf Kinf

/-- `(B22)` `(Z4)`-change linearity and commutativity with `SC.Cover.arrowSum` (`placement.md:49, 57`; `cover.md:70`). -/
theorem b22_change_and_arrow :
    (∀ {R : Type*} [CommRing R] (pos n : ℕ) (M : Finset ℕ) (Kf dKf : ℕ → R) (Kinf dKinf : R),
      kAtFirstMark pos n M (fun h => Kf h + dKf h) (Kinf + dKinf) =
        (Kinf + dKinf) + ∑ h ∈ Icc 1 n, ((Kf h - Kinf) + (dKf h - dKinf)) *
          ((if Disjoint M (forbWinAlt pos (some (h, true))) then (1 : R) else 0) -
            (if Disjoint M (forbWinAlt pos (some (h, false))) then (1 : R) else 0))) ∧
    (∀ {Tag : Type} [Fintype Tag] [DecidableEq Tag] (C : SC.Cover.CoverInst Tag) (ε : ℝ) (M20 : ℕ)
        (F : (C.Dm → C.St) → Prop) (pos n : ℕ) (M : Finset ℕ) (Kf : ℕ → ℂ) (Kinf : ℂ),
      SC.Cover.arrowSum C ε M20 (kAtFirstMark pos n M Kf Kinf) F =
        ∑ α ∈ b22Choices n, SC.Cover.arrowSum C ε M20
          (if Disjoint M (forbWinAlt pos α) then choiceW Kf Kinf α else 0) F) := by
  exact @b22_change_and_arrow_proof 

/-- Single-item multi-label `(B22)` product factorization over `internChoices` (`placement.md:59`). -/
theorem b22_item_factor {R : Type*} [CommRing R] (b : BaseItem R) (M : Finset ℕ)
    (hM : b.marks ⊆ M) :
    b.trueW M = ∑ σ ∈ b.internChoices, if Disjoint M (b.forb σ) then b.altW σ else 0 := by
  exact @b22_item_factor_proof _ _ b M hM

/-- Full multi-item, multi-label `(B22)` exact placement sum expansion (`placement.md:59`). -/
theorem b22_placement_expand {Opt Req : Type*} [Fintype Opt] [DecidableEq Opt]
    [Fintype Req] [DecidableEq Req] (U : Finset ℕ) (opt : Opt → BaseItem ℂ)
    (req : Req → BaseItem ℂ) (W : Finset ℕ)
    (hU : ∀ x : AltItem opt, (opt x.1.1).enlSupp x.1.2 ⊆ U) :
    ∑ A ∈ origAllowedSet opt req,
      (∏ r : Req, (req r).trueW (totMarks opt req W A)) *
      (∏ c ∈ A, (opt c).trueW (totMarks opt req W A)) =
    ∑ σR ∈ reqCompatChoices req W,
      (∏ r : Req, (req r).altW (σR r)) *
      (altPlacementSys U opt hU).partSum (altItemW opt)
        (Finset.univ \ delReqWall opt req W σR) := by
  exact @b22_placement_expand_proof _ _ _ _ _ _ U opt req W hU

/-- Deleted optional alternatives meet the wall-and-required exclusion set `X`, with additive card bound (`placement.md:31, 59`). -/
theorem b22_del_meets_X {Opt Req : Type*} [Fintype Opt] [DecidableEq Opt]
    [Fintype Req] [DecidableEq Req] (U : Finset ℕ) (opt : Opt → BaseItem ℂ)
    (req : Req → BaseItem ℂ) (W : Finset ℕ)
    (hU : ∀ x : AltItem opt, (opt x.1.1).enlSupp x.1.2 ⊆ U)
    (hUW : W ⊆ U) (hUR : ∀ r σ, (req r).InternOK σ → (req r).enlSupp σ ⊆ U)
    (σR : ∀ r : Req, Fin (req r).nLab → Option (ℕ × Bool))
    (hσR : σR ∈ reqCompatChoices req W) :
    (∀ x ∈ delReqWall opt req W σR,
      ((altPlacementSys U opt hU).supp x ∩ liftU U (reqWallX req W σR)).Nonempty) ∧
    (liftU U (reqWallX req W σR)).card ≤ W.card + ∑ r : Req, ((req r).enlSupp (σR r)).card := by
  exact @b22_del_meets_X_proof _ _ _ _ _ _ U opt req W hU hUW hUR σR hσR

/-- Preceding-stretch stopped scalar uses its internal gap, independent of external marks (`placement.md:59`). -/
theorem b22_stretch_invar {R : Type*} [CommRing R] (pos hor gInt : ℕ)
    (origSuppSelf marksSelf Mext : Finset ℕ) (Kf : ℕ → R) (Kinf : R)
    (hg1 : 1 ≤ gInt) (hgn : gInt ≤ hor) (hmem : pos + gInt ∈ marksSelf)
    (hsub : Icc (pos + 1) (pos + gInt - 1) ⊆ origSuppSelf)
    (hdisSelf : Disjoint (Icc (pos + 1) (pos + gInt - 1)) marksSelf)
    (hdisExt : Disjoint origSuppSelf Mext) :
    firstGap pos hor (marksSelf ∪ Mext) = gInt ∧
    kAtFirstMark pos hor (marksSelf ∪ Mext) Kf Kinf = Kf gInt := by
  exact @b22_stretch_invar_proof _ _ pos hor gInt origSuppSelf marksSelf Mext Kf Kinf hg1 hgn hmem hsub hdisSelf hdisExt

/-- Explicit `(B22)` sign-flipping involution on `univ \ isoAlt` over any `CommRing` (`placement.md:61`). -/
theorem b22_flip_involution {Opt R : Type*} [Fintype Opt] [DecidableEq Opt] [CommRing R]
    (opt : Opt → BaseItem R) :
    (∀ x ∈ Finset.univ \ isoAlt opt, b22Flip opt x ∈ Finset.univ \ isoAlt opt) ∧
    (∀ x ∈ Finset.univ \ isoAlt opt, b22Flip opt (b22Flip opt x) = x) ∧
    (∀ x ∈ Finset.univ \ isoAlt opt, b22Flip opt x ≠ x) ∧
    (∀ x ∈ Finset.univ \ isoAlt opt, altItemW opt (b22Flip opt x) = -altItemW opt x) := by
  exact @b22_flip_involution_proof _ _ _ _ _ opt

/-- Isolated `(B22)` alternatives sum to the own-marks-only isolated stop rule, with last-pivot corollary (`placement.md:61`). -/
theorem b22_linear_iso {Opt R : Type*} [Fintype Opt] [DecidableEq Opt] [CommRing R]
    (opt : Opt → BaseItem R) :
    (∑ x ∈ isoAlt opt, altItemW opt x = ∑ c : Opt, (opt c).trueW (opt c).marks) ∧
    (∀ (c : Opt) (ℓ : Fin (opt c).nLab), (∀ m ∈ (opt c).marks, m ≤ (opt c).labPos ℓ) →
      kAtFirstMark ((opt c).labPos ℓ) ((opt c).labHor ℓ) (opt c).marks
        ((opt c).labKf ℓ) ((opt c).labKinf ℓ) = (opt c).labKinf ℓ) := by
  exact @b22_linear_iso_proof _ _ _ _ _ opt

/-! ## Cluster 3: `(B23)` exponential decay, summability, & switch route lengths -/

/-- Sharp `(B23)` decay under `ε + c/(1-ω) ≤ min(ε', log d)` (`placement.md:67–70`). -/
theorem b23_decay_explicit (d : ℕ) (ω CB ε ε' c : ℝ) (hd : 2 ≤ d) (hω0 : 0 ≤ ω) (hω1 : ω < 1)
    (hCB : 0 ≤ CB) (hc : 0 < c) (hcond : ε + c / (1 - ω) ≤ min ε' (Real.log d))
    (m m₀ h : ℕ) (hm0 : m₀ ≤ m) (hmh : (1 - ω) * (h : ℝ) - CB ≤ (m : ℝ)) :
    ((d : ℝ)⁻¹) ^ m * Real.exp (ε * (m : ℝ)) ≤
      Real.exp (c * CB / (1 - ω)) * ((d : ℝ)⁻¹) ^ m₀ *
        Real.exp (ε' * (m₀ : ℝ) - c * (h : ℝ)) := by
  exact @b23_decay_explicit_proof d ω CB ε ε' c hd hω0 hω1 hCB hc hcond m m₀ h hm0 hmh

/-- `(B23)` summability over both signs with support price `e^{ηh}` and multi-label product sum (`placement.md:72`). -/
theorem b23_sum_signs {d : ℕ} {ε' c η C Cinf : ℝ} (hc : 0 < c) (hη0 : 0 ≤ η) (hηc : η < c)
    (hC : 0 ≤ C) (hCinf : 0 ≤ Cinf) :
    (∀ (m₀ n : ℕ),
      ∑ h ∈ Icc 1 n, (2 : ℝ) * Real.exp (η * (h : ℝ)) *
        (C * ((d : ℝ)⁻¹) ^ m₀ * Real.exp (ε' * (m₀ : ℝ) - c * (h : ℝ))) ≤
      (2 * C / (1 - Real.exp (-(c - η)))) * ((d : ℝ)⁻¹) ^ m₀ * Real.exp (ε' * (m₀ : ℝ))) ∧
    (∀ (k : ℕ) (hor m₀ : Fin k → ℕ),
      ∑ σ ∈ Fintype.piFinset (fun ℓ : Fin k => b22Choices (hor ℓ)),
        ∏ ℓ : Fin k, Real.exp (η * (altHor (σ ℓ) : ℝ)) *
          (match σ ℓ with
            | none => Cinf * ((d : ℝ)⁻¹) ^ m₀ ℓ * Real.exp (ε' * (m₀ ℓ : ℝ))
            | some (h, _) => C * ((d : ℝ)⁻¹) ^ m₀ ℓ * Real.exp (ε' * (m₀ ℓ : ℝ) - c * (h : ℝ))) ≤
      ∏ ℓ : Fin k, (Cinf + 2 * C / (1 - Real.exp (-(c - η)))) *
        ((d : ℝ)⁻¹) ^ m₀ ℓ * Real.exp (ε' * (m₀ ℓ : ℝ))) := by
  exact @b23_sum_signs_proof _ _ _ _ _ _ hc hη0 hηc hC hCinf

/-- Concrete `switchUnionLen` bounds: `m ≥ m₀` and `m ≥ (1 - ω) h - (4 Bbuf + 5 + L)` (`placement.md:67`). -/
theorem b23_switch_union_len {n : ℕ} (L Bbuf h : ℕ) (hL : 1 ≤ L) (ω : ℝ) (hω0 : 0 ≤ ω)
    (hω1 : ω < 1) (J : ℕ → Fin (n + 1)) (Γ : List (SC.Proj.Pos n)) :
    SC.Proj.unionLen Γ ≤ SCShort.switchUnionLen L Bbuf ω h J Γ ∧
    (1 - ω) * (h : ℝ) - ((4 * Bbuf + 5 + L : ℕ) : ℝ) ≤
      (SCShort.switchUnionLen L Bbuf ω h J Γ : ℝ) := by
  exact @b23_switch_union_len_proof _ L Bbuf h hL ω hω0 hω1 J Γ

/-! ## Cluster 4: `(B24)` enlarged-support load bridge & non-vacuity -/

/-- `(B24)` bridge for `PlacementSys ↥U` and enlarged-support radius factorization for `altPlacementSys` (`placement.md:74–78`). -/
theorem b24_alt_cover_and_load :
    (∀ {Item : Type*} [Fintype Item] [DecidableEq Item] (U : Finset ℕ) (S : PlacementSys ↥U Item)
        (η η' : ℝ), 0 < η' →
        ∀ (w : Item → ℝ), (∀ C, 0 ≤ w C) →
        ∀ (P : Item → Finset ℤ) (rad : Item → ℤ → ℝ) (p : ℤ → ℝ),
        (∀ C, ∀ i ∈ S.supp C, ∃ j ∈ P C, |((i.1 : ℤ) - j : ℝ)| ≤ rad C j) →
        (∀ j, ∑ C, (if j ∈ P C then S.vw η w C * Real.exp (η' * rad C j) else 0) ≤ p j) →
        (∀ i : ↥U, S.load η w Finset.univ i ≤
          ∑ j ∈ Finset.univ.biUnion P, Real.exp (-η' * |((i.1 : ℤ) - j : ℝ)|) * p j) ∧
        S.Qsum η w Finset.univ ≤ b24C η' * ∑ j ∈ Finset.univ.biUnion P, p j ^ 2) ∧
    (∀ {Opt R : Type*} [Fintype Opt] [DecidableEq Opt] [CommRing R] (U : Finset ℕ)
        (opt : Opt → BaseItem R) (hU : ∀ x : AltItem opt, (opt x.1.1).enlSupp x.1.2 ⊆ U)
        (P₀ : Opt → Finset ℕ) (rad₀ : Opt → ℕ → ℝ) (η η' : ℝ),
        0 ≤ η → 0 ≤ η' →
        (∀ c, ∀ j ∈ P₀ c, 0 ≤ rad₀ c j) →
        (∀ c, ∀ i ∈ (opt c).origSupp, ∃ j ∈ P₀ c, |((i : ℤ) - (j : ℤ) : ℝ)| ≤ rad₀ c j) →
        (∀ c (ℓ : Fin (opt c).nLab), (opt c).labPos ℓ ∈ P₀ c) →
        ∀ (w : AltItem opt → ℝ), (∀ x, 0 ≤ w x) →
        ∀ (x : AltItem opt),
          (∀ i ∈ (altPlacementSys U opt hU).supp x,
            ∃ j ∈ P₀ x.1.1, |((i.1 : ℤ) - (j : ℤ) : ℝ)| ≤ radEnl opt rad₀ x j) ∧
          (∀ j : ℕ, (altPlacementSys U opt hU).vw η w x * Real.exp (η' * radEnl opt rad₀ x j) ≤
            Real.exp (η * ((opt x.1.1).origSupp.card : ℝ) + η' * rad₀ x.1.1 j) *
              (∏ ℓ : Fin (opt x.1.1).nLab, Real.exp ((η + η') * (altHor (x.1.2 ℓ) : ℝ))) * w x)) := by
  exact @b24_alt_cover_and_load_proof 

/-- P16 non-vacuity witnesses for `(B21)`, `(B22)`, and `(B23)` (`placement.md` §§2–4). -/
theorem place_nonvac : NonVacStmt := by
  exact @place_nonvac_proof 

end CritFPTAS.SCPlace.N

namespace CritFPTAS.SCPlace

open Finset Real
open CritFPTAS.SCCube (PlacementSys b20C b24C)

/-! ## §1 Cluster 1 targets: `(B20)` / `(B21)` markers & required weights -/

/-- **Target 1a**: `(B21)` with a required polynomial factor, degree bound on the entire product (`placement.md:45`). -/
theorem target_b21_with_required : B21WithRequiredStmt := N.b21_with_required

/-- **Target 1b**: Multi-issuance `(B21)` marker instantiation (`placement.md:45`; `combination.md:36–50`). -/
theorem target_b21_marker_inst : B21MarkerInstStmt := by
  classical
  intro Site Item Iss _ _ _ _ S η α hη hα H hH D c0 iss siteOf u e U E hsupp hinj hU hE hdeg X Del hDel
  let a : Item → MvPolynomial Site ℂ := fun C => markerPoly α H (c0 C) (iss C) (siteOf C) (u C) (e C)
  let w : Item → ℝ := fun C => markerEnv α (c0 C) (iss C) (U C) (E C)
  have hmk : ∀ C,
      MvPolynomial.eval (bPt α H) (a C) = c0 C * ∏ j ∈ iss C, (u C j + e C j) ∧
      MvPolynomial.eval 0 (a C) = c0 C * ∏ j ∈ iss C, u C j ∧
      (∀ z : Site → ℂ, (∀ i, ‖z i‖ ≤ 1) → ‖MvPolynomial.eval z (a C)‖ ≤ w C) ∧
      (∀ z : Site → ℂ, (∀ i, ‖z i‖ ≤ 1) →
        ‖MvPolynomial.eval z (a C) - MvPolynomial.eval 0 (a C)‖ ≤
          w C * ∑ i ∈ S.supp C, min 1 (α * H i)) ∧
      (∀ i : Site, MvPolynomial.degreeOf i (a C) ≤ if ∃ j ∈ iss C, siteOf C j = i then 1 else 0) :=
    fun C => N.b21_marker_poly_bounds (S.supp C) α hα H hH (c0 C) (iss C) (siteOf C) (u C) (e C)
      (U C) (E C) (hsupp C) (hinj C) (hU C) (hE C)
  have hdegA : ∀ A : Finset Item, S.Allowed A → ∀ i : Site,
      MvPolynomial.degreeOf i (∏ C ∈ A, a C) ≤ D := by
    intro A hA i
    calc MvPolynomial.degreeOf i (∏ C ∈ A, a C)
        ≤ ∑ C ∈ A, MvPolynomial.degreeOf i (a C) := MvPolynomial.degreeOf_prod_le i A a
      _ ≤ ∑ C ∈ A, (if ∃ j ∈ iss C, siteOf C j = i then 1 else 0) :=
          Finset.sum_le_sum fun C _ => (hmk C).2.2.2.2 i
      _ = (A.filter fun C => ∃ j ∈ iss C, siteOf C j = i).card := by
          simp [Finset.sum_boole]
      _ ≤ D := hdeg A hA i
  have hb21 := S.b21 a w η α hη hα H hH D (fun C => (hmk C).2.2.1) (fun C => (hmk C).2.2.2.1)
    hdegA X Del hDel
  have hev : MvPolynomial.eval (fun i => ((max 1 (α * H i) : ℝ) : ℂ))
      (S.partSumPoly a (Finset.univ \ Del)) =
      S.partSum (fun C => c0 C * ∏ j ∈ iss C, (u C j + e C j)) (Finset.univ \ Del) := by
    simp only [PlacementSys.partSumPoly, PlacementSys.partSum, map_sum, map_prod]
    refine Finset.sum_congr rfl fun A _ => Finset.prod_congr rfl fun C _ => (hmk C).1
  have h0 : ∑ C : Item, MvPolynomial.eval 0 (a C) = ∑ C : Item, c0 C * ∏ j ∈ iss C, u C j :=
    Finset.sum_congr rfl fun C _ => (hmk C).2.1
  rw [hev, h0] at hb21
  exact hb21

/-- **Target 1c**: Atomic FIX-6′ marked error monomial `(B21)` interface (`placement.md:45`; `A6A4-VERDICT` §5.1). -/
theorem target_b21_atomic_fix6 {Site : Type*} [DecidableEq Site]
    (S_C E : Finset Site) (hES : E ⊆ S_C) (hEne : E.Nonempty)
    (α P : ℝ) (hα : 0 < α) (hP : 0 ≤ P) (H : Site → ℝ) (hH : ∀ i, 0 ≤ H i)
    (c : ℂ) (hc : ‖c‖ ≤ P * ∏ i ∈ E, H i) :
    MvPolynomial.eval (bPt α H) (atomicErrPoly α H c E) = c ∧
    MvPolynomial.eval 0 (atomicErrPoly α H c E) = 0 ∧
    (∀ z : Site → ℂ, (∀ i, ‖z i‖ ≤ 1) →
      ‖MvPolynomial.eval z (atomicErrPoly α H c E)‖ ≤ atomicErrEnv α P E ∧
      ‖MvPolynomial.eval z (atomicErrPoly α H c E) - MvPolynomial.eval 0 (atomicErrPoly α H c E)‖ ≤
        atomicErrEnv α P E * ∑ i ∈ S_C, min 1 (α * H i)) ∧
    (∀ i : Site, MvPolynomial.degreeOf i (atomicErrPoly α H c E) ≤ if i ∈ E then 1 else 0) :=
  N.b21_atomic_fix6 S_C E hES hEne α P hα hP H hH c hc

/-! ## §2 Cluster 2 targets: `(B22)` exact expansion, stretch invariance, & sign cancellation -/

/-- **Target 2a**: `(B22)` single-label expansion, `(Z4)`-change linearity, and `(A20)` arrow-sum commutation (`placement.md:49–57`). -/
theorem target_b22_single_change_arrow (hA20 : A20ExactIface) :
    (∀ {R : Type*} [CommRing R] (pos n : ℕ) (M : Finset ℕ) (Kf : ℕ → R) (Kinf : R),
      kAtFirstMark pos n M Kf Kinf =
        Kinf + ∑ h ∈ Icc 1 n, (Kf h - Kinf) *
          ((if Disjoint M (forbWinAlt pos (some (h, true))) then (1 : R) else 0) -
            (if Disjoint M (forbWinAlt pos (some (h, false))) then (1 : R) else 0))) ∧
    (∀ {R : Type*} [CommRing R] (pos n : ℕ) (M : Finset ℕ) (Kf dKf : ℕ → R) (Kinf dKinf : R),
      kAtFirstMark pos n M (fun h => Kf h + dKf h) (Kinf + dKinf) =
        (Kinf + dKinf) + ∑ h ∈ Icc 1 n, ((Kf h - Kinf) + (dKf h - dKinf)) *
          ((if Disjoint M (forbWinAlt pos (some (h, true))) then (1 : R) else 0) -
            (if Disjoint M (forbWinAlt pos (some (h, false))) then (1 : R) else 0))) ∧
    (∀ (ε : ℝ), 0 < ε → ∀ (M20 : ℕ) {Tag : Type} [Fintype Tag] [DecidableEq Tag]
      (C : SC.Cover.CoverInst Tag) (reads : C.St → Finset Tag)
      (F : (C.Dm → C.St) → Prop) (pos n : ℕ) (M : Finset ℕ) (Kf : ℕ → ℂ) (Kinf : ℂ),
      C.Wf → (∀ τ, C.demM τ ≤ M20) → (∀ τ, C.othN τ ≤ M20) →
      (∀ S, reads S ⊆ C.mem S) →
      ((∃ x, ∀ S, S ≠ C.own x → C.tag x ∉ reads S) → kAtFirstMark pos n M Kf Kinf = 0) →
      (kAtFirstMark pos n M Kf Kinf ≠ 0 → ∀ f ∈ C.arrows, F f) →
      ∑ α ∈ b22Choices n, SC.Cover.arrowSum C ε M20
        (if Disjoint M (forbWinAlt pos α) then choiceW Kf Kinf α else 0) F =
      kAtFirstMark pos n M Kf Kinf) := by
  refine ⟨fun pos n M Kf Kinf => (N.b22_single_expand pos n M Kf Kinf).1,
    N.b22_change_and_arrow.1, ?_⟩
  intro ε hε M20 Tag _ _ C reads F pos n M Kf Kinf hW h1 h2 hcov hproj hfilt
  rw [← N.b22_change_and_arrow.{0}.2 C ε M20 F pos n M Kf Kinf]
  exact hA20 ε hε M20 C reads (kAtFirstMark pos n M Kf Kinf) F hW h1 h2 hcov hproj hfilt

/-- **Target 2b**: Full `(B22)` exact placement sum identity + wall/required deletion bound (`placement.md:59`). -/
theorem target_b22_placement_exact : B22PlacementExactStmt := by
  intro Opt Req _ _ _ _ U opt req W hU hUW hUR
  exact ⟨N.b22_placement_expand U opt req W hU,
    fun σR hσR => N.b22_del_meets_X U opt req W hU hUW hUR σR hσR⟩

/-- **Target 2b′**: `(B20)` upper bound directly on the original placement sum via `(B22)` expansion (`placement.md:31, 59`). -/
theorem target_b22_b20_bound {Opt Req : Type*} [Fintype Opt] [DecidableEq Opt]
    [Fintype Req] [DecidableEq Req] (U : Finset ℕ) (opt : Opt → BaseItem ℂ)
    (req : Req → BaseItem ℂ) (W : Finset ℕ)
    (hU : ∀ x : AltItem opt, (opt x.1.1).enlSupp x.1.2 ⊆ U)
    (hUW : W ⊆ U) (hUR : ∀ r σ, (req r).InternOK σ → (req r).enlSupp σ ⊆ U)
    (w : AltItem opt → ℝ) (hw : ∀ x, ‖altItemW opt x‖ ≤ w x) (η : ℝ) (hη : 0 < η) :
    ‖∑ A ∈ origAllowedSet opt req,
        (∏ r : Req, (req r).trueW (totMarks opt req W A)) *
        (∏ c ∈ A, (opt c).trueW (totMarks opt req W A))‖ ≤
      (∑ σR ∈ reqCompatChoices req W,
        ‖∏ r : Req, (req r).altW (σR r)‖ *
          Real.exp (η * ((W.card + ∑ r : Req, ((req r).enlSupp (σR r)).card : ℕ) : ℝ))) *
      Real.exp ((∑ x : AltItem opt, altItemW opt x).re +
        b20C η * (altPlacementSys U opt hU).Qsum η w Finset.univ) := by
  obtain ⟨hexp, hdel⟩ := target_b22_placement_exact U opt req W hU hUW hUR
  rw [hexp]
  calc ‖∑ σR ∈ reqCompatChoices req W,
          (∏ r : Req, (req r).altW (σR r)) *
          (altPlacementSys U opt hU).partSum (altItemW opt)
            (Finset.univ \ delReqWall opt req W σR)‖
      ≤ ∑ σR ∈ reqCompatChoices req W,
          ‖(∏ r : Req, (req r).altW (σR r)) *
          (altPlacementSys U opt hU).partSum (altItemW opt)
            (Finset.univ \ delReqWall opt req W σR)‖ := norm_sum_le _ _
    _ ≤ ∑ σR ∈ reqCompatChoices req W,
          (‖∏ r : Req, (req r).altW (σR r)‖ *
            Real.exp (η * ((W.card + ∑ r : Req, ((req r).enlSupp (σR r)).card : ℕ) : ℝ))) *
          Real.exp ((∑ x : AltItem opt, altItemW opt x).re +
            b20C η * (altPlacementSys U opt hU).Qsum η w Finset.univ) := by
        refine Finset.sum_le_sum fun σR hσR => ?_
        rw [norm_mul]
        have hb20 := (altPlacementSys U opt hU).b20 (altItemW opt) w hw η hη
          (liftU U (reqWallX req W σR)) (delReqWall opt req W σR) (hdel σR hσR).1
        have hcard : ((liftU U (reqWallX req W σR)).card : ℝ) ≤
            ((W.card + ∑ r : Req, ((req r).enlSupp (σR r)).card : ℕ) : ℝ) := by
          exact_mod_cast (hdel σR hσR).2
        have hexp' : Real.exp ((∑ x : AltItem opt, altItemW opt x).re +
              b20C η * (altPlacementSys U opt hU).Qsum η w Finset.univ +
              η * ((liftU U (reqWallX req W σR)).card : ℝ)) ≤
            Real.exp (η * ((W.card + ∑ r : Req, ((req r).enlSupp (σR r)).card : ℕ) : ℝ)) *
            Real.exp ((∑ x : AltItem opt, altItemW opt x).re +
              b20C η * (altPlacementSys U opt hU).Qsum η w Finset.univ) := by
          rw [← Real.exp_add]
          exact Real.exp_le_exp.2 (by nlinarith)
        calc ‖∏ r : Req, (req r).altW (σR r)‖ *
              ‖(altPlacementSys U opt hU).partSum (altItemW opt)
                (Finset.univ \ delReqWall opt req W σR)‖
            ≤ ‖∏ r : Req, (req r).altW (σR r)‖ *
                (Real.exp (η * ((W.card + ∑ r : Req, ((req r).enlSupp (σR r)).card : ℕ) : ℝ)) *
                Real.exp ((∑ x : AltItem opt, altItemW opt x).re +
                  b20C η * (altPlacementSys U opt hU).Qsum η w Finset.univ)) :=
              mul_le_mul_of_nonneg_left (hb20.trans hexp') (norm_nonneg _)
          _ = _ := by ring
    _ = _ := by rw [Finset.sum_mul]

/-- **Target 2c**: Preceding-stretch stopped scalar invariance (`placement.md:59`). -/
theorem target_b22_stretch_invar {R : Type*} [CommRing R] (pos hor gInt : ℕ)
    (origSuppSelf marksSelf Mext : Finset ℕ) (Kf : ℕ → R) (Kinf : R)
    (hg1 : 1 ≤ gInt) (hgn : gInt ≤ hor) (hmem : pos + gInt ∈ marksSelf)
    (hsub : Icc (pos + 1) (pos + gInt - 1) ⊆ origSuppSelf)
    (hdisSelf : Disjoint (Icc (pos + 1) (pos + gInt - 1)) marksSelf)
    (hdisExt : Disjoint origSuppSelf Mext) :
    firstGap pos hor (marksSelf ∪ Mext) = gInt ∧
    kAtFirstMark pos hor (marksSelf ∪ Mext) Kf Kinf = Kf gInt :=
  N.b22_stretch_invar pos hor gInt origSuppSelf marksSelf Mext Kf Kinf
    hg1 hgn hmem hsub hdisSelf hdisExt

/-- **Target 2d**: `(B22)` sign-flipping involution and unrestricted linear-sum isolated-stop
reduction over ANY `CommRing` (`placement.md:61`; discharges `SCB25.B22CancelIface` & `CopyB30.Hyps`). -/
theorem target_b22_linear_cancel : B22LinearCancelStmt := by
  intro Opt R _ _ _ opt
  obtain ⟨hmem, hinv, hne, hneg⟩ := N.b22_flip_involution opt
  have hiso := (N.b22_linear_iso opt).1
  have hzero : ∑ x ∈ Finset.univ \ isoAlt opt, altItemW opt x = 0 :=
    Finset.sum_involution (fun x _ => b22Flip opt x)
      (fun x hx => by rw [hneg x hx, add_neg_cancel]) (fun x hx _ => hne x hx)
      (fun x hx => hmem x hx) (fun x hx => hinv x hx)
  have hsum : ∑ x : AltItem opt, altItemW opt x = ∑ x ∈ isoAlt opt, altItemW opt x := by
    rw [← Finset.sum_sdiff (Finset.subset_univ (isoAlt opt)), hzero, zero_add]
  exact ⟨Finset.subset_univ _, hmem, hinv, hne, hneg, hsum, hiso⟩

/-- **Target 2d′**: Last issuing pivot has no finite stop in the isolated linear sum (`placement.md:61`). -/
theorem target_b22_last_pivot {Opt R : Type*} [Fintype Opt] [DecidableEq Opt] [CommRing R]
    (opt : Opt → BaseItem R) (c : Opt) (ℓ : Fin (opt c).nLab)
    (hlast : ∀ m ∈ (opt c).marks, m ≤ (opt c).labPos ℓ) :
    kAtFirstMark ((opt c).labPos ℓ) ((opt c).labHor ℓ) (opt c).marks
      ((opt c).labKf ℓ) ((opt c).labKinf ℓ) = (opt c).labKinf ℓ :=
  (N.b22_linear_iso opt).2 c ℓ hlast

/-! ## §3 Cluster 3 targets: `(B23)` decay, summability, & upstream bridges -/

/-- **Target 3a**: `(B23)` exponential decay, `ε, c` chosen before `C_B` (`placement.md:65–70`). -/
theorem target_b23_exists : B23ExistsStmt := by
  intro d ω ε' hd hω0 hω1 hε'
  have hlog : 0 < Real.log d := Real.log_pos (by exact_mod_cast (show 1 < d by omega))
  set μ := min ε' (Real.log d) with hμdef
  have hμ : 0 < μ := lt_min hε' hlog
  set ε := μ / 2
  set c := (1 - ω) * (μ / 2)
  have h1ω : 0 < 1 - ω := by linarith
  have hε : 0 < ε := by positivity
  have hc : 0 < c := by positivity
  refine ⟨ε, c, hε, hc, fun CB hCB => ?_⟩
  set C := Real.exp (c * CB / (1 - ω))
  have hC : 1 ≤ C := Real.one_le_exp (by positivity)
  refine ⟨C, hC, ?_⟩
  intro m m₀ h hm0 hmh
  have hcond : ε + c / (1 - ω) ≤ min ε' (Real.log d) := by
    have : c / (1 - ω) = μ / 2 := by dsimp [c]; field_simp [h1ω.ne']
    rw [this, ← hμdef]; dsimp [ε]; linarith
  exact N.b23_decay_explicit d ω CB ε ε' c hd hω0 hω1 hCB hc hcond m m₀ h hm0 hmh

/-- **Target 3a′**: `(B23)` summability over both signs and multi-label products (`placement.md:72`). -/
theorem target_b23_summable {d : ℕ} {ε' c η C Cinf : ℝ} (hc : 0 < c) (hη0 : 0 ≤ η) (hηc : η < c)
    (hC : 0 ≤ C) (hCinf : 0 ≤ Cinf) :
    (∀ (m₀ n : ℕ),
      ∑ h ∈ Icc 1 n, (2 : ℝ) * Real.exp (η * (h : ℝ)) *
        (C * ((d : ℝ)⁻¹) ^ m₀ * Real.exp (ε' * (m₀ : ℝ) - c * (h : ℝ))) ≤
      (2 * C / (1 - Real.exp (-(c - η)))) * ((d : ℝ)⁻¹) ^ m₀ * Real.exp (ε' * (m₀ : ℝ))) ∧
    (∀ (k : ℕ) (hor m₀ : Fin k → ℕ),
      ∑ σ ∈ Fintype.piFinset (fun ℓ : Fin k => b22Choices (hor ℓ)),
        ∏ ℓ : Fin k, Real.exp (η * (altHor (σ ℓ) : ℝ)) *
          (match σ ℓ with
            | none => Cinf * ((d : ℝ)⁻¹) ^ m₀ ℓ * Real.exp (ε' * (m₀ ℓ : ℝ))
            | some (h, _) => C * ((d : ℝ)⁻¹) ^ m₀ ℓ * Real.exp (ε' * (m₀ ℓ : ℝ) - c * (h : ℝ))) ≤
      ∏ ℓ : Fin k, (Cinf + 2 * C / (1 - Real.exp (-(c - η)))) *
        ((d : ℝ)⁻¹) ^ m₀ ℓ * Real.exp (ε' * (m₀ ℓ : ℝ))) :=
  N.b23_sum_signs hc hη0 hηc hC hCinf

/-- **Target 3b**: `(B23)` fed by frozen `SCStops.U3PathStmt` + `(U1)`, `eps, c` before `C_e` (`placement.md:65–67`). -/
theorem target_b23_of_u1_u3 (d : ℕ) : B23OfU1U3Stmt d := by
  intro hd hU3 ω ε' β hω0 hω1 hε' hβ0 hβlt
  set δ := min ε' (Real.log d) - β
  have hδ : 0 < δ := by linarith
  have h1ω : 0 < 1 - ω := by linarith
  set eps := δ / 2
  set c := (1 - ω) * (δ / 2)
  have heps : 0 < eps := by positivity
  have hc : 0 < c := by positivity
  have hcond1 : eps + c / (1 - ω) ≤ min ε' (Real.log d) := by
    have : c / (1 - ω) = δ / 2 := by dsimp [c]; field_simp [h1ω.ne']
    rw [this]; dsimp [eps, δ]; linarith
  have hcond2 : (eps + β) + c / (1 - ω) ≤ min ε' (Real.log d) := by
    have : c / (1 - ω) = δ / 2 := by dsimp [c]; field_simp [h1ω.ne']
    rw [this]; dsimp [eps, δ]; linarith
  refine ⟨eps, c, heps, hc, fun CB_u M Nst CB κ κ₁ Ce hCB hκ hκκ hCe => ?_⟩
  set C := Ce * Real.exp (c * CB / (1 - ω))
  have hC : 0 ≤ C := by positivity
  refine ⟨C, hC, ?_⟩
  intro Ω ι Λ Y Ex P K _ _ X hK6 hU1 Γ σ m₀ h hm0 hmh
  have hb1 := N.b23_decay_explicit d ω CB eps ε' c hd hω0 hω1 hCB hc hcond1 (X.m Γ) m₀ h hm0 hmh
  have hb2 := N.b23_decay_explicit d ω CB (eps + β) ε' c hd hω0 hω1 hCB hc hcond2
    (X.m Γ) m₀ h hm0 hmh
  refine ⟨?_, ?_⟩
  · have hAref : |X.Aref CB_u M Nst Γ σ| ≤ SCStops.Bm d Ce eps (X.m Γ) := by
      unfold SCStops.Sys.Aref
      split_ifs <;> exact hK6 Γ _ σ
    calc |X.Aref CB_u M Nst Γ σ|
        ≤ Ce * (((d : ℝ)⁻¹) ^ X.m Γ * Real.exp (eps * (X.m Γ : ℝ))) := by
          simpa [SCStops.Bm, mul_assoc] using hAref
      _ ≤ Ce * (Real.exp (c * CB / (1 - ω)) * ((d : ℝ)⁻¹) ^ m₀ *
            Real.exp (ε' * (m₀ : ℝ) - c * (h : ℝ))) :=
          mul_le_mul_of_nonneg_left hb1 hCe
      _ = C * ((d : ℝ)⁻¹) ^ m₀ * Real.exp (ε' * (m₀ : ℝ) - c * (h : ℝ)) := by
          dsimp [C]; ring
  · have hu3 := hU3 CB_u M Nst Ce eps β κ κ₁ hβ0 hκκ X hK6 hU1 Γ σ
    have hdsc0 : 0 ≤ X.dsc CB_u M Nst β κ κ₁ (X.slot Γ) σ := by
      unfold SCStops.Sys.dsc SCStops.Sys.dlo SCStops.Sys.dhi SCStops.cKap
      positivity
    have hmul : SCStops.Bm d Ce eps (X.m Γ) * Real.exp (β * (X.m Γ : ℝ)) =
        Ce * (((d : ℝ)⁻¹) ^ X.m Γ * Real.exp ((eps + β) * (X.m Γ : ℝ))) := by
      unfold SCStops.Bm
      rw [mul_assoc, mul_assoc, ← Real.exp_add, ← add_mul]
    calc |X.Clo CB_u M Nst Γ σ| + ∑ r ∈ Ico (X.NL CB_u M Nst Γ) (X.R (X.slot Γ)),
            Real.exp (κ * r) * |X.Chi CB_u M Nst Γ r σ|
        ≤ Ce * (((d : ℝ)⁻¹) ^ X.m Γ * Real.exp ((eps + β) * (X.m Γ : ℝ))) *
            X.dsc CB_u M Nst β κ κ₁ (X.slot Γ) σ := by
          rwa [hmul] at hu3
      _ ≤ Ce * (Real.exp (c * CB / (1 - ω)) * ((d : ℝ)⁻¹) ^ m₀ *
            Real.exp (ε' * (m₀ : ℝ) - c * (h : ℝ))) *
            X.dsc CB_u M Nst β κ κ₁ (X.slot Γ) σ := by
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb2 hCe) hdsc0
      _ = C * ((d : ℝ)⁻¹) ^ m₀ * Real.exp (ε' * (m₀ : ℝ) - c * (h : ℝ)) *
            X.dsc CB_u M Nst β κ κ₁ (X.slot Γ) σ := by
          dsimp [C]; ring

/-- Helper: `SC.Proj.dpow n ((1 - ε) * m) = ((n+1)⁻¹)^m * exp ((ε * log(n+1)) * m)`. -/
private theorem dpow_one_sub_eq (n m : ℕ) (ε : ℝ) :
    SC.Proj.dpow n ((1 - ε) * (m : ℝ)) =
      (((n + 1 : ℕ) : ℝ)⁻¹) ^ m * Real.exp ((ε * Real.log (n + 1 : ℕ)) * (m : ℝ)) := by
  have hdpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  unfold SC.Proj.dpow
  rw [Real.rpow_def_of_pos hdpos, inv_pow, ← Real.rpow_natCast, Real.rpow_def_of_pos hdpos,
    ← Real.exp_neg, ← Real.exp_add]
  congr 1; ring

/-- **Target 3c**: `(B23)` fed by frozen `SCShort.Z6Stmt` on concrete `switchUnionLen` (`placement.md:67`). -/
theorem target_b23_of_z6 (n : ℕ) : B23OfZ6Stmt n := by
  intro hn hZ6 hK1 hK1r hK6 hP hK4c lam ω ε' hlam0 hlam1 hω0 hω1 hε'
  set d := n + 1
  have hd : 2 ≤ d := hn
  have hlog : 0 < Real.log (d : ℕ) := Real.log_pos (by exact_mod_cast (show 1 < d by omega))
  set μ := min ε' (Real.log (d : ℕ)) with hμdef
  have hμ : 0 < μ := lt_min hε' hlog
  have h1ω : 0 < 1 - ω := by linarith
  set εz := min (1 / 2 : ℝ) (μ / (2 * Real.log (d : ℕ)))
  have hεz0 : 0 < εz := lt_min (by norm_num) (by positivity)
  have hεz1 : εz < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  set c := (1 - ω) * (μ / 2)
  have hc : 0 < c := by positivity
  have hcond : εz * Real.log (d : ℕ) + c / (1 - ω) ≤ min ε' (Real.log (d : ℕ)) := by
    have h1 : εz * Real.log (d : ℕ) ≤ μ / 2 := by
      calc εz * Real.log (d : ℕ) ≤ (μ / (2 * Real.log (d : ℕ))) * Real.log (d : ℕ) :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) hlog.le
        _ = μ / 2 := by field_simp [hlog.ne']
    have h2 : c / (1 - ω) = μ / 2 := by dsimp [c]; field_simp [h1ω.ne']
    rw [h2, ← hμdef]; linarith
  obtain ⟨L₀, hL₀, hZ6L⟩ := hZ6 hn hK1 hK1r hK6 hP hK4c lam εz hεz0 hεz1 hlam0 hlam1
  refine ⟨c, hc, L₀, hL₀, fun L hL => ?_⟩
  obtain ⟨b₀, hb₀, hZ6b⟩ := hZ6L L hL
  refine ⟨b₀, hb₀, fun b hb => ?_⟩
  obtain ⟨τ, Cz, hτ, hCz, hZ6inst⟩ := hZ6b b hb
  refine ⟨τ, hτ, fun Bbuf => ?_⟩
  set CB : ℝ := ((4 * Bbuf + 5 + L : ℕ) : ℝ)
  set C := Cz * Real.exp (c * CB / (1 - ω))
  refine ⟨C, by positivity, ?_⟩
  intro T0 hbal Ostar mult isWit θ hθ hmult W stopped J st σu σs hfeas w hw
  obtain ⟨-, hDel, hNab, -⟩ := hZ6inst Bbuf ω hω0 hω1 T0 hbal Ostar mult isWit θ hθ hmult
    J st σu σs hfeas w hw
  have hL1 : 1 ≤ L := le_trans hL₀ hL
  refine ⟨fun g z => ?_, fun q hq g z => ?_⟩
  · have hlen := N.b23_switch_union_len L Bbuf g hL1 ω hω0 hω1 J [z]
    have hb23 := N.b23_decay_explicit d ω CB (εz * Real.log (d : ℕ)) ε' c hd hω0 hω1
      (Nat.cast_nonneg _) hc hcond (SCShort.switchUnionLen L Bbuf ω g J [z])
      (SC.Proj.unionLen [z]) g hlen.1 hlen.2
    have h1 := (hDel g z).1
    rw [dpow_one_sub_eq] at h1
    calc ‖SCShort.z4Delta L b Bbuf ω g T0 J stopped st σu σs w z‖
        ≤ Cz * ((((d : ℕ) : ℝ)⁻¹) ^ SCShort.switchUnionLen L Bbuf ω g J [z] *
            Real.exp ((εz * Real.log (d : ℕ)) * (SCShort.switchUnionLen L Bbuf ω g J [z] : ℝ))) := h1
      _ ≤ Cz * (Real.exp (c * CB / (1 - ω)) * (((d : ℕ) : ℝ)⁻¹) ^ SC.Proj.unionLen [z] *
            Real.exp (ε' * (SC.Proj.unionLen [z] : ℝ) - c * (g : ℝ))) :=
          mul_le_mul_of_nonneg_left hb23 hCz
      _ = C * (((d : ℕ) : ℝ)⁻¹) ^ SC.Proj.unionLen [z] *
            Real.exp (ε' * (SC.Proj.unionLen [z] : ℝ) - c * (g : ℝ)) := by
          dsimp [C]; ring
  · have hlen := N.b23_switch_union_len L Bbuf g hL1 ω hω0 hω1 J [z, q]
    have hb23 := N.b23_decay_explicit d ω CB (εz * Real.log (d : ℕ)) ε' c hd hω0 hω1
      (Nat.cast_nonneg _) hc hcond (SCShort.switchUnionLen L Bbuf ω g J [z, q])
      (SC.Proj.unionLen [z, q]) g hlen.1 hlen.2
    have h1 := (hNab q hq).2 g z
    rw [dpow_one_sub_eq] at h1
    calc ‖SCShort.nablaQ
            (fun st' => SCShort.z4Delta L b Bbuf ω g T0 J stopped st' σu σs w z) st q‖
        ≤ Cz * ((((d : ℕ) : ℝ)⁻¹) ^ SCShort.switchUnionLen L Bbuf ω g J [z, q] *
            Real.exp ((εz * Real.log (d : ℕ)) * (SCShort.switchUnionLen L Bbuf ω g J [z, q] : ℝ))) := h1
      _ ≤ Cz * (Real.exp (c * CB / (1 - ω)) * (((d : ℕ) : ℝ)⁻¹) ^ SC.Proj.unionLen [z, q] *
            Real.exp (ε' * (SC.Proj.unionLen [z, q] : ℝ) - c * (g : ℝ))) :=
          mul_le_mul_of_nonneg_left hb23 hCz
      _ = C * (((d : ℕ) : ℝ)⁻¹) ^ SC.Proj.unionLen [z, q] *
            Real.exp (ε' * (SC.Proj.unionLen [z, q] : ℝ) - c * (g : ℝ)) := by
          dsimp [C]; ring

/-- **Target 3d**: `(B23)` fed by frozen `SCShort.Z10Stmt`, `ε, c` before `C₆, C₈` (`placement.md:65–67`). -/
theorem target_b23_of_z10 (n : ℕ) : B23OfZ10Stmt n := by
  intro hn hZ10 ω ε' hω0 hω1 hε'
  set d := n + 1
  have hd : 2 ≤ d := hn
  have hlog : 0 < Real.log (d : ℕ) := Real.log_pos (by exact_mod_cast (show 1 < d by omega))
  set μ := min ε' (Real.log (d : ℕ)) with hμdef
  have hμ : 0 < μ := lt_min hε' hlog
  have h1ω : 0 < 1 - ω := by linarith
  set τ1 := μ / 2
  set ε := τ1 / (2 * Real.log (d : ℕ))
  set c := (1 - ω) * (μ / 2)
  have hτ1 : 0 < τ1 := by positivity
  have hε : 0 < ε := by positivity
  have hc : 0 < c := by positivity
  have hεlog : ε * Real.log (d : ℕ) ≤ τ1 / 2 := by
    have : ε * Real.log (d : ℕ) = τ1 / 2 := by dsimp [ε]; field_simp [hlog.ne']
    linarith
  have hcond : τ1 + c / (1 - ω) ≤ min ε' (Real.log (d : ℕ)) := by
    have : c / (1 - ω) = μ / 2 := by dsimp [c]; field_simp [h1ω.ne']
    rw [this, ← hμdef]; dsimp [τ1]; linarith
  refine ⟨ε, c, hε, hc, fun a D1 C6 C8 CB ha hD1 hC6 hC8 hCB => ?_⟩
  obtain ⟨τ2, C10, hτ2, hC10, hZ10_1, -⟩ := hZ10 hn a D1 τ1 C6 C8 ha hD1 hτ1 hC6 hC8 ε hε hεlog
  set C := C10 * Real.exp (c * CB / (1 - ω))
  refine ⟨τ2, C, hτ2, by positivity, ?_⟩
  intro R m m₀ h Dval Wx bstar hm0 hmh hDv hWx hWb hD6 hD8
  have h1 := hZ10_1 R m Dval Wx bstar hDv hWx hWb hD6 hD8
  have hfac0 : 0 ≤ (if (R : ℝ) ≤ D1 * (m : ℝ) then (1 : ℝ) else bstar) := by
    split_ifs
    · exact zero_le_one
    · exact le_trans (mul_nonneg (Real.exp_pos _).le hWx) hWb
  have hdp : SC.Proj.dpow n (m : ℝ) = (((d : ℕ) : ℝ)⁻¹) ^ m := by
    have h0 := dpow_one_sub_eq n m 0
    simp only [sub_zero, one_mul, zero_mul, Real.exp_zero, mul_one] at h0
    exact h0
  have hb23 := N.b23_decay_explicit d ω CB τ1 ε' c hd hω0 hω1 hCB hc hcond m m₀ h hm0 hmh
  rw [hdp] at h1
  calc Real.exp (τ2 * (R : ℝ)) * Dval
      ≤ C10 * ((((d : ℕ) : ℝ)⁻¹) ^ m * Real.exp (τ1 * (m : ℝ))) *
          (if (R : ℝ) ≤ D1 * (m : ℝ) then 1 else bstar) := by
        simpa [mul_assoc] using h1
    _ ≤ C10 * (Real.exp (c * CB / (1 - ω)) * (((d : ℕ) : ℝ)⁻¹) ^ m₀ *
          Real.exp (ε' * (m₀ : ℝ) - c * (h : ℝ))) *
          (if (R : ℝ) ≤ D1 * (m : ℝ) then 1 else bstar) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb23 hC10) hfac0
    _ = C * (((d : ℕ) : ℝ)⁻¹) ^ m₀ * Real.exp (ε' * (m₀ : ℝ) - c * (h : ℝ)) *
          (if (R : ℝ) ≤ D1 * (m : ℝ) then 1 else bstar) := by
        dsimp [C]; ring

/-! ## §4 Cluster 4 targets: `(B24)` enlarged-support load & `(B23)` absorption, non-vacuity -/

/-- **Target 4a**: `(B24)` enlarged-support `Qsum` bound for `altPlacementSys` (`placement.md:74–78`). -/
theorem target_b24_enlarged_load {Opt R : Type*} [Fintype Opt] [DecidableEq Opt] [CommRing R]
    (U : Finset ℕ) (opt : Opt → BaseItem R)
    (hU : ∀ x : AltItem opt, (opt x.1.1).enlSupp x.1.2 ⊆ U)
    (P₀ : Opt → Finset ℕ) (rad₀ : Opt → ℕ → ℝ) (η η' : ℝ)
    (hη : 0 ≤ η) (hη' : 0 < η')
    (hrad₀ : ∀ c, ∀ j ∈ P₀ c, 0 ≤ rad₀ c j)
    (hcov₀ : ∀ c, ∀ i ∈ (opt c).origSupp, ∃ j ∈ P₀ c, |((i : ℤ) - (j : ℤ) : ℝ)| ≤ rad₀ c j)
    (hpos : ∀ c (ℓ : Fin (opt c).nLab), (opt c).labPos ℓ ∈ P₀ c)
    (w : AltItem opt → ℝ) (hw : ∀ x, 0 ≤ w x) (p : ℕ → ℝ)
    (hp : ∀ j : ℕ,
      ∑ c : Opt, (if j ∈ P₀ c then
        Real.exp (η * ((opt c).origSupp.card : ℝ) + η' * rad₀ c j) *
          ∑ σ : {σ // (opt c).InternOK σ},
            (∏ ℓ : Fin (opt c).nLab, Real.exp ((η + η') * (altHor (σ.1 ℓ) : ℝ))) *
              w ⟨⟨c, σ.1⟩, σ.2⟩
        else 0) ≤ p j) :
    (altPlacementSys U opt hU).Qsum η w Finset.univ ≤
      b24C η' * ∑ j ∈ Finset.univ.biUnion P₀, p j ^ 2 := by
  classical
  let PZ : AltItem opt → Finset ℤ := fun x => (P₀ x.1.1).image (fun j : ℕ => (j : ℤ))
  let radZ : AltItem opt → ℤ → ℝ := fun x j => radEnl opt rad₀ x j.toNat
  let pZ : ℤ → ℝ := fun j => if 0 ≤ j then p j.toNat else 0
  have hcov : ∀ x : AltItem opt, ∀ i ∈ (altPlacementSys U opt hU).supp x,
      ∃ j ∈ PZ x, |((i.1 : ℤ) - j : ℝ)| ≤ radZ x j := by
    intro x i hi
    obtain ⟨j, hj, hle⟩ := (N.b24_alt_cover_and_load.{0, _, _}.2 U opt hU P₀ rad₀ η η' hη hη'.le
      hrad₀ hcov₀ hpos w hw x).1 i hi
    refine ⟨(j : ℤ), Finset.mem_image.mpr ⟨j, hj, rfl⟩, ?_⟩
    simpa [radZ] using hle
  have hpZ : ∀ j : ℤ, ∑ x : AltItem opt,
      (if j ∈ PZ x then (altPlacementSys U opt hU).vw η w x * Real.exp (η' * radZ x j) else 0) ≤
      pZ j := by
    intro j
    by_cases hj0 : 0 ≤ j
    · set k := j.toNat
      have hkj : (k : ℤ) = j := Int.toNat_of_nonneg hj0
      rw [← hkj]
      simp only [pZ, Int.natCast_nonneg, ↓reduceIte, Int.toNat_natCast]
      have hmem : ∀ x : AltItem opt, ((k : ℤ) ∈ PZ x) ↔ (k ∈ P₀ x.1.1) := by
        intro x; simp [PZ]
      have h1 : ∑ x : AltItem opt,
            (if (k : ℤ) ∈ PZ x then (altPlacementSys U opt hU).vw η w x *
              Real.exp (η' * radEnl opt rad₀ x k) else 0) ≤
          ∑ x : AltItem opt,
            (if k ∈ P₀ x.1.1 then
              Real.exp (η * ((opt x.1.1).origSupp.card : ℝ) + η' * rad₀ x.1.1 k) *
                (∏ ℓ : Fin (opt x.1.1).nLab, Real.exp ((η + η') * (altHor (x.1.2 ℓ) : ℝ))) * w x
              else 0) := by
        refine Finset.sum_le_sum fun x _ => ?_
        rw [if_congr (hmem x) rfl rfl]
        split_ifs
        · exact (N.b24_alt_cover_and_load.{0, _, _}.2 U opt hU P₀ rad₀ η η' hη hη'.le
            hrad₀ hcov₀ hpos w hw x).2 k
        · exact le_rfl
      have h2 : ∑ x : AltItem opt,
            (if k ∈ P₀ x.1.1 then
              Real.exp (η * ((opt x.1.1).origSupp.card : ℝ) + η' * rad₀ x.1.1 k) *
                (∏ ℓ : Fin (opt x.1.1).nLab, Real.exp ((η + η') * (altHor (x.1.2 ℓ) : ℝ))) * w x
              else 0) =
          ∑ c : Opt, (if k ∈ P₀ c then
            Real.exp (η * ((opt c).origSupp.card : ℝ) + η' * rad₀ c k) *
              ∑ σ : {σ // (opt c).InternOK σ},
                (∏ ℓ : Fin (opt c).nLab, Real.exp ((η + η') * (altHor (σ.1 ℓ) : ℝ))) *
                  w ⟨⟨c, σ.1⟩, σ.2⟩
            else 0) := by
        let e : AltItem opt ≃ (c : Opt) × {σ // (opt c).InternOK σ} :=
          { toFun := fun x => ⟨x.1.1, ⟨x.1.2, x.2⟩⟩
            invFun := fun y => ⟨⟨y.1, y.2.1⟩, y.2.2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        have hsum_e :
            (∑ x : AltItem opt,
              if k ∈ P₀ x.1.1 then
                Real.exp (η * ((opt x.1.1).origSupp.card : ℝ) + η' * rad₀ x.1.1 k) *
                  (∏ ℓ : Fin (opt x.1.1).nLab, Real.exp ((η + η') * (altHor (x.1.2 ℓ) : ℝ))) * w x
              else 0) =
            ∑ y : (c : Opt) × {σ // (opt c).InternOK σ},
              if k ∈ P₀ y.1 then
                Real.exp (η * ((opt y.1).origSupp.card : ℝ) + η' * rad₀ y.1 k) *
                  (∏ ℓ : Fin (opt y.1).nLab, Real.exp ((η + η') * (altHor (y.2.1 ℓ) : ℝ))) *
                  w ⟨⟨y.1, y.2.1⟩, y.2.2⟩
              else 0 :=
          Fintype.sum_equiv e _ _ (fun x => by cases x; rfl)
        rw [hsum_e, Fintype.sum_sigma]
        refine Finset.sum_congr rfl fun c _ => ?_
        by_cases hk : k ∈ P₀ c
        · simp only [hk, ↓reduceIte, Finset.mul_sum]
          refine Finset.sum_congr rfl fun σ _ => by ring
        · simp [hk]
      exact (h1.trans_eq h2).trans (hp k)
    · have hnot : ∀ x : AltItem opt, (j : ℤ) ∉ PZ x := by
        intro x hx
        obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hx
        exact hj0 (Int.natCast_nonneg k)
      simp [pZ, hj0, hnot]
  have hb24 := (N.b24_alt_cover_and_load.{_, 0, 0}.1 U (altPlacementSys U opt hU) η η' hη' w hw PZ radZ pZ
    hcov hpZ).2
  have hbiU : Finset.univ.biUnion PZ ⊆ (Finset.univ.biUnion P₀).image (fun j : ℕ => (j : ℤ)) := by
    intro j hj
    obtain ⟨x, -, hx⟩ := Finset.mem_biUnion.mp hj
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_image.mpr ⟨k, Finset.mem_biUnion.mpr ⟨x.1.1, Finset.mem_univ _, hk⟩, rfl⟩
  have hsumle : ∑ j ∈ Finset.univ.biUnion PZ, pZ j ^ 2 ≤ ∑ j ∈ Finset.univ.biUnion P₀, p j ^ 2 := by
    calc ∑ j ∈ Finset.univ.biUnion PZ, pZ j ^ 2
        ≤ ∑ j ∈ (Finset.univ.biUnion P₀).image (fun j : ℕ => (j : ℤ)), pZ j ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hbiU fun _ _ _ => sq_nonneg _
      _ = ∑ j ∈ Finset.univ.biUnion P₀, p j ^ 2 := by
          rw [Finset.sum_image (g := fun j : ℕ => (j : ℤ))
            (fun _ _ _ _ h => Int.natCast_inj.mp h)]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp [pZ]
  exact hb24.trans (mul_le_mul_of_nonneg_left hsumle (sq_nonneg _))

/-- **Target 5**: P16 non-vacuity witnesses (`placement.md` §§2–4). -/
theorem target_place_nonvac : NonVacStmt := N.place_nonvac

end CritFPTAS.SCPlace
