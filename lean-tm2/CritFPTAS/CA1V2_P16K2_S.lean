import CritFPTAS.CA1V2_P16K2_I
import CritFPTAS.CA1V2_P16K_P1

/-!
# P16K2-S. The alternative second freeze on agy's dart-extended sites (p16-v2, 2026-12-26)

reports/P16K2-plan.md §5. Route C (CA1V2_P16K2_I.lean) keeps the time-site gas
`Fibre.optional` and prices darts by `cDart`; the dart coupling then sits in `cDart` (inside the
R5/R2 sums) and in the dart Mayer terms of the time-site exponent. Route S puts the matrix output
darts into the site space, `Site' x = Fin (t+1) ⊕ D8.Dart x` (`altAgy.footprint'`):

* the optional gas `optionalS S' = ∑_{isOpt, footprint' ⊆ S'} raw` is hard-core on `Site'`;
* the class sums `restrictS D k S'` restrict by `footprint'`; `restrictS D k univ = inner D k`,
  so the signed bound (`Connected.estimate`) holds on `Site'` unchanged (`signedS_bound`);
* (W2) on `Site'` (`P1aS`) is exactly hard-core, so `dom` costs nothing beyond the support price
  `e^{δK (|fp| + |dts|)}` (`fineSysS_dom`, from `P1aS` and the **frozen** `P16K.P1b`);
* the dart coupling enters the exponent only through the `b20C · Qsum` load at dart sites.

## Proved here (no `sorry`, standard axioms)

`optionalS_empty`, `restrictS_univ`, `signedS_bound`, `card_footprint'`, `fineSysS_dom`,
`sysOfS`, `kbd_of_fineCoreS`, `kbdGoal_of_T2_fineCoreS`, `r5S_of_P3DS`,
`fineCoreInteriorS_of_v2S`, **`kbdGoal_of_v2S : (∀ T2) → (∀ T3) → P1aS → P16K.P1b → P3DS → P4cS →
P16.KbdGoal`**, `kbdGoal_of_v2S'` (split), `kbdGoal_of_v2S_ws` (with `P1.p1b_of_wallSplit`).
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K2S
open Finset MeasureTheory AH SCB25 ReadoutAsm CA2 SC.Phi SCProb Predict P16 P16K P16K2
open Classical

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

/-! ## 1. The gas and the class sums on `Site'` -/

section Gas
variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par)
  (x : Instc d) (w : Word d x.t)

/-- The `Site'` footprint (time sites and matrix output darts) of a placement index. -/
def fpS (i : Fin (D8.placements (plan hd Q ε h) p x w).length) : Finset (altAgy.Site' x) :=
  altAgy.footprint' (plan hd Q ε h) x ((D8.placements (plan hd Q ε h) p x w).get i)

variable (η : D6.Sample (plan hd Q ε h) p x) (a : D7.Cover (plan hd Q ε h) p x) (u : U3)
  (z v : ℂ) (θ : Fin x.t → Fin m)

/-- **The optional gas on `Site'`**: optional placements with `Site'` footprint in `S`. -/
def optionalS (S : Finset (altAgy.Site' x)) : ℂ :=
  ∑ i ∈ univ.filter (fun i : Fin (D8.placements (plan hd Q ε h) p x w).length =>
      altAgy.isOpt (plan hd Q ε h) p x ((D8.placements (plan hd Q ε h) p x w).get i) ∧
        fpS hd Q ε h p x w i ⊆ S),
    Fibre.raw hd Q ε h p x w η a u z v θ i

/-- **The class sums restricted to `Site'` sets** (as `Fibre.restrict`, with `footprint'`). -/
def restrictS (D : Witness.Sig (permBare x.P w)) (k : Copies.Key d x.t)
    (S : Finset (altAgy.Site' x)) : ℂ :=
  ∑ i ∈ ((univ.filter (fun i => Copies.label hd Q ε h p x w i = k)).filter
      (fun i => Copies.signature hd Q ε h p x w i = D)).filter
        (fun i => fpS hd Q ε h p x w i ⊆ S),
    Fibre.raw hd Q ε h p x w η a u z v θ i

theorem restrictS_univ (D : Witness.Sig (permBare x.P w)) (k : Copies.Key d x.t) :
    restrictS hd Q ε h p x w η a u z v θ D k univ =
      Copies.inner hd Q ε h p x w η a u z v θ D k := by
  simp only [restrictS, subset_univ, filter_true]
  rfl

/-- The gas is normalized: only the empty placement has an empty `Site'` footprint. -/
theorem optionalS_empty (hx : OK (plan hd Q ε h).K ε p x) (hw : x.P.live w) :
    optionalS hd Q ε h p x w η a u z v θ ∅ = 1 := by
  classical
  have hc := (missing_proof hd Q ε h p x hx w (x.P.sdl_bareLive_of_live w hw)).1
  change (D8.placements (plan hd Q ε h) p x w).countP List.isEmpty = 1 at hc
  refine Eq.trans ?_ ((Fibre.sum_nil (D8.placements (plan hd Q ε h) p x w)).trans
    (by rw [hc, Nat.cast_one]))
  unfold optionalS fpS
  rw [sum_filter]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : (D8.placements (plan hd Q ε h) p x w).get i = []
  · have hr := (Fibre.nil_raw hd Q ε h p x w η a u z v θ i hi).2.2
    have h1 : altAgy.isOpt (plan hd Q ε h) p x ((D8.placements (plan hd Q ε h) p x w).get i) := by
      rw [hi]; exact altAgy.isOpt_nil _ _ _
    have h2 : altAgy.footprint' (plan hd Q ε h) x ((D8.placements (plan hd Q ε h) p x w).get i)
        ⊆ ∅ := (altAgy.footprint'_subset_empty_iff _ x _).mpr hi
    rw [if_pos ⟨h1, h2⟩, if_pos hi, hr]
  · rw [if_neg hi, if_neg]
    rintro ⟨-, hs⟩
    exact hi ((altAgy.footprint'_subset_empty_iff _ x _).mp hs)

/-- **The signed bound on `Site'`** (`Connected.estimate`, as `Fibre.signed_bound`). -/
theorem signedS_bound (hx : OK (plan hd Q ε h).K ε p x) (hw : x.P.live w) {δ : ℝ} (hδ : 0 < δ)
    (D : Witness.Sig (permBare x.P w)) (k : Copies.Key d x.t) :
    ‖Copies.normalized hd Q ε h p x w η a u z v θ D k‖ ≤
      Real.exp (Connected.exponent (optionalS hd Q ε h p x w η a u z v θ) δ) *
        (Connected.cost (optionalS hd Q ε h p x w η a u z v θ)
          (restrictS hd Q ε h p x w η a u z v θ D k) δ /
            Witness.wt (permBare x.P w) (D0.base0 hd ε h) (KBDTol.ρ (D0.tolerance hd ε h)) D) := by
  have hp := Witness.price (permBare x.P w) (zero_lt_one.trans_le (D0.base0_ge hd ε h))
    (D0.tolerance_pos hd ε h).2.2.2.2.1 D
  rw [Copies.normalized, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp,
    ← restrictS_univ, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right
    (Connected.estimate _ _ (optionalS_empty hd Q ε h p x w η a u z v θ hx hw) hδ) hp.le

/-- The `Site'` footprint counts the time footprint and the darts. -/
theorem card_footprint' (c : List (Part d x.t)) :
    (altAgy.footprint' (plan hd Q ε h) x c).card =
      (Fibre.footprint (plan hd Q ε h) c).card + (altAgy.matDarts x c).card := by
  rw [altAgy.footprint'_eq_union, card_union_of_disjoint, card_image_of_injective _ Sum.inl_injective,
    card_image_of_injective _ Sum.inr_injective]
  refine disjoint_left.mpr fun s hs₁ hs₂ => ?_
  obtain ⟨_, _, h1⟩ := mem_image.mp hs₁
  obtain ⟨_, _, h2⟩ := mem_image.mp hs₂
  rw [← h1] at h2
  cases h2

end Gas

/-! ## 2. The component system and the target on `Site'` -/

section Fine
variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par)
  (x : Instc d)

/-- A component system for the `Site'` class sums. -/
abbrev FineS (w : Word d x.t) (η : D6.Sample (plan hd Q ε h) p x)
    (a : D7.Cover (plan hd Q ε h) p x) (u : U3) (z v : ℂ) (θ : Fin x.t → Fin m) (δ : ℝ) :=
  altCore.FineSys x.P w (optionalS hd Q ε h p x w η a u z v θ)
    (restrictS hd Q ε h p x w η a u z v θ) δ

/-- **The `Site'` interior core** (R5 with the `Site'` exponent, R2 corrected squared form). -/
def FineReqCoreS (r : Input hd Q ε h p x) (u : U3) (z v : ℂ) (C : ℝ) : Prop :=
  ∀ w : Word d x.t, x.P.live w → maskBare x.P x.n x.T w ≠ 0 →
  ∀ (η : D6.Sample (plan hd Q ε h) p x), η.1 ∈ indepSets x.P.G x.P.S →
  ∀ a : D7.Cover (plan hd Q ε h) p x,
  ∀ θ : Fin x.t → Fin m, ∃ δ : ℝ, 0 < δ ∧
    ∃ S : FineS hd Q ε h p x w η a u z v θ δ,
      Connected.exponent (optionalS hd Q ε h p x w η a u z v θ) δ +
          S.unmarked (altCore.cperm hd ε h) ≤
        linear (play hd Q ε h p x (altAgy.euStatic hd Q ε h p x) r
            (Score.view hd Q ε h p x η) a u z v) w +
          (D0.tolerance hd ε h).χ * scoreE hd Q ε h p x w η a / 2 +
            Real.log (D0.base0 hd ε h) ∧
      ∑ j, S.markedAt (altCore.cperm hd ε h) j ^ 2 ≤
        2 * (C * (plan hd Q ε h).K.ρu) ^ 2 * P4R.schurM hd ε h * scoreE hd Q ε h p x w η a

/-- **The `Site'` interior** (constants first). -/
def FineCoreInteriorS (C : ℝ) : Prop :=
  (plan hd Q ε h).block.g < x.t → x.t < x.P.S.card →
  (∃ w : Word d x.t, x.P.live w ∧ maskBare x.P x.n x.T w ≠ 0) →
  ∀ u : U3, u ≠ 0 → (∀ j, ‖u j‖ ≤ (plan hd Q ε h).K.ρu) →
  ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ Real.exp (plan hd Q ε h).K.ν →
  ∀ v ∈ InterpLog.tube (plan hd Q ε h).K.rv,
  ∃ r : Input hd Q ε h p x, FineReqCoreS hd Q ε h p x r u z v C

/-- `out.kbd` at one instance from (T2) at `C` and the `Site'` interior
(`P16K.P4R.kbd_of_fineCoreC` with the `Site'` gas). -/
theorem kbd_of_fineCoreS (hx : OK (plan hd Q ε h).K ε p x) {C : ℝ}
    (hT2 : D0.tube hd ε h ≤ altAgyR2.tubeR2 hd ε h C (altAgyR2.G_R2 hd ε))
    (hc : FineCoreInteriorS hd Q ε h p x C) :
    KBDBody hd x.P Q (make hd Q ε h p x).kit.model.base.phiAt
      (plan hd Q ε h).K.ρu (plan hd Q ε h).K.ν (plan hd Q ε h).K.rv (plan hd Q ε h).K.CB
        x.n x.T := by
  by_cases ht : x.t ≤ (plan hd Q ε h).block.g
  · exact Short.kbd_short hd Q ε h p x hx ht
  by_cases hn : x.P.S.card ≤ x.t
  · exact kbd_long hd Q ε h p x hx hn
  by_cases hm : ∃ w : Word d x.t, x.P.live w ∧ maskBare x.P x.n x.T w ≠ 0
  · intro u hu z hz v hv
    by_cases hz' : z = 0
    · subst z
      exact zero_cost_bound hd Q ε h p x hx u hv
    by_cases hu' : u = 0
    · subst u
      exact zero_input_bound hd Q ε h p x hx z hv
    obtain ⟨r, hr⟩ := hc (lt_of_not_ge ht) (lt_of_not_ge hn) hm u hu' hu z hz' hz v hv
    have ht1 : 1 ≤ x.t := by omega
    have hconst := altAgyR2.constR2_of_tube hd ε h Q (altAgyR2.G_R2 hd ε) hT2 (C := C)
    have hB := zero_lt_one.trans_le (D0.base0_ge hd ε h)
    have hρ := (D0.tolerance_pos hd ε h).2.2.2.2.1
    refine altAgyR2.square_of_live_indep hd Q ε h p x hx hu hz hv
      (altAgy.euStatic hd Q ε h p x) r
      (altAgy.euStatic_nonneg hd Q ε h p x) (altAgy.euStatic_paid hd Q ε h p x ht1) ?_
    intro w hw hmask η hη a θ D
    obtain ⟨δ, hδ, S, hR5, hsq⟩ := hr w hw hmask η hη a θ
    have hE0 := P4R.scoreE_nonneg hd Q ε h p x w η a
    refine S.budget hB hρ (Copies.names hd Q ε h p x w) D _ (E := Connected.exponent
      (optionalS hd Q ε h p x w η a u z v θ) δ) (fun k _ =>
        signedS_bound hd Q ε h p x w η a u z v θ hx hw hδ D k) hR5 ?_
    refine hsq.trans (mul_le_mul_of_nonneg_right ?_ hE0)
    have hc' : 2 * (C * (plan hd Q ε h).K.ρu) ^ 2 *
        (altNamed.bound (1 / 2) (altAgyR2.thetaR2 hd ε) (altAgyR2.G_R2 hd ε) ^ 2 *
          D0.envelope hd ε h + 1) ≤ (D0.tolerance hd ε h).χ := hconst
    unfold P4R.schurM
    exact hc'
  · exact kbd_zero_mask hd Q ε h p x hx fun w hw => by_contra fun he => hm ⟨w, hw, he⟩

end Fine

/-- **`P16.KbdGoal` from (T2) and the `Site'` interior at `C_PI`.** -/
theorem kbdGoal_of_T2_fineCoreS
    (hT2 : ∀ {d : ℕ} (hd : 2 ≤ d) (ε : ℝ) (h : 0 < ε), T2 hd ε h)
    (hc : ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
      (p : Par) (x : Instc d), OK (plan hd Q ε h).K ε p x →
        FineCoreInteriorS hd Q ε h p x (altOpusPI.C_PI hd ε h)) :
    P16.KbdGoal :=
  fun hd Q ε h p x hx => kbd_of_fineCoreS hd Q ε h p x hx (hT2 hd ε h) (hc hd Q ε h p x hx)

/-! ## 3. The concrete component system on `Site'` -/

section Comp
variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par)
  (x : Instc d) (w : Word d x.t) (η : D6.Sample (plan hd Q ε h) p x)
  (a : D7.Cover (plan hd Q ε h) p x) (u : U3) (z v : ℂ) (θ : Fin x.t → Fin m)

/-- **The component envelope on `Site'`**: the exact D8 weight and the support price
`e^{δK |footprint'|} = e^{δK (|fp| + |dts|)}`. -/
def WCS (γ : Comp hd Q ε h p x w) : ℝ :=
  ‖Fibre.raw hd Q ε h p x w η a u z v θ γ.1‖ *
    Real.exp (δK hd ε h * ((fpS hd Q ε h p x w γ.1).card : ℝ))

theorem WCS_nonneg (γ : Comp hd Q ε h p x w) : 0 ≤ WCS hd Q ε h p x w η a u z v θ γ := by
  unfold WCS
  positivity

/-- The unmarked component sum (R5 load) on `Site'`. -/
def unmarkedCS (c : ℝ) : ℝ :=
  ∑ γ : Comp hd Q ε h p x w, if singlesC hd Q ε h p x w γ = ∅ then
    WCS hd Q ε h p x w η a u z v θ γ * c ^ (sigC hd Q ε h p x w γ).card else 0

/-- The component sum marked at `j` (R2 load) on `Site'`. -/
def markedAtCS (c : ℝ) (j : Fin x.t) : ℝ :=
  ∑ γ : Comp hd Q ε h p x w, ∑ A : Finset (Fin x.t),
    if j ∈ A ∧ singlesC hd Q ε h p x w γ ⊆ A ∧ A ⊆ marksC hd Q ε h p x w γ then
      WCS hd Q ε h p x w η a u z v θ γ * c ^ (sigC hd Q ε h p x w γ).card else 0

end Comp

/-! ## 4. The pieces of route S -/

/-- **(P1aS) Structural (W2) on `Site'`**: each `Site'`-restricted class sum is the sum over its
required configurations of the configuration weight times the `Site'` optional gas on the
complement of its `Site'` footprint (the dart-filtered form of `P16K.P1a`). -/
def P1aS : Prop :=
  ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d),
  OK (plan hd Q ε h).K ε p x → (plan hd Q ε h).block.g < x.t → x.t < x.P.S.card →
  ∀ w : Word d x.t, x.P.live w → maskBare x.P x.n x.T w ≠ 0 →
  ∀ η : D6.Sample (plan hd Q ε h) p x, η.1 ∈ indepSets x.P.G x.P.S →
  ∀ (a : D7.Cover (plan hd Q ε h) p x) (u : U3) (z v : ℂ) (θ : Fin x.t → Fin m)
    (D : Witness.Sig (permBare x.P w)) (k : Copies.Key d x.t) (S : Finset (altAgy.Site' x)),
    restrictS hd Q ε h p x w η a u z v θ D k S =
      ∑ i ∈ (reqIdx hd Q ε h p x w D k).filter (fun i => fpS hd Q ε h p x w i ⊆ S),
        Fibre.raw hd Q ε h p x w η a u z v θ i *
          optionalS hd Q ε h p x w η a u z v θ (S \ fpS hd Q ε h p x w i)

/-- **(P3DS) R5 on `Site'`, Doob form** (as `P16K2.P3D`, with the `Site'` exponent and
`unmarkedCS`). -/
def P3DS : Prop :=
  ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d),
  T2 hd ε h → T3 hd ε h →
  OK (plan hd Q ε h).K ε p x → (plan hd Q ε h).block.g < x.t → x.t < x.P.S.card →
  (∃ w : Word d x.t, x.P.live w ∧ maskBare x.P x.n x.T w ≠ 0) →
  ∀ u : U3, u ≠ 0 → (∀ j, ‖u j‖ ≤ (plan hd Q ε h).K.ρu) →
  ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ Real.exp (plan hd Q ε h).K.ν →
  ∀ v ∈ InterpLog.tube (plan hd Q ε h).K.rv,
  ∃ G : Score.View hd Q ε h p x → D7.Cover (plan hd Q ε h) p x → List (Fin d) → ℝ,
  (∀ η : D6.Sample (plan hd Q ε h) p x, η.1 ∈ indepSets x.P.G x.P.S →
    ∀ (a : D7.Cover (plan hd Q ε h) p x) (b : Word d x.t), Good x b →
      changes (P16K.P3.condPot x.t (G (Score.view hd Q ε h p x η) a)) b ≤
        allowance hd Q ε h p x (altAgy.euStatic hd Q ε h p x) (Score.view hd Q ε h p x η) a b) ∧
  ∀ w : Word d x.t, x.P.live w → maskBare x.P x.n x.T w ≠ 0 →
  ∀ η : D6.Sample (plan hd Q ε h) p x, η.1 ∈ indepSets x.P.G x.P.S →
  ∀ (a : D7.Cover (plan hd Q ε h) p x) (θ : Fin x.t → Fin m),
    Connected.exponent (optionalS hd Q ε h p x w η a u z v θ) (δK hd ε h) +
        unmarkedCS hd Q ε h p x w η a u z v θ (altCore.cperm hd ε h) +
          P16K.P3.ext (G (Score.view hd Q ε h p x η) a) x.t [] ≤
      G (Score.view hd Q ε h p x η) a ((wordToList w).map rawSlot) +
        (D0.tolerance hd ε h).χ * scoreE hd Q ε h p x w η a / 2 + Real.log (D0.base0 hd ε h)

/-- **(P3aDS)** The optional part of `P3DS`: the `Site'` exponent and the Doob potential. -/
def P3aDS : Prop :=
  ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d),
  T2 hd ε h → T3 hd ε h →
  OK (plan hd Q ε h).K ε p x → (plan hd Q ε h).block.g < x.t → x.t < x.P.S.card →
  (∃ w : Word d x.t, x.P.live w ∧ maskBare x.P x.n x.T w ≠ 0) →
  ∀ u : U3, u ≠ 0 → (∀ j, ‖u j‖ ≤ (plan hd Q ε h).K.ρu) →
  ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ Real.exp (plan hd Q ε h).K.ν →
  ∀ v ∈ InterpLog.tube (plan hd Q ε h).K.rv,
  ∃ G : Score.View hd Q ε h p x → D7.Cover (plan hd Q ε h) p x → List (Fin d) → ℝ,
  (∀ η : D6.Sample (plan hd Q ε h) p x, η.1 ∈ indepSets x.P.G x.P.S →
    ∀ (a : D7.Cover (plan hd Q ε h) p x) (b : Word d x.t), Good x b →
      changes (P16K.P3.condPot x.t (G (Score.view hd Q ε h p x η) a)) b ≤
        allowance hd Q ε h p x (altAgy.euStatic hd Q ε h p x) (Score.view hd Q ε h p x η) a b) ∧
  ∀ w : Word d x.t, x.P.live w → maskBare x.P x.n x.T w ≠ 0 →
  ∀ η : D6.Sample (plan hd Q ε h) p x, η.1 ∈ indepSets x.P.G x.P.S →
  ∀ (a : D7.Cover (plan hd Q ε h) p x) (θ : Fin x.t → Fin m),
    Connected.exponent (optionalS hd Q ε h p x w η a u z v θ) (δK hd ε h) +
        P16K.P3.ext (G (Score.view hd Q ε h p x η) a) x.t [] ≤
      G (Score.view hd Q ε h p x η) a ((wordToList w).map rawSlot) +
        (D0.tolerance hd ε h).χ * scoreE hd Q ε h p x w η a / 4

/-- **(P3bDS)** The unmarked components on `Site'`: at most `χℰ/4 + log B₀` under (T2), (T3). -/
def P3bDS : Prop :=
  ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d),
  T2 hd ε h → T3 hd ε h →
  OK (plan hd Q ε h).K ε p x → (plan hd Q ε h).block.g < x.t → x.t < x.P.S.card →
  ∀ u : U3, u ≠ 0 → (∀ j, ‖u j‖ ≤ (plan hd Q ε h).K.ρu) →
  ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ Real.exp (plan hd Q ε h).K.ν →
  ∀ v ∈ InterpLog.tube (plan hd Q ε h).K.rv,
  ∀ w : Word d x.t, x.P.live w → maskBare x.P x.n x.T w ≠ 0 →
  ∀ η : D6.Sample (plan hd Q ε h) p x, η.1 ∈ indepSets x.P.G x.P.S →
  ∀ (a : D7.Cover (plan hd Q ε h) p x) (θ : Fin x.t → Fin m),
    unmarkedCS hd Q ε h p x w η a u z v θ (altCore.cperm hd ε h) ≤
      (D0.tolerance hd ε h).χ * scoreE hd Q ε h p x w η a / 4 + Real.log (D0.base0 hd ε h)

/-- **(P4cS)** R2 on `Site'`, corrected squared form, under (T2), (T3). -/
def P4cS : Prop :=
  ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d),
  T2 hd ε h → T3 hd ε h →
  OK (plan hd Q ε h).K ε p x → (plan hd Q ε h).block.g < x.t → x.t < x.P.S.card →
  ∀ u : U3, u ≠ 0 → (∀ j, ‖u j‖ ≤ (plan hd Q ε h).K.ρu) →
  ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ Real.exp (plan hd Q ε h).K.ν →
  ∀ v ∈ InterpLog.tube (plan hd Q ε h).K.rv,
  ∀ w : Word d x.t, x.P.live w → maskBare x.P x.n x.T w ≠ 0 →
  ∀ η : D6.Sample (plan hd Q ε h) p x, η.1 ∈ indepSets x.P.G x.P.S →
  ∀ (a : D7.Cover (plan hd Q ε h) p x) (θ : Fin x.t → Fin m),
    ∑ j, markedAtCS hd Q ε h p x w η a u z v θ (altCore.cperm hd ε h) j ^ 2 ≤
      2 * (altOpusPI.C_PI hd ε h * (plan hd Q ε h).K.ρu) ^ 2 * P4R.schurM hd ε h *
        scoreE hd Q ε h p x w η a

theorem p3DS_of_split (h3a : P3aDS) (h3b : P3bDS) : P3DS := by
  intro d m hd Q ε h p x hT2 hT3 hx ht hn hex u hu hu' z hz hz' v hv
  obtain ⟨G, hb, hl⟩ := h3a hd Q ε h p x hT2 hT3 hx ht hn hex u hu hu' z hz hz' v hv
  refine ⟨G, hb, fun w hw hm η hη a θ => ?_⟩
  have h1 := hl w hw hm η hη a θ
  have h2 := h3b hd Q ε h p x hT2 hT3 hx ht hn u hu hu' z hz hz' v hv w hw hm η hη a θ
  linarith

/-! ## 5. The assembly of route S -/

section Assembly
variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par)
  (x : Instc d)

/-- **`FineSys.dom` on `Site'` from `P1aS` and the frozen `P16K.P1b`**: exact hard-core form,
no dart envelope. -/
theorem fineSysS_dom (h1a : P1aS) (h1b : P16K.P1b) (hx : OK (plan hd Q ε h).K ε p x)
    (ht : (plan hd Q ε h).block.g < x.t) (hn : x.t < x.P.S.card)
    {w : Word d x.t} (hw : x.P.live w) (hm : maskBare x.P x.n x.T w ≠ 0)
    {η : D6.Sample (plan hd Q ε h) p x} (hη : η.1 ∈ indepSets x.P.G x.P.S)
    (a : D7.Cover (plan hd Q ε h) p x) (u : U3) (z v : ℂ) (θ : Fin x.t → Fin m)
    (D : Witness.Sig (permBare x.P w)) (k : Copies.Key d x.t) :
    Connected.cost (optionalS hd Q ε h p x w η a u z v θ)
        (restrictS hd Q ε h p x w η a u z v θ D k) (δK hd ε h) ≤
      ∑ ρ ∈ clsC hd Q ε h p x w D k, ∏ γ ∈ ρ, WCS hd Q ε h p x w η a u z v θ γ := by
  have hZ := optionalS_empty hd Q ε h p x w η a u z v θ hx hw
  have hA : altCore.CondForm (reqIdx hd Q ε h p x w D k) (fpS hd Q ε h p x w)
      (Fibre.raw hd Q ε h p x w η a u z v θ)
      (fun _ => optionalS hd Q ε h p x w η a u z v θ)
      (restrictS hd Q ε h p x w η a u z v θ D k) := fun S =>
    h1a hd Q ε h p x hx ht hn w hw hm η hη a u z v θ D k S
  obtain ⟨dec, hinj, hdec⟩ := h1b hd Q ε h p x hx ht hn w hw hm η hη a u z v θ D k
  refine (cost_le_condCost hZ hA (δK hd ε h)).trans ((sum_le_sum fun i hi => ?_).trans
    (sum_le_of_injOn hinj (fun i hi => (hdec i hi).1)
      (fun ρ _ => prod_nonneg fun γ _ => WCS_nonneg hd Q ε h p x w η a u z v θ γ)))
  obtain ⟨-, hr, hf, hdt⟩ := hdec i hi
  rw [altOpusPI.Decomp.cost_self _ hZ, mul_one]
  have hcard : (fpS hd Q ε h p x w i).card ≤
      ∑ γ ∈ dec i, (fpS hd Q ε h p x w γ.1).card := by
    unfold fpS
    simp only [card_footprint']
    rw [sum_add_distrib]
    exact Nat.add_le_add hf hdt
  unfold WCS
  rw [prod_mul_distrib, ← Real.exp_sum, ← Finset.mul_sum]
  have hP1 : 0 ≤ ∏ γ ∈ dec i, ‖Fibre.raw hd Q ε h p x w η a u z v θ γ.1‖ :=
    prod_nonneg fun γ _ => norm_nonneg _
  refine mul_le_mul hr (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ (δK_pos hd ε h).le))
    (Real.exp_pos _).le hP1
  exact_mod_cast hcard

/-- **The concrete component system on `Site'`**, given its `dom`. -/
def sysOfS {w : Word d x.t} {η : D6.Sample (plan hd Q ε h) p x}
    {a : D7.Cover (plan hd Q ε h) p x} {u : U3} {z v : ℂ} {θ : Fin x.t → Fin m}
    (hdom : ∀ D k, Connected.cost (optionalS hd Q ε h p x w η a u z v θ)
        (restrictS hd Q ε h p x w η a u z v θ D k) (δK hd ε h) ≤
      ∑ ρ ∈ clsC hd Q ε h p x w D k, ∏ γ ∈ ρ, WCS hd Q ε h p x w η a u z v θ γ) :
    FineS hd Q ε h p x w η a u z v θ (δK hd ε h) where
  Γ := Comp hd Q ε h p x w
  marks := marksC hd Q ε h p x w
  singles := singlesC hd Q ε h p x w
  sig := sigC hd Q ε h p x w
  W := WCS hd Q ε h p x w η a u z v θ
  W_nonneg := WCS_nonneg hd Q ε h p x w η a u z v θ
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
  cls_key := fun _ _ _ _ hρ hρ' =>
    (mem_filter.mp hρ).2.2.2.1.trans (mem_filter.mp hρ').2.2.2.1.symm
  dom := hdom

/-- R5 on `Site'` from the Doob form. -/
theorem r5S_of_P3DS (h3 : P3DS) (hT2 : T2 hd ε h) (hT3 : T3 hd ε h)
    (hx : OK (plan hd Q ε h).K ε p x) (ht : (plan hd Q ε h).block.g < x.t)
    (hn : x.t < x.P.S.card) (hex : ∃ w : Word d x.t, x.P.live w ∧ maskBare x.P x.n x.T w ≠ 0)
    {u : U3} (hu : u ≠ 0) (hu' : ∀ j, ‖u j‖ ≤ (plan hd Q ε h).K.ρu)
    {z : ℂ} (hz : z ≠ 0) (hz' : ‖z‖ ≤ Real.exp (plan hd Q ε h).K.ν)
    {v : ℂ} (hv : v ∈ InterpLog.tube (plan hd Q ε h).K.rv) :
    ∃ r : Input hd Q ε h p x,
    ∀ w : Word d x.t, x.P.live w → maskBare x.P x.n x.T w ≠ 0 →
    ∀ η : D6.Sample (plan hd Q ε h) p x, η.1 ∈ indepSets x.P.G x.P.S →
    ∀ (a : D7.Cover (plan hd Q ε h) p x) (θ : Fin x.t → Fin m),
      Connected.exponent (optionalS hd Q ε h p x w η a u z v θ) (δK hd ε h) +
          unmarkedCS hd Q ε h p x w η a u z v θ (altCore.cperm hd ε h) ≤
        linear (play hd Q ε h p x (altAgy.euStatic hd Q ε h p x) r
            (Score.view hd Q ε h p x η) a u z v) w +
          (D0.tolerance hd ε h).χ * scoreE hd Q ε h p x w η a / 2 +
            Real.log (D0.base0 hd ε h) := by
  obtain ⟨G, hb, hl⟩ := h3 hd Q ε h p x hT2 hT3 hx ht hn hex u hu hu' z hz hz' v hv
  let r : Input hd Q ε h p x := fun q a _ _ _ => hedge (P16K.P3.condPot x.t (G q a))
  refine ⟨r, fun w hw hm η hη a θ => ?_⟩
  have hg : Good x w := ⟨x.P.sdl_bareLive_of_live w hw, hm⟩
  have hb' : ∀ b, Good x b →
      variation (r (Score.view hd Q ε h p x η) a u z v) b ≤
        allowance hd Q ε h p x (altAgy.euStatic hd Q ε h p x) (Score.view hd Q ε h p x η) a b :=
    fun b hgb => (changes_bound _ hd b).trans (hb η hη a b hgb)
  have hlin := P16K.P3.linear_play_eq hd Q ε h p x (altAgy.euStatic hd Q ε h p x) r
    (Score.view hd Q ε h p x η) a u z v hb' w hg
  have he : G (Score.view hd Q ε h p x η) a ((wordToList w).map rawSlot) =
      linear (r (Score.view hd Q ε h p x η) a u z v) w +
        P16K.P3.ext (G (Score.view hd Q ε h p x η) a) x.t [] :=
    P16K.P3.linear_hedge_condPot hd (G (Score.view hd Q ε h p x η) a) w
  have h1 := hl w hw hm η hη a θ
  rw [hlin]
  linarith

/-- **The `Site'` interior from the route-S pieces** at one instance. -/
theorem fineCoreInteriorS_of_v2S (hT2 : T2 hd ε h) (hT3 : T3 hd ε h) (h1a : P1aS)
    (h1b : P16K.P1b) (h3 : P3DS) (h4 : P4cS) (hx : OK (plan hd Q ε h).K ε p x) :
    FineCoreInteriorS hd Q ε h p x (altOpusPI.C_PI hd ε h) := by
  intro ht hn hex u hu hu' z hz hz' v hv
  obtain ⟨r, hr⟩ := r5S_of_P3DS hd Q ε h p x h3 hT2 hT3 hx ht hn hex hu hu' hz hz' hv
  refine ⟨r, fun w hw hm η hη a θ => ?_⟩
  have hdom := fineSysS_dom hd Q ε h p x h1a h1b hx ht hn hw hm hη a u z v θ
  refine ⟨δK hd ε h, δK_pos hd ε h, sysOfS hd Q ε h p x hdom, ?_, ?_⟩
  · exact hr w hw hm η hη a θ
  · exact h4 hd Q ε h p x hT2 hT3 hx ht hn u hu hu' z hz hz' v hv w hw hm η hη a θ

end Assembly

/-- **`P16.KbdGoal` from route S**: (T2), (T3), `P1aS`, the frozen `P16K.P1b`, `P3DS`, `P4cS`. -/
theorem kbdGoal_of_v2S
    (hT2 : ∀ {d : ℕ} (hd : 2 ≤ d) (ε : ℝ) (h : 0 < ε), T2 hd ε h)
    (hT3 : ∀ {d : ℕ} (hd : 2 ≤ d) (ε : ℝ) (h : 0 < ε), T3 hd ε h)
    (h1a : P1aS) (h1b : P16K.P1b) (h3 : P3DS) (h4 : P4cS) : P16.KbdGoal :=
  kbdGoal_of_T2_fineCoreS hT2 fun hd Q ε h p x hx =>
    fineCoreInteriorS_of_v2S hd Q ε h p x (hT2 hd ε h) (hT3 hd ε h) h1a h1b h3 h4 hx

/-- The same with (P3DS) split. -/
theorem kbdGoal_of_v2S'
    (hT2 : ∀ {d : ℕ} (hd : 2 ≤ d) (ε : ℝ) (h : 0 < ε), T2 hd ε h)
    (hT3 : ∀ {d : ℕ} (hd : 2 ≤ d) (ε : ℝ) (h : 0 < ε), T3 hd ε h)
    (h1a : P1aS) (h1b : P16K.P1b) (h3a : P3aDS) (h3b : P3bDS) (h4 : P4cS) : P16.KbdGoal :=
  kbdGoal_of_v2S hT2 hT3 h1a h1b (p3DS_of_split h3a h3b) h4

/-- Route S with `P16K.P1b` from the wall split (`P1.p1b_of_wallSplit`). -/
theorem kbdGoal_of_v2S_ws
    (hT2 : ∀ {d : ℕ} (hd : 2 ≤ d) (ε : ℝ) (h : 0 < ε), T2 hd ε h)
    (hT3 : ∀ {d : ℕ} (hd : 2 ≤ d) (ε : ℝ) (h : 0 < ε), T3 hd ε h)
    (h1a : P1aS) (hWS : P16K.P1.WallSplit) (h3 : P3DS) (h4 : P4cS) : P16.KbdGoal :=
  kbdGoal_of_v2S hT2 hT3 h1a (P16K.P1.p1b_of_wallSplit hWS) h3 h4

end CritFPTAS.CA1V2J.P16.P16K2S
end
