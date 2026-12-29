import CritFPTAS.CA1V2_P16_alt_opusPI
import CritFPTAS.CA1V2_P16_core_Decomp

/-!
# P16 (`core`). What `CoreInterior` forces, and the component-level interior

reports/P16-core-report.md; combination.md:38, :85, :103 ((B21) at fixed required records, the
positive total of the required collections); ties.md:24 ((M2) total `exp (C a ℰ)`).

## 1. The blank class under `altOpusPI.ReqCore` (proved)

`reqCore_blank`: `ReqCore` forces, at every live word, sample and cover, a choice `δ θ > 0` with
`exponent(Z, δ) + cost(Z, R_{∅,blank}, δ) ≤ linear + χℰ/2 + log B₀`.
The blank class `R_{∅,blank}` contains every placement without centred priorities, so every
unmarked required component (unmarked `O` words, decorated obstacles, hit forecasts) and every
product of such components on disjoint footprints. Under (W2) its cost is the partition function
of that required gas; for independent components it is exactly `∏ (1 + ‖ω‖ e^δ)`
(`altCore.cost_reqGas`), which no affine bound dominates (`altCore.reqGas_cost_unbounded`). The marked
classes carry the same factor into every R2 load.
**Truth assessment: `CoreInterior C_PI` is false as soon as an instance has unmarked required
activity `≫ log ℰ`** (a long path with `Θ(t)` independent unmarked components whose weights are
bounded below). No concrete D8 instance is constructed here.

## 2. Component systems (proved, generic in the site space and the gas)

`FineSys P w Zg Rg δ`: a finite type of required components with free marks `marks`, singleton
free sites `singles ⊆ marks`, permanent signatures `sig`, envelopes `W ≥ 0`, and for every class
`(D, k)` a finite set `cls D k` of component configurations dominating the class cost
(`dom : cost(Zg, Rg D k, δ) ≤ ∑_{ρ ∈ cls D k} ∏_{γ ∈ ρ} W γ`, the consequence of (W2) with product
envelopes). Derived polymers `(γ, A)`, `singles γ ⊆ A ⊆ marks γ`, weight `W γ (B r)^{-|sig γ|}`.
* `classes_le_cost`: the normalized allowed class costs of one signature are dominated by the
  derived polymer cost.
* `budget`: a signed bound, R5 with `unmarked` and the squared loads `markedAt` give
  `Copies.Budget` (any site space: `Fibre.optional`, or the dart-extended `optional'` of
  CA1V2_P16_alt_agy_W2_Sites.lean).

## 3. Assemblies (proved)

* Kernel form: `FineCore` ⇒ `altAgyR2.PolymerJointR2Indep` (`polymerJointR2Indep_of_fineCore`,
  via `joint_le_cost`); `kbdGoal_of_T2_fine`: **(T2) + `FineInterior C_PI Γ_PI G_R2` ⇒
  `P16.KbdGoal`**.
* Squared form, the minimal revision of `altOpusPI.ReqCore`: `FineReqCore` (reqUnmarkedSum and
  reqMarkedSum replaced by component sums); `kbd_of_fineCore`, `kbdGoal_of_T2_fineCore`:
  **(T2) + `FineCoreInterior C_PI` ⇒ `P16.KbdGoal`**.
* CA1V2_P16_core_Coarse.lean: Kimi's coarse system is a `FineSys`, so `ReqCore ⇒ FineReqCore`
  and `CoreInterior ⇒ FineCoreInterior`: the revision only weakens the hypothesis.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.altCore
open Finset MeasureTheory AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words Predict P16

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

/-! ## 1. The blank class under `ReqCore` -/

section Blank
variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d)

local notation "L₀" => (plan hd Q ε h)
local notation "E₀" => (scoreB26 (D6.Grid L₀ p x) x.P (D6.hidden x L₀ p)
  (pay hd Q ε h p x (altAgy.euStatic hd Q ε h p x)) (D0.obstacle hd ε))

theorem allows_blank (w : Word d x.t) : Copies.Allows x.P w (Fibre.blank d x.t) ∅ := by
  refine ⟨empty_subset _, fun j _ v hv => ?_⟩
  simp [Fibre.blank] at hv

/-- The blank key is a name: the empty placement occurs (`missing_proof`) and has blank label. -/
theorem blank_mem_names (hx : OK (L₀).K ε p x) (w : Word d x.t) (hw : x.P.live w) :
    Fibre.blank d x.t ∈ Copies.names hd Q ε h p x w := by
  classical
  have hc := (missing_proof hd Q ε h p x hx w (x.P.sdl_bareLive_of_live w hw)).1
  change (D8.placements L₀ p x w).countP List.isEmpty = 1 at hc
  obtain ⟨c, hcm, hce⟩ := List.countP_pos_iff.mp (by rw [hc]; exact zero_lt_one)
  have hnil : c = [] := List.isEmpty_iff.mp hce
  obtain ⟨i, hi⟩ := List.mem_iff_get.mp hcm
  have hl : Copies.label hd Q ε h p x w i = Fibre.blank d x.t := by
    ext j : 1
    simp only [Copies.label, Copies.key, hi.trans hnil]
    simp [Fibre.blank, Copies.keep, ReplayScale.owners]
  exact mem_image.mpr ⟨i, mem_univ _, hl⟩

/-- The blank required polymer of Kimi's system is the full blank-class cost. -/
theorem reqWt_blank (hx : OK (L₀).K ε p x) (w : Word d x.t) (hw : x.P.live w)
    (η : D6.Sample L₀ p x) (a : D7.Cover L₀ p x) (u : U3) (z v : ℂ) (θ : Fin x.t → Fin m)
    (δ : ℝ) :
    altKimiR2.reqWt hd Q ε h p x w η a u z v θ δ
        ⟨Fibre.empty (permBare x.P w), ⟨Fibre.blank d x.t, blank_mem_names hd Q ε h p x hx w hw⟩,
          ∅⟩ =
      Connected.cost (Fibre.optional hd Q ε h p x w η a u z v θ)
        (Fibre.restrict hd Q ε h p x w η a u z v θ (Fibre.empty (permBare x.P w))
          (Fibre.blank d x.t)) δ := by
  have hB : D0.base0 hd ε h ≠ 0 := (zero_lt_one.trans_le (D0.base0_ge hd ε h)).ne'
  rw [altKimiR2.reqWt_eq]
  split_ifs with hA
  · unfold altKimiR2.reqCost
    have hW : Witness.wt (permBare x.P w) (D0.base0 hd ε h) (KBDTol.ρ (D0.tolerance hd ε h))
        (Fibre.empty (permBare x.P w)) = D0.base0 hd ε h := by
      simp [Witness.wt, Fibre.empty]
    dsimp only
    rw [hW, mul_div_cancel₀ _ hB]
  · exact absurd (allows_blank x w) hA

/-- **What `ReqCore` forces on the blank class**: the whole blank-class cost is added to the
exponent. -/
theorem reqCore_blank (hx : OK (L₀).K ε p x) {r : Input hd Q ε h p x} {u : U3} {z v : ℂ}
    {C : ℝ} (hc : altOpusPI.ReqCore hd Q ε h p x r u z v C) (w : Word d x.t)
    (hw : x.P.live w) (hm : maskBare x.P x.n x.T w ≠ 0) (η : D6.Sample L₀ p x)
    (hη : η.1 ∈ indepSets x.P.G x.P.S) (a : D7.Cover L₀ p x) :
    ∃ δ : (Fin x.t → Fin m) → ℝ, (∀ θ, 0 < δ θ) ∧ ∀ θ,
      Connected.exponent (Fibre.optional hd Q ε h p x w η a u z v θ) (δ θ) +
          Connected.cost (Fibre.optional hd Q ε h p x w η a u z v θ)
            (Fibre.restrict hd Q ε h p x w η a u z v θ (Fibre.empty (permBare x.P w))
              (Fibre.blank d x.t)) (δ θ) ≤
        linear (play hd Q ε h p x (altAgy.euStatic hd Q ε h p x) r
            (Score.view hd Q ε h p x η) a u z v) w +
          (D0.tolerance hd ε h).χ * E₀ w η a / 2 + Real.log (D0.base0 hd ε h) := by
  classical
  obtain ⟨δ, hδ, hR5, -⟩ := hc w hw hm η hη a
  refine ⟨δ, hδ, fun θ => ?_⟩
  have key : Connected.cost (Fibre.optional hd Q ε h p x w η a u z v θ)
      (Fibre.restrict hd Q ε h p x w η a u z v θ (Fibre.empty (permBare x.P w))
        (Fibre.blank d x.t)) (δ θ) ≤
      altKimiR2.reqUnmarkedSum hd Q ε h p x w η a u z v θ (δ θ) := by
    rw [← reqWt_blank hd Q ε h p x hx w hw η a u z v θ (δ θ)]
    unfold altKimiR2.reqUnmarkedSum
    exact single_le_sum (f := altKimiR2.reqWt hd Q ε h p x w η a u z v θ (δ θ))
      (fun γ _ => altKimiR2.reqWt_nonneg hd Q ε h p x w η a u z v θ (δ θ) γ)
      (mem_filter.mpr ⟨mem_univ _, rfl⟩)
  linarith [hR5 θ, key]

end Blank

/-! ## 2. Component systems (generic in the site space and the optional gas) -/

section FineGen
variable {V : Type} [Fintype V] [DecidableEq V] {d t : ℕ} (P : DirectedProblem V d)
  (w : Word d t) {ι : Type} [Fintype ι] [DecidableEq ι] (Zg : Finset ι → ℂ)
  (Rg : Witness.Sig (permBare P w) → Copies.Key d t → Finset ι → ℂ) (δ : ℝ)

/-- **A component system for the required parts** relative to an optional gas `Zg` and class
sums `Rg` (combination.md:38, :103; ties.md:5–29; words.md:136–140): components `γ` with free
marked sites `marks γ`, singleton free sites `singles γ ⊆ marks γ`, permanent signature `sig γ`
and envelope `W γ ≥ 0`; for each class `(D, k)` a finite set of configurations `cls D k`
(pairwise disjoint marks and signatures, signature union `D`, `Allows k J` read off the
components) whose product envelopes dominate the class cost. It is generic in the site space,
so it applies to `Fibre.optional` on `Fin (t+1)` and to dart-extended site spaces alike. -/
structure FineSys where
  Γ : Type
  [fin : Fintype Γ]
  [deq : DecidableEq Γ]
  marks : Γ → Finset (Fin t)
  singles : Γ → Finset (Fin t)
  sig : Γ → Finset ℕ
  W : Γ → ℝ
  W_nonneg : ∀ γ, 0 ≤ W γ
  singles_sub : ∀ γ, singles γ ⊆ marks γ
  cls : Witness.Sig (permBare P w) → Copies.Key d t → Finset (Finset Γ)
  cls_sep : ∀ D k, ∀ ρ ∈ cls D k, ∀ γ ∈ ρ, ∀ γ' ∈ ρ, γ ≠ γ' →
    Disjoint (marks γ) (marks γ') ∧ Disjoint (sig γ) (sig γ')
  cls_sig : ∀ D k, ∀ ρ ∈ cls D k, D.val = ρ.biUnion sig
  cls_allows : ∀ D k, ∀ ρ ∈ cls D k, ∀ J,
    Copies.Allows P w k J ↔ (ρ.biUnion singles ⊆ J ∧ J ⊆ ρ.biUnion marks)
  cls_key : ∀ D k k', ∀ ρ ∈ cls D k, ρ ∈ cls D k' → k = k'
  dom : ∀ D k, Connected.cost Zg (Rg D k) δ ≤ ∑ ρ ∈ cls D k, ∏ γ ∈ ρ, W γ

attribute [instance] FineSys.fin FineSys.deq

namespace FineSys
variable {P w Zg Rg δ}
variable (S : FineSys P w Zg Rg δ)

/-- The polymers of the derived system: a component with an allowed marked subset. -/
abbrev Poly := S.Γ × Finset (Fin t)

def pmk (q : S.Poly) : Finset (Fin t) := q.2

/-- Weight of a derived polymer; `c` is the price of one permanent site, `(B r)⁻¹`. -/
def pwt (c : ℝ) (q : S.Poly) : ℝ :=
  if S.singles q.1 ⊆ q.2 ∧ q.2 ⊆ S.marks q.1 then S.W q.1 * c ^ (S.sig q.1).card else 0

def pcompat (_ _ : S.Poly) : Bool := true

theorem pwt_nonneg {c : ℝ} (hc : 0 ≤ c) (q : S.Poly) : 0 ≤ S.pwt c q := by
  have := S.W_nonneg q.1
  unfold pwt
  split_ifs <;> positivity

/-- The unmarked component sum (the R5 load). -/
def unmarked (c : ℝ) : ℝ :=
  ∑ γ, if S.singles γ = ∅ then S.W γ * c ^ (S.sig γ).card else 0

/-- The component sum marked at `j` (the R2 load), one term per allowed marked subset. -/
def markedAt (c : ℝ) (j : Fin t) : ℝ :=
  ∑ γ, ∑ A : Finset (Fin t),
    if j ∈ A ∧ S.singles γ ⊆ A ∧ A ⊆ S.marks γ then S.W γ * c ^ (S.sig γ).card else 0

theorem unmarked_eq (c : ℝ) :
    ∑ q ∈ univ.filter (fun q : S.Poly => S.pmk q = ∅), S.pwt c q = S.unmarked c := by
  rw [sum_filter, Fintype.sum_prod_type]
  refine sum_congr rfl fun γ _ => ?_
  rw [sum_eq_single (∅ : Finset (Fin t))]
  · simp [pmk, pwt]
  · intro A _ hA
    simp [pmk, hA]
  · simp

theorem markedAt_eq (c : ℝ) (j : Fin t) :
    ∑ q ∈ univ.filter (fun q : S.Poly => j ∈ S.pmk q), S.pwt c q = S.markedAt c j := by
  rw [sum_filter, Fintype.sum_prod_type]
  refine sum_congr rfl fun γ _ => sum_congr rfl fun A _ => ?_
  unfold pmk pwt
  dsimp only
  by_cases hj : j ∈ A <;> by_cases h1 : S.singles γ ⊆ A ∧ A ⊆ S.marks γ <;> simp [hj, h1]

/-- One term of a class, normalized by the signature price `B^{1+|D|} r^{|D|}`. -/
theorem term_eq {B r : ℝ} (hB : 0 < B) (hr : 0 < r) {D : Witness.Sig (permBare P w)}
    {k : Copies.Key d t} {ρ : Finset S.Γ} (hρ : ρ ∈ S.cls D k) {J : Finset (Fin t)}
    (hA : Copies.Allows P w k J) :
    B * ((∏ γ ∈ ρ, S.W γ) / Witness.wt (permBare P w) B r D) =
      ∏ γ ∈ ρ, S.pwt (B * r)⁻¹ (γ, J ∩ S.marks γ) := by
  obtain ⟨hJ1, -⟩ := (S.cls_allows D k ρ hρ J).mp hA
  have hpw : ∀ γ ∈ ρ, S.pwt (B * r)⁻¹ (γ, J ∩ S.marks γ) =
      S.W γ * (B * r)⁻¹ ^ (S.sig γ).card := by
    intro γ hγ
    unfold pwt
    rw [if_pos ⟨subset_inter ((subset_biUnion_of_mem S.singles hγ).trans hJ1) (S.singles_sub γ),
      inter_subset_right⟩]
  rw [prod_congr rfl hpw, prod_mul_distrib, prod_pow_eq_pow_sum]
  have hcard : D.val.card = ∑ γ ∈ ρ, (S.sig γ).card := by
    rw [S.cls_sig D k ρ hρ]
    exact card_biUnion fun γ hγ γ' hγ' hne => (S.cls_sep D k ρ hρ γ hγ γ' hγ' hne).2
  unfold Witness.wt
  rw [hcard, inv_pow, mul_pow, pow_add, pow_one]
  have hBn : (0 : ℝ) < B ^ (∑ γ ∈ ρ, (S.sig γ).card) := pow_pos hB _
  have hrn : (0 : ℝ) < r ^ (∑ γ ∈ ρ, (S.sig γ).card) := pow_pos hr _
  field_simp

/-- The configuration of a component set at the marked set `J`. -/
def img (J : Finset (Fin t)) (ρ : Finset S.Γ) : Finset S.Poly :=
  ρ.image fun γ => (γ, J ∩ S.marks γ)

theorem img_fst (J : Finset (Fin t)) (ρ : Finset S.Γ) : (S.img J ρ).image Prod.fst = ρ := by
  unfold img
  rw [image_image]
  exact image_id'

theorem prod_img (c : ℝ) (J : Finset (Fin t)) (ρ : Finset S.Γ) :
    ∏ q ∈ S.img J ρ, S.pwt c q = ∏ γ ∈ ρ, S.pwt c (γ, J ∩ S.marks γ) :=
  prod_image fun _ _ _ _ he => congrArg Prod.fst he

theorem img_mem_configs {D : Witness.Sig (permBare P w)} {k : Copies.Key d t}
    {ρ : Finset S.Γ} (hρ : ρ ∈ S.cls D k) {J : Finset (Fin t)} (hA : Copies.Allows P w k J) :
    S.img J ρ ∈ altNamed.Polymer.configs S.pmk S.pcompat J := by
  obtain ⟨-, hJ2⟩ := (S.cls_allows D k ρ hρ J).mp hA
  unfold altNamed.Polymer.configs
  refine mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩
  · intro q hq q' hq' hne
    unfold img at hq hq'
    obtain ⟨γ, hγ, rfl⟩ := mem_image.mp hq
    obtain ⟨γ', hγ', rfl⟩ := mem_image.mp hq'
    have hne' : γ ≠ γ' := fun he => hne (by rw [he])
    refine ⟨rfl, ?_⟩
    exact Disjoint.mono inter_subset_right inter_subset_right
      (S.cls_sep D k ρ hρ γ hγ γ' hγ' hne').1
  · unfold img pmk
    rw [image_biUnion, ← inter_biUnion, inter_eq_left.mpr hJ2]

/-- Distinct (key, configuration) pairs give distinct admissible configurations. -/
theorem sigma_le_cost {c : ℝ} (hc : 0 ≤ c) (J : Finset (Fin t))
    (D : Witness.Sig (permBare P w)) (X : Finset (Σ _ : Copies.Key d t, Finset S.Γ))
    (hX : ∀ y ∈ X, y.2 ∈ S.cls D y.1 ∧ Copies.Allows P w y.1 J) :
    ∑ y ∈ X, ∏ γ ∈ y.2, S.pwt c (γ, J ∩ S.marks γ) ≤
      altNamed.Polymer.cost S.pmk (S.pwt c) S.pcompat J := by
  rw [sum_congr rfl fun y _ => (S.prod_img c J y.2).symm]
  have hinj : Set.InjOn (fun y : (Σ _ : Copies.Key d t, Finset S.Γ) => S.img J y.2) X := by
    rintro ⟨k, ρ⟩ hy ⟨k', ρ'⟩ hy' he
    have hρ : ρ = ρ' := by
      have h1 := congrArg (fun C => C.image Prod.fst) he
      simp only [img_fst] at h1
      exact h1
    subst hρ
    have hk := S.cls_key D k k' ρ (hX _ hy).1 (hX _ hy').1
    subst hk
    rfl
  rw [← sum_image (f := fun C => ∏ q ∈ C, S.pwt c q) hinj]
  unfold altNamed.Polymer.cost
  refine sum_le_sum_of_subset_of_nonneg ?_
    (fun C _ _ => prod_nonneg fun q _ => S.pwt_nonneg hc q)
  intro C hC
  obtain ⟨y, hy, rfl⟩ := mem_image.mp hC
  exact S.img_mem_configs (hX y hy).1 (hX y hy).2

set_option linter.constructorNameAsVariable false in
open Classical in
/-- **The class sums of one signature are dominated by the derived polymer cost**, for any
finite set of keys. -/
theorem classes_le_cost {B r : ℝ} (hB : 0 < B) (hr : 0 < r) (K : Finset (Copies.Key d t))
    (J : Finset (Fin t)) (D : Witness.Sig (permBare P w)) :
    B * ∑ k ∈ K, (if Copies.Allows P w k J then
        Connected.cost Zg (Rg D k) δ / Witness.wt (permBare P w) B r D else 0) ≤
      altNamed.Polymer.cost S.pmk (S.pwt (B * r)⁻¹) S.pcompat J := by
  have hc : 0 ≤ (B * r)⁻¹ := (inv_pos.mpr (mul_pos hB hr)).le
  have hW := Witness.price (permBare P w) hB hr D
  have step : B * ∑ k ∈ K, (if Copies.Allows P w k J then
        Connected.cost Zg (Rg D k) δ / Witness.wt (permBare P w) B r D else 0) ≤
      ∑ k ∈ K, if Copies.Allows P w k J then
        ∑ ρ ∈ S.cls D k, ∏ γ ∈ ρ, S.pwt (B * r)⁻¹ (γ, J ∩ S.marks γ) else 0 := by
    rw [Finset.mul_sum]
    refine sum_le_sum fun k _ => ?_
    by_cases hA : Copies.Allows P w k J
    · rw [if_pos hA, if_pos hA]
      calc B * (Connected.cost Zg (Rg D k) δ / Witness.wt (permBare P w) B r D)
          ≤ B * ((∑ ρ ∈ S.cls D k, ∏ γ ∈ ρ, S.W γ) / Witness.wt (permBare P w) B r D) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (S.dom D k) hW.le) hB.le
        _ = ∑ ρ ∈ S.cls D k, ∏ γ ∈ ρ, S.pwt (B * r)⁻¹ (γ, J ∩ S.marks γ) := by
            rw [Finset.sum_div, Finset.mul_sum]
            exact sum_congr rfl fun ρ hρ => S.term_eq hB hr hρ hA
    · rw [if_neg hA, if_neg hA, mul_zero]
  refine step.trans ?_
  rw [← sum_filter, sum_sigma']
  exact S.sigma_le_cost hc J D _ fun y hy =>
    ⟨(mem_sigma.mp hy).2, (mem_filter.mp (mem_sigma.mp hy).1).2⟩

/-- **The one-copy budget from a component system** (generic in the gas): a signed bound
`‖b k‖ ≤ e^E cost(Zg, Rg D k, δ) / W₀ D`, R5 with the unmarked component sum and the squared
component loads give `Copies.Budget`. This is the component-level replacement of
`altKimiR2`'s coarse system (one polymer per class). -/
theorem budget {B r : ℝ} (hB : 0 < B) (hr : 0 < r) (K : Finset (Copies.Key d t))
    (D : Witness.Sig (permBare P w)) (b : Copies.Key d t → ℂ) {E l loss : ℝ}
    (hsb : ∀ k ∈ K, ‖b k‖ ≤
      Real.exp E * (Connected.cost Zg (Rg D k) δ / Witness.wt (permBare P w) B r D))
    (hR5 : E + S.unmarked (B * r)⁻¹ ≤ l + loss / 2 + Real.log B)
    (hsq : ∑ j, S.markedAt (B * r)⁻¹ j ^ 2 ≤ loss) :
    Copies.Budget P w K b l loss := by
  classical
  have hc : 0 ≤ (B * r)⁻¹ := (inv_pos.mpr (mul_pos hB hr)).le
  have hw := S.pwt_nonneg hc
  set e := Real.exp E / B with he
  have he0 : 0 ≤ e := by rw [he]; positivity
  refine ⟨fun J => e * altNamed.Polymer.cost S.pmk (S.pwt (B * r)⁻¹) S.pcompat J,
    altNamed.Polymer.charge S.pmk (S.pwt (B * r)⁻¹),
    fun J => ?_, fun j A => altNamed.Polymer.charge_nonneg hw j A, ?_, ?_, ?_⟩
  · -- the tie masses
    unfold Copies.mass
    calc ∑ k ∈ K, Copies.contribution P w b J k
        ≤ ∑ k ∈ K, (if Copies.Allows P w k J then Real.exp E *
            (Connected.cost Zg (Rg D k) δ / Witness.wt (permBare P w) B r D) else 0) := by
          refine sum_le_sum fun k hk => ?_
          unfold Copies.contribution
          split_ifs
          · exact hsb k hk
          · exact le_rfl
      _ = e * (B * ∑ k ∈ K, (if Copies.Allows P w k J then
            Connected.cost Zg (Rg D k) δ / Witness.wt (permBare P w) B r D else 0)) := by
          rw [Finset.mul_sum, Finset.mul_sum]
          refine sum_congr rfl fun k _ => ?_
          split_ifs
          · rw [he]
            field_simp
          · simp
      _ ≤ e * altNamed.Polymer.cost S.pmk (S.pwt (B * r)⁻¹) S.pcompat J :=
          mul_le_mul_of_nonneg_left (S.classes_le_cost hB hr K J D) he0
  · -- Peel
    intro j T hj
    have hp := altNamed.Polymer.cost_peel (mk := S.pmk) (wt := S.pwt (B * r)⁻¹)
      (compat := S.pcompat) hw j T hj
    calc e * altNamed.Polymer.cost S.pmk (S.pwt (B * r)⁻¹) S.pcompat (insert j T)
        ≤ e * ∑ A ∈ T.powerset, altNamed.Polymer.charge S.pmk (S.pwt (B * r)⁻¹) j A *
            altNamed.Polymer.cost S.pmk (S.pwt (B * r)⁻¹) S.pcompat (T \ A) :=
          mul_le_mul_of_nonneg_left hp he0
      _ = ∑ A ∈ T.powerset, altNamed.Polymer.charge S.pmk (S.pwt (B * r)⁻¹) j A *
            (e * altNamed.Polymer.cost S.pmk (S.pwt (B * r)⁻¹) S.pcompat (T \ A)) := by
          rw [Finset.mul_sum]
          exact sum_congr rfl fun A _ => by ring
  · -- the empty marked set (R5)
    have h0 := altNamed.Polymer.cost_empty_le (mk := S.pmk) (compat := S.pcompat) hw
    rw [S.unmarked_eq] at h0
    have hexp := Real.exp_le_exp.mpr hR5
    rw [Real.exp_add, Real.exp_add (l + loss / 2), Real.exp_log hB] at hexp
    calc e * altNamed.Polymer.cost S.pmk (S.pwt (B * r)⁻¹) S.pcompat ∅
        ≤ e * Real.exp (S.unmarked (B * r)⁻¹) := mul_le_mul_of_nonneg_left h0 he0
      _ = Real.exp E * Real.exp (S.unmarked (B * r)⁻¹) / B := by rw [he]; ring
      _ ≤ Real.exp (l + loss / 2) * B / B := div_le_div_of_nonneg_right hexp hB.le
      _ = Real.exp (l + loss / 2) := by field_simp
  · -- the squared loads (R2)
    simp_rw [altNamed.Polymer.charge_weight, S.markedAt_eq]
    exact hsq

end FineSys

end FineGen

/-! ## 3. The time-site instance and the assemblies -/

section Fine
variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d)

local notation "L₀" => (plan hd Q ε h)
local notation "f₀" => (altAgy.euStatic hd Q ε h p x)
local notation "E₀" => (scoreB26 (D6.Grid L₀ p x) x.P (D6.hidden x L₀ p)
  (pay hd Q ε h p x (altAgy.euStatic hd Q ε h p x)) (D0.obstacle hd ε))

/-- The price of one permanent site, `(B₀ ρ)⁻¹`. -/
def cperm : ℝ := (D0.base0 hd ε h * KBDTol.ρ (D0.tolerance hd ε h))⁻¹

theorem cperm_pos : 0 < cperm hd ε h := by
  have hB := zero_lt_one.trans_le (D0.base0_ge hd ε h)
  have hr := (D0.tolerance_pos hd ε h).2.2.2.2.1
  unfold cperm
  positivity

/-- A component system for the D8 restricted sums at one `(w, η, a, u, z, v, θ, δ)`. -/
abbrev Fine (w : Word d x.t) (η : D6.Sample L₀ p x) (a : D7.Cover L₀ p x) (u : U3) (z v : ℂ)
    (θ : Fin x.t → Fin m) (δ : ℝ) :=
  FineSys x.P w (Fibre.optional hd Q ε h p x w η a u z v θ)
    (Fibre.restrict hd Q ε h p x w η a u z v θ) δ

/-- `Fibre.joint` is dominated by the derived polymer cost at every marked set. -/
theorem joint_le_cost {w : Word d x.t} {η : D6.Sample L₀ p x} {a : D7.Cover L₀ p x} {u : U3}
    {z v : ℂ} {θ : Fin x.t → Fin m} {δ : ℝ} (S : Fine hd Q ε h p x w η a u z v θ δ)
    (J : Finset (Fin x.t)) :
    Fibre.joint hd Q ε h p x w η a u z v θ δ J ≤
      altNamed.Polymer.cost S.pmk (S.pwt (cperm hd ε h)) S.pcompat J := by
  have hB := zero_lt_one.trans_le (D0.base0_ge hd ε h)
  have hr := (D0.tolerance_pos hd ε h).2.2.2.2.1
  have hw := S.pwt_nonneg (cperm_pos hd ε h).le
  unfold Fibre.joint
  refine max_le ?_ (Finset.sup'_le _ _ fun D _ => ?_)
  · split_ifs with hJ
    · subst hJ
      exact altKimiR2.one_le_cost_empty _ _ _ hw
    · exact altNamed.Polymer.cost_nonneg hw J
  · unfold Fibre.marked Fibre.bill
    exact S.classes_le_cost hB hr (Copies.names hd Q ε h p x w) J D

/-! ### (a) The Peel/kernel form: `FineCore` ⇒ `altAgyR2.PolymerJointR2Indep` -/

/-- **The component-level core**, kernel form: R5 with the unmarked component sum, and R2 with
the component sums marked at each site bounded by word charges and a class-1 envelope. -/
def FineCore (r : Input hd Q ε h p x) (u : U3) (z v : ℂ) (C Γc : ℝ) (G : ℕ) : Prop :=
  ∀ w : Word d x.t, x.P.live w → maskBare x.P x.n x.T w ≠ 0 →
  ∀ (η : D6.Sample L₀ p x), η.1 ∈ indepSets x.P.G x.P.S → ∀ a : D7.Cover L₀ p x,
  ∃ b, altNamed.Paid1 hd Q ε h p x w η a b ∧
  ∀ θ : Fin x.t → Fin m, ∃ δ : ℝ, 0 < δ ∧
    ∃ S : Fine hd Q ε h p x w η a u z v θ δ,
      Connected.exponent (Fibre.optional hd Q ε h p x w η a u z v θ) δ +
          S.unmarked (cperm hd ε h) ≤
        linear (play hd Q ε h p x f₀ r (Score.view hd Q ε h p x η) a u z v) w +
          (D0.tolerance hd ε h).χ * E₀ w η a / 2 + Real.log (D0.base0 hd ε h) ∧
      ∃ ch : Fin x.t → Fin x.t → ℕ → ℕ → ℝ,
        (∀ j, S.markedAt (cperm hd ε h) j ≤ (∑ i, ∑ k ∈ range (altNamed.cutoff hd Q ε h p x),
            ∑ l ∈ range (altNamed.cutoff hd Q ε h p x), ch j i k l) + C * (L₀).K.ρu * b j) ∧
        (∀ j i k l, ch j i k l ≤ if altNamed.sep j i ≤ G * (k + 1) + l then
          C * (L₀).K.ρu * ((L₀).K.ρu * (3 * altAgy.replayUnit d * Γc)) ^ k *
            altAgyR2.thetaR2 hd ε ^ l * altNamed.Wone hd Q ε h p x w η i else 0)

theorem polymerJointR2Indep_of_fineCore {r : Input hd Q ε h p x} {u : U3} {z v : ℂ}
    {C Γc : ℝ} {G : ℕ} (hF : FineCore hd Q ε h p x r u z v C Γc G) :
    altAgyR2.PolymerJointR2Indep hd Q ε h p x r u z v C Γc G := by
  intro w hw hm η hη a
  obtain ⟨b, hb, hF'⟩ := hF w hw hm η hη a
  refine ⟨b, hb, fun θ => ?_⟩
  obtain ⟨δ, hδ, S, hR5, ch, hM, hch⟩ := hF' θ
  refine ⟨δ, S.Poly, inferInstance, inferInstance, S.pmk, S.pwt (cperm hd ε h), S.pcompat, ch,
    hδ, S.pwt_nonneg (cperm_pos hd ε h).le, joint_le_cost hd Q ε h p x S, ?_, ?_, hch⟩
  · rw [S.unmarked_eq]
    exact hR5
  · intro j
    rw [S.markedAt_eq]
    exact hM j

/-- The interior hypothesis in component kernel form (constants first). -/
def FineInterior (C Γc : ℝ) (G : ℕ) : Prop :=
  (L₀).block.g < x.t → x.t < x.P.S.card →
  (∃ w : Word d x.t, x.P.live w ∧ maskBare x.P x.n x.T w ≠ 0) →
  ∀ u : U3, u ≠ 0 → (∀ j, ‖u j‖ ≤ (L₀).K.ρu) →
  ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ Real.exp (L₀).K.ν →
  ∀ v ∈ InterpLog.tube (L₀).K.rv,
  ∃ r : Input hd Q ε h p x, FineCore hd Q ε h p x r u z v C Γc G

theorem polymerInterior_of_fine {C Γc : ℝ} {G : ℕ}
    (hF : FineInterior hd Q ε h p x C Γc G) :
    altAgyR2.PolymerInteriorR2Indep hd Q ε h p x C Γc G := by
  intro h1 h2 h3 u hu hu' z hz hz' v hv
  obtain ⟨r, hr⟩ := hF h1 h2 h3 u hu hu' z hz hz' v hv
  exact ⟨r, polymerJointR2Indep_of_fineCore hd Q ε h p x hr⟩

/-! ### (b) The squared form: the minimal revision of `altOpusPI.ReqCore` -/

/-- **`ReqCore` with class costs replaced by component sums**: the same shape as
`altOpusPI.ReqCore` (R5 and squared R2 loads at `(C ρu)² ℰ`), with `reqUnmarkedSum` replaced
by the unmarked component sum and `reqMarkedSum` by the component loads of a component system. -/
def FineReqCore (r : Input hd Q ε h p x) (u : U3) (z v : ℂ) (C : ℝ) : Prop :=
  ∀ w : Word d x.t, x.P.live w → maskBare x.P x.n x.T w ≠ 0 →
  ∀ (η : D6.Sample L₀ p x), η.1 ∈ indepSets x.P.G x.P.S → ∀ a : D7.Cover L₀ p x,
  ∀ θ : Fin x.t → Fin m, ∃ δ : ℝ, 0 < δ ∧
    ∃ S : Fine hd Q ε h p x w η a u z v θ δ,
      Connected.exponent (Fibre.optional hd Q ε h p x w η a u z v θ) δ +
          S.unmarked (cperm hd ε h) ≤
        linear (play hd Q ε h p x f₀ r (Score.view hd Q ε h p x η) a u z v) w +
          (D0.tolerance hd ε h).χ * E₀ w η a / 2 + Real.log (D0.base0 hd ε h) ∧
      ∑ j, S.markedAt (cperm hd ε h) j ^ 2 ≤ (C * (L₀).K.ρu) ^ 2 * E₀ w η a

/-- The interior hypothesis in squared component form (constants first). -/
def FineCoreInterior (C : ℝ) : Prop :=
  (L₀).block.g < x.t → x.t < x.P.S.card →
  (∃ w : Word d x.t, x.P.live w ∧ maskBare x.P x.n x.T w ≠ 0) →
  ∀ u : U3, u ≠ 0 → (∀ j, ‖u j‖ ≤ (L₀).K.ρu) →
  ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ Real.exp (L₀).K.ν →
  ∀ v ∈ InterpLog.tube (L₀).K.rv,
  ∃ r : Input hd Q ε h p x, FineReqCore hd Q ε h p x r u z v C

end Fine

/-- (T2) bounds the squared R2 scale by the tolerance: `(C ρu)² ≤ χ` for `C ≥ 1`. -/
theorem sq_le_chi {d : ℕ} (hd : 2 ≤ d) (ε : ℝ) (h : 0 < ε) {C : ℝ} (hC : 1 ≤ C) (G : ℕ)
    (hT2 : D0.tube hd ε h ≤ altAgyR2.tubeR2 hd ε h C G) :
    (C * D0.tube hd ε h) ^ 2 ≤ (D0.tolerance hd ε h).χ := by
  have hC0 : 0 < C := zero_lt_one.trans_le hC
  have hχ := (D0.tolerance_pos hd ε h).1
  have ht0 := (D0.tube_pos hd ε h).le
  have he := (D0.envelope_pos hd ε h).le
  have hθ : 0 < 1 - altAgyR2.thetaR2 hd ε := sub_pos.mpr (altAgyR2.thetaR2_lt_one hd ε h)
  set M := 64 * ((G : ℝ) + 1) ^ 2 / (1 - altAgyR2.thetaR2 hd ε) ^ 4 * D0.envelope hd ε h + 1
    with hMdef
  have hM : 1 ≤ M := by
    have : 0 ≤ 64 * ((G : ℝ) + 1) ^ 2 / (1 - altAgyR2.thetaR2 hd ε) ^ 4 *
        D0.envelope hd ε h := by positivity
    linarith
  have hsq : D0.tube hd ε h ^ 2 ≤ (D0.tolerance hd ε h).χ / (2 * C ^ 2 * M) := by
    have h2 := pow_le_pow_left₀ ht0 hT2 2
    unfold altAgyR2.tubeR2 at h2
    rwa [Real.sq_sqrt (by positivity)] at h2
  rw [mul_pow]
  calc C ^ 2 * D0.tube hd ε h ^ 2 ≤ C ^ 2 * ((D0.tolerance hd ε h).χ / (2 * C ^ 2 * M)) :=
        mul_le_mul_of_nonneg_left hsq (sq_nonneg C)
    _ = (D0.tolerance hd ε h).χ / (2 * M) := by field_simp
    _ ≤ (D0.tolerance hd ε h).χ := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith

/-- **`P16.KbdGoal` from (T2) and the component kernel interior at `(C_PI, Γ_PI, G_R2)`.** -/
theorem kbdGoal_of_T2_fine
    (hT2 : ∀ {d : ℕ} (hd : 2 ≤ d) (ε : ℝ) (h : 0 < ε),
      D0.tube hd ε h ≤ altAgyR2.tubeR2 hd ε h (altOpusPI.C_PI hd ε h) (altAgyR2.G_R2 hd ε))
    (hc : ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
      (p : Par) (x : Instc d), OK (plan hd Q ε h).K ε p x →
        FineInterior hd Q ε h p x (altOpusPI.C_PI hd ε h) (altOpusPI.Γ_PI hd ε h)
          (altAgyR2.G_R2 hd ε)) :
    P16.KbdGoal :=
  altOpusPI.kbdGoal_of_T2_polymers hT2 fun hd Q ε h p x hx =>
    polymerInterior_of_fine hd Q ε h p x (hc hd Q ε h p x hx)

section KbdFine
variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d)

local notation "L₀" => (plan hd Q ε h)
local notation "M₀" => (make hd Q ε h p x)

/-- `out.kbd` at one instance from (T2) at `C ≥ 1` and the squared component interior. -/
theorem kbd_of_fineCore (hx : OK (L₀).K ε p x) {C : ℝ} (hC : 1 ≤ C) (G : ℕ)
    (hT2 : D0.tube hd ε h ≤ altAgyR2.tubeR2 hd ε h C G)
    (hc : FineCoreInterior hd Q ε h p x C) :
    KBDBody hd x.P Q (M₀).kit.model.base.phiAt
      (L₀).K.ρu (L₀).K.ν (L₀).K.rv (L₀).K.CB x.n x.T := by
  by_cases ht : x.t ≤ (L₀).block.g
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
    have ht1 : 1 ≤ x.t := hx.2.2.2.2.2.2.2.2.2.2.2.2.2
    have hχle := sq_le_chi hd ε h hC G hT2
    have hB := zero_lt_one.trans_le (D0.base0_ge hd ε h)
    have hρ := (D0.tolerance_pos hd ε h).2.2.2.2.1
    refine altAgyR2.square_of_live_indep hd Q ε h p x hx hu hz hv
      (altAgy.euStatic hd Q ε h p x) r
      (altAgy.euStatic_nonneg hd Q ε h p x) (altAgy.euStatic_paid hd Q ε h p x ht1) ?_
    intro w hw hmask η hη a θ D
    obtain ⟨δ, hδ, S, hR5, hsq⟩ := hr w hw hmask η hη a θ
    have hE0 : 0 ≤ scoreB26 (D6.Grid L₀ p x) x.P (D6.hidden x L₀ p)
        (pay hd Q ε h p x (altAgy.euStatic hd Q ε h p x)) (D0.obstacle hd ε) w η a :=
      zero_le_one.trans (scoreB26_ge_one _ _ _ _
        (fun w _ _ a => altAgy.euStatic_nonneg hd Q ε h p x w a _) (obstacle_ge hd ε) w η a)
    refine S.budget hB hρ (Copies.names hd Q ε h p x w) D _ (E := Connected.exponent
      (Fibre.optional hd Q ε h p x w η a u z v θ) δ) (fun k _ =>
        Fibre.signed_bound hd Q ε h p x w η a u z v θ hx hw hδ D k) hR5 ?_
    exact hsq.trans (mul_le_mul_of_nonneg_right hχle hE0)
  · exact kbd_zero_mask hd Q ε h p x hx fun w hw => by_contra fun he => hm ⟨w, hw, he⟩

end KbdFine

/-- **`P16.KbdGoal` from (T2) and the squared component interior at `C_PI`** (the minimal
revision of `altOpusPI.kbdGoal_of_T2_core`). -/
theorem kbdGoal_of_T2_fineCore
    (hT2 : ∀ {d : ℕ} (hd : 2 ≤ d) (ε : ℝ) (h : 0 < ε),
      D0.tube hd ε h ≤ altAgyR2.tubeR2 hd ε h (altOpusPI.C_PI hd ε h) (altAgyR2.G_R2 hd ε))
    (hc : ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
      (p : Par) (x : Instc d), OK (plan hd Q ε h).K ε p x →
        FineCoreInterior hd Q ε h p x (altOpusPI.C_PI hd ε h)) :
    P16.KbdGoal :=
  fun hd Q ε h p x hx => kbd_of_fineCore hd Q ε h p x hx (altOpusPI.one_le_C_PI hd ε h)
    (altAgyR2.G_R2 hd ε) (hT2 hd ε h) (hc hd Q ε h p x hx)

end CritFPTAS.CA1V2J.P16.altCore
end
