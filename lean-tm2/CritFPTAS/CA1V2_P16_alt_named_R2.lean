import CritFPTAS.CA1V2_P16_alt_named_Chain
import CritFPTAS.CA1V2_P12_alt_codex_Stage
import CritFPTAS.CA1V2_P16_alt_named_Polymer

/-!
# P16 (named alternate). R2 in Peel form at names, and the D0 constants

CA1V2-design.md, "P16 option (B)"; ties.md:5–29 ((M2)), ties.md:50–52 ((M3)),
ties.md:65–73 ((M4)); words.md:25,116–126 (one retained side per P word).

## 1. The product form of R2 is the wrong target

A P word keeps one retained side and is named once (words.md:25,120,126), whatever
the number of centred priority factors in its span. In Lean a free word is marked
as soon as its span holds one centred pivot (`D2.freeWord`), and the centred set of
a source is any subset of its priority times (`D2.centers`), so a word whose span
holds two free centred times `j₁ ≠ j₂` gives a key with support `{j₁, j₂}`. Its
mass carries one envelope factor `W^one` at its name, while `ProductBound` (and
`JointNamed`, through `Fibre.dominates`) bounds it by `M a_{j₁} a_{j₂}`, two
envelope factors. Proved:
* `product_pair_load`: a product majorant of a pair of mass `m` pays
  `a_{j₁}² + a_{j₂}² ≥ 2 m / M`, linearly in `m`;
* `pair_peel`, `pair_weight`, `pair_peel_loss`, `pair_product_loss`: on the
  two-site model (empty mass 1, singletons `s`, pair `m`) a Peel majorant has loss
  `2 (s+m)²`, every product majorant with normalization `M` at least `2 m / M`;
* `pair_not_factorized`: the model violates `Factorized` as soon as `s² < m`;
* `product_pairs_load`, `productBound_pairs`: at the concrete masses, `ProductBound`
  and `NamedConst` force `2 ∑ massAt{pair} ≤ χ E e^{linear + χE/2}` on every family
  of disjoint free pairs (a refutation criterion; the Budget only bounds the
  squares).
With `s ≈ ρu W`, `m ≈ ρu² W` the product form costs `≈ ρu² W` per pair, the Peel
form `≈ ρu² W²`; on families with `W ≪ 1` at linearly many names only
`∑ W² ≲ κ E` is payable (`envelope_paid`). **Not proved:** a lower bound on the
concrete D8 mass of such a key (the uncomputed D3/D8 sum of the earlier probes).

## 2. The fix: R2 in Peel form (strictly weaker, still sufficient)

* `PeelP r u z v pd pc C G`: a class-1 envelope `b` (`Paid1`) per `(w, η, a)`; per
  `(θ, s)` a Peel majorant `(f, q)` of the masses, `f ∅` paid by the linear
  predictor, loads `weight q j ≤ rateP j`,
  `rateP j = C ρu (∑_i kernel pd pc G N j i · Wone i + b j)`.
  `peel_of_product : ProductBound → PeelP degPrice contPrice`.
* `loadsP` (R4 at free prices), `liveCopy_of_peelP`, `kbd_of_peelP`,
  `kbdGoal_of_peelP` (constants are functions of `(d, ε)`).
* Fibre form `JointPeelP`: a majorant `g ≥ Fibre.joint` (the signed required
  parts of `Fibre.joint` need not satisfy Peel; an absolute polymer cost does), R5
  at `g`, a Peel witness for `g`; `peelP_of_joint`. Canonical-charge form
  `JointChargeP` (`g = Fibre.joint`, `q = Incident.charge`), `jointPeel_of_charge`.
* Word form `WordJoint`: loads are sums of shape-indexed word charges
  `ch j i k l ≤ [sep j i ≤ G(k+1)+l] C ρu (ρu Γ')^k contPrice^l Wone i`
  (`i` the name, `k+1` the degree, `l` the continuation length,
  `Γ' = stageUnit d · Γ`) plus `C ρu b j`; `weight_le_rateP` (kernel feeding),
  `jointPeel_of_word`.
* Polymer form `PolymerJoint` (the most concrete): `Fibre.joint ≤ Polymer.cost` for
  a finite polymer system, R5 with the unmarked polymer weights, and the shape bound
  on the total weight of the polymers marked at `j`; `word_of_polymer` (by
  `Polymer.cost_peel`, `Polymer.charge_weight`, `Polymer.cost_empty_le`,
  CA1V2_P16_alt_named_Polymer.lean).

## 3. Constants (all chosen before `D0.tube`)

* `namedG hd ε = D0.span d s + 2 D0.gap d s + 4`, `s = D0.small hd ε`: the (W3)
  span coefficient (`SC.Words.span_free`: `span ≤ (c₁+2g+4) deg + l`; `c₁ = D0.span`
  is admissible for D2 originals by `P21.initial_span`, `D0.span = 4(d+1)+g ≥ g+2`).
* Continuation price `contPrice hd ε = θ_W e^{small}`; degree price `1/2`.
* **(T1)** `DegreeTube Γ : D0.tube · (stageUnit d · Γ) ≤ 1/2`, with
  `stageUnit d = 3 · replayUnit d` (Revision 4 supplies this stage factor,
  Obstruction 2); `Γ` is the non-stage per-degree constant of the word bound.
* **(T2)** `D0.tube ≤ namedTube C G`, `namedTube C G =
  √(χ / (2 C² (64 (G+1)² env / (1 − contPrice)⁴ + 1)))`; `constP_of_tube` gives
  `ConstP (1/2) contPrice C G`, `namedConst_of_tube` gives `NamedConst C G`.
* `kbdGoal_of_words`, `kbdGoal_of_polymers`: (T1) + (T2) + `WordInterior` (resp.
  `PolymerInterior`) ⇒ `P16.KbdGoal`, `C Γ` arbitrary functions of `(d, ε)`.

Reused: `Envelope.schur`, `kernel_row_le`, `kernel_col_le`, `envelope_paid`,
`Fibre.dominates`, `Fibre.empty_ge`, `Incident.peel`, `Incident.nonneg`,
`square_of_live`, `Short.kbd_short`, `kbd_long`, `kbd_zero_mask`,
`zero_cost_bound`, `zero_input_bound`, `altAgy.euStatic_nonneg`,
`altAgy.euStatic_paid`, `namedBound_le`, `contPrice_lt_one`,
`P12.altCodex.stagePrice_one`.

Open hypotheses (named): `PolymerInterior` / `WordInterior` (R2 word bound and R5
at the concrete D8 coefficients), (T1), (T2).
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.altNamed
open Finset MeasureTheory AH SCB25 ReadoutAsm CA2 SC.Phi Predict

set_option maxHeartbeats 800000
set_option maxRecDepth 4096

/-! ## 1. Abstract: the product form against the Peel form -/

section Abstract
variable {ι : Type} [DecidableEq ι]

/-- A product majorant forces the pair product. -/
theorem product_pair (f : Finset ι → ℝ) {M : ℝ} (a : ι → ℝ)
    (hf : ∀ J, f J ≤ M * ∏ j ∈ J, a j) {i j : ι} (hij : i ≠ j) :
    f {i, j} ≤ M * (a i * a j) := by
  have h := hf {i, j}
  rwa [prod_pair hij] at h

/-- Any product majorant pays a connected pair linearly in its mass. -/
theorem product_pair_load (f : Finset ι → ℝ) {M : ℝ} (hM : 0 < M) (a : ι → ℝ)
    (hf : ∀ J, f J ≤ M * ∏ j ∈ J, a j) {i j : ι} (hij : i ≠ j) :
    2 * f {i, j} / M ≤ a i ^ 2 + a j ^ 2 := by
  have h := product_pair f a hf hij
  rw [div_le_iff₀ hM]
  nlinarith [mul_nonneg hM.le (sq_nonneg (a i - a j))]

/-- On a family of disjoint pairs, a product majorant with `M ≥ 0` pays the pair
masses linearly: `2 ∑ f{pair} ≤ M ∑_j a_j²`. -/
theorem product_pairs_load [Fintype ι] (f : Finset ι → ℝ) {M : ℝ} (hM : 0 ≤ M) (a : ι → ℝ)
    (hf : ∀ J, f J ≤ M * ∏ j ∈ J, a j) (P : Finset (ι × ι)) (hne : ∀ k ∈ P, k.1 ≠ k.2)
    (hdisj : (P : Set (ι × ι)).PairwiseDisjoint fun k => ({k.1, k.2} : Finset ι)) :
    2 * ∑ k ∈ P, f {k.1, k.2} ≤ M * ∑ j, a j ^ 2 := by
  have hpair (k : ι × ι) (hk : k ∈ P) : 2 * f {k.1, k.2} ≤ M * (a k.1 ^ 2 + a k.2 ^ 2) := by
    have h := product_pair f a hf (hne k hk)
    nlinarith [mul_nonneg hM (sq_nonneg (a k.1 - a k.2))]
  have hsum : ∑ k ∈ P, (a k.1 ^ 2 + a k.2 ^ 2) ≤ ∑ j, a j ^ 2 := by
    have he : ∑ k ∈ P, (a k.1 ^ 2 + a k.2 ^ 2) =
        ∑ j ∈ P.biUnion (fun k => ({k.1, k.2} : Finset ι)), a j ^ 2 := by
      rw [sum_biUnion hdisj]
      exact sum_congr rfl fun k hk => (sum_pair (f := fun j => a j ^ 2) (hne k hk)).symm
    rw [he]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _
  calc 2 * ∑ k ∈ P, f {k.1, k.2} = ∑ k ∈ P, 2 * f {k.1, k.2} := by rw [Finset.mul_sum]
    _ ≤ ∑ k ∈ P, M * (a k.1 ^ 2 + a k.2 ^ 2) := sum_le_sum hpair
    _ = M * ∑ k ∈ P, (a k.1 ^ 2 + a k.2 ^ 2) := by rw [Finset.mul_sum]
    _ ≤ M * ∑ j, a j ^ 2 := mul_le_mul_of_nonneg_left hsum hM

/-- The two-site model: empty mass one, singleton masses `s`, pair mass `m`. -/
def pairMass (s m : ℝ) (J : Finset (Fin 2)) : ℝ :=
  if J = ∅ then 1 else if J = univ then m else s

/-- Its Peel charge: the singleton with no partner, the pair word with the other site. -/
def pairCharge (s m : ℝ) (j : Fin 2) (A : Finset (Fin 2)) : ℝ :=
  if A = ∅ then s else if j ∈ A then 0 else m

lemma pair_cases : ∀ (j : Fin 2) (T : Finset (Fin 2)), j ∉ T →
    (T = ∅ ∧ insert j T = {j}) ∨ (T = {1 - j} ∧ insert j T = univ ∧ j ∉ ({1 - j} : Finset (Fin 2))) := by
  decide

theorem pair_peel (s m : ℝ) : Copies.Peel (pairMass s m) (pairCharge s m) := by
  intro j T hj
  rcases pair_cases j T hj with ⟨rfl, he⟩ | ⟨rfl, he, hj'⟩
  · rw [he, powerset_empty, sum_singleton, Finset.sdiff_empty]
    have h1 : ({j} : Finset (Fin 2)) ≠ ∅ := singleton_ne_empty j
    have h2 : ({j} : Finset (Fin 2)) ≠ univ := by fin_cases j <;> decide
    simp [pairMass, pairCharge, h1, h2]
  · have hps : ({1 - j} : Finset (Fin 2)).powerset = {∅, {1 - j}} := by fin_cases j <;> decide
    rw [he, hps, sum_pair (Ne.symm (singleton_ne_empty _)), Finset.sdiff_empty,
      Finset.sdiff_self]
    have h1 : ({1 - j} : Finset (Fin 2)) ≠ ∅ := singleton_ne_empty _
    have h2 : ({1 - j} : Finset (Fin 2)) ≠ univ := by fin_cases j <;> decide
    have hu : (univ : Finset (Fin 2)) ≠ ∅ := by decide
    simp only [pairMass, pairCharge, if_neg h1, if_neg h2, if_neg hj', if_neg hu, if_true]
    nlinarith [sq_nonneg s]

lemma univ_fin2 : (univ : Finset (Finset (Fin 2))) = {∅, {0}, {1}, univ} := by decide

theorem pair_weight (s m : ℝ) (j : Fin 2) : Copies.weight (pairCharge s m) j = s + m := by
  unfold Copies.weight
  rw [univ_fin2, sum_insert (by decide), sum_insert (by decide), sum_insert (by decide),
    sum_singleton]
  have h0 : ({0} : Finset (Fin 2)) ≠ ∅ := by decide
  have h1 : ({1} : Finset (Fin 2)) ≠ ∅ := by decide
  have hu : (univ : Finset (Fin 2)) ≠ ∅ := by decide
  fin_cases j <;> simp [pairCharge, h0, h1, hu]

/-- The Budget loss of the Peel majorant of the model. -/
theorem pair_peel_loss (s m : ℝ) : ∑ j, Copies.weight (pairCharge s m) j ^ 2 = 2 * (s + m) ^ 2 := by
  simp only [pair_weight, Fin.sum_univ_two]
  ring

/-- Every product majorant of the model with normalization `M > 0` pays `2 m / M`. -/
theorem pair_product_loss {s m M : ℝ} (hM : 0 < M) (a : Fin 2 → ℝ)
    (hf : ∀ J, pairMass s m J ≤ M * ∏ j ∈ J, a j) :
    2 * m / M ≤ ∑ j, a j ^ 2 := by
  have h := product_pair_load (pairMass s m) hM a hf (show (0 : Fin 2) ≠ 1 by decide)
  have hu : ({0, 1} : Finset (Fin 2)) = univ := by decide
  have hn : ({0, 1} : Finset (Fin 2)) ≠ ∅ := by decide
  have he : pairMass s m {0, 1} = m := by simp only [pairMass, if_neg hn, if_pos hu]
  rw [he] at h
  simpa [Fin.sum_univ_two] using h

/-- The model is not factorized once the pair exceeds the product of singletons. -/
theorem pair_not_factorized {s m : ℝ} (hsm : s ^ 2 < m) :
    ¬ ∀ (j : Fin 2) (S : Finset (Fin 2)), j ∉ S →
      pairMass s m (insert j S) ≤ pairMass s m {j} / pairMass s m ∅ * pairMass s m S := by
  intro hf
  have h := hf 0 {1} (by decide)
  have hu : (insert 0 {1} : Finset (Fin 2)) = univ := by decide
  have hn : (insert 0 {1} : Finset (Fin 2)) ≠ ∅ := by decide
  have h0u : ({0} : Finset (Fin 2)) ≠ univ := by decide
  have h1u : ({1} : Finset (Fin 2)) ≠ univ := by decide
  have h0e : ({0} : Finset (Fin 2)) ≠ ∅ := by decide
  have h1e : ({1} : Finset (Fin 2)) ≠ ∅ := by decide
  have h1 : pairMass s m (insert 0 {1}) = m := by simp only [pairMass, if_neg hn, if_pos hu]
  have h2 : pairMass s m {0} = s := by simp only [pairMass, if_neg h0e, if_neg h0u]
  have h3 : pairMass s m {1} = s := by simp only [pairMass, if_neg h1e, if_neg h1u]
  have h4 : pairMass s m ∅ = 1 := by simp [pairMass]
  rw [h1, h2, h3, h4, div_one] at h
  nlinarith

end Abstract

/-- The per-degree stage factor of the general placement replay: `3 · replayUnit d`
with `replayUnit d = 3 · stagePrice d ²` (CA1V2_P16_alt_agy_Replay.lean:56,
`outer_price_prod_le`); it carries `w4C d` (Obstruction 2, CA1V2_P16_alt_agy.lean). -/
def stageUnit (d : ℕ) : ℝ := 3 * (3 * P12.altCodex.stagePrice d ^ 2)

theorem stageUnit_pos (d : ℕ) : 0 < stageUnit d := by
  have h1 := P12.altCodex.stagePrice_one d
  unfold stageUnit
  have : 0 < P12.altCodex.stagePrice d := zero_lt_one.trans_le h1
  positivity

/-! ## 2. R2 in Peel form -/

section Concrete
variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d)
local notation "L₀" => (plan hd Q ε h)
local notation "M₀" => (make hd Q ε h p x)
local notation "H₀" => (D6.Sample L₀ p x)
local notation "A₀" => (D7.Cover L₀ p x)
local notation "K₀" => (D6.Grid L₀ p x)
local notation "X₀" => (D6.hidden x L₀ p)
local notation "τ₀" => (D0.tolerance hd ε h)
local notation "C₀" => (D0.obstacle hd ε)
local notation "f₀" => (altAgy.euStatic hd Q ε h p x)

/-- The rate with free kernel prices `pd` (per degree) and `pc` (per continuation). -/
def rateP (pd pc C : ℝ) (G : ℕ) (w : Word d x.t) (η : H₀) (b : Fin x.t → ℝ) (j : Fin x.t) : ℝ :=
  C * (L₀).K.ρu *
    ((∑ i, kernel pd pc G (cutoff hd Q ε h p x) j i * Wone hd Q ε h p x w η i) + b j)

theorem rateP_named (C : ℝ) (G : ℕ) (w : Word d x.t) (η : H₀) (b : Fin x.t → ℝ) (j : Fin x.t) :
    rateP hd Q ε h p x (degPrice hd ε h) (contPrice hd ε) C G w η b j =
      rate hd Q ε h p x C G w η b j := rfl

lemma rateP_nonneg {pd pc C : ℝ} (hpd : 0 ≤ pd) (hpc : 0 ≤ pc) (hC : 0 ≤ C) (G : ℕ)
    (w : Word d x.t) (η : H₀) {b : Fin x.t → ℝ} (hb : ∀ j, 0 ≤ b j) (j : Fin x.t) :
    0 ≤ rateP hd Q ε h p x pd pc C G w η b j := by
  have ht : 0 ≤ (L₀).K.ρu := (D0.tube_pos hd ε h).le
  unfold rateP
  exact mul_nonneg (mul_nonneg hC ht) (add_nonneg (sum_nonneg fun i _ =>
    mul_nonneg (kernel_nonneg hpd hpc _ _) (Wone_nonneg hd Q ε h p x w η i)) (hb j))

/-- **R4 with free prices**: the Schur test, R3 and the class-1 envelope. -/
theorem loadsP (ht : 1 ≤ x.t) {pd pc : ℝ} (hdp0 : 0 ≤ pd) (hdp1 : pd < 1) (hcp0 : 0 ≤ pc)
    (hcp1 : pc < 1) {C : ℝ} (G : ℕ) (w : Word d x.t) (hw : (x.P.bareRun w).isSome)
    (η : H₀) (a : A₀) {b : Fin x.t → ℝ} (hb : Paid1 hd Q ε h p x w η a b) :
    ∑ j, rateP hd Q ε h p x pd pc C G w η b j ^ 2 ≤
      2 * (C * (L₀).K.ρu) ^ 2 * (bound pd pc G ^ 2 * D0.envelope hd ε h + 1) *
        scoreB26 K₀ x.P X₀ (pay hd Q ε h p x f₀) C₀ w η a := by
  have hB : 0 ≤ bound pd pc G := bound_nonneg hdp1 hcp1
  have hs := Envelope.schur (fun j i : Fin x.t => kernel pd pc G (cutoff hd Q ε h p x) j i)
    (Wone hd Q ε h p x w η) hB hB (fun j i => kernel_nonneg hdp0 hcp0 j i)
    (Wone_nonneg hd Q ε h p x w η) (fun j => kernel_row_le hdp0 hdp1 hcp0 hcp1 j)
    (fun i => kernel_col_le hdp0 hdp1 hcp0 hcp1 i)
  have hR := envelope_paid hd Q ε h p x ht w hw η a
  set E := scoreB26 K₀ x.P X₀ (pay hd Q ε h p x f₀) C₀ w η a with hE
  set g := fun j => ∑ i, kernel pd pc G (cutoff hd Q ε h p x) j i * Wone hd Q ε h p x w η i
    with hg
  have hsplit : ∑ j, (g j + b j) ^ 2 ≤ 2 * ∑ j, g j ^ 2 + 2 * ∑ j, b j ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact sum_le_sum fun j _ => by nlinarith [sq_nonneg (g j - b j)]
  have hgs : ∑ j, g j ^ 2 ≤ bound pd pc G ^ 2 * D0.envelope hd ε h * E := by
    calc ∑ j, g j ^ 2 ≤ bound pd pc G * bound pd pc G * ∑ i, Wone hd Q ε h p x w η i ^ 2 := hs
      _ ≤ bound pd pc G * bound pd pc G * (D0.envelope hd ε h * E) := by gcongr
      _ = _ := by ring
  calc ∑ j, rateP hd Q ε h p x pd pc C G w η b j ^ 2
      = (C * (L₀).K.ρu) ^ 2 * ∑ j, (g j + b j) ^ 2 := by
        rw [Finset.mul_sum]
        exact sum_congr rfl fun j _ => by unfold rateP; rw [hg]; ring
    _ ≤ (C * (L₀).K.ρu) ^ 2 * (2 * (bound pd pc G ^ 2 * D0.envelope hd ε h * E) + 2 * E) := by
        refine mul_le_mul_of_nonneg_left (hsplit.trans ?_) (sq_nonneg _)
        linarith [hb.2]
    _ = _ := by ring

/-- The constant inequality with free prices (`NamedConst` at `degPrice`, `contPrice`). -/
def ConstP (pd pc C : ℝ) (G : ℕ) : Prop :=
  2 * (C * (L₀).K.ρu) ^ 2 * (bound pd pc G ^ 2 * D0.envelope hd ε h + 1) ≤ (τ₀).χ

theorem constP_named (C : ℝ) (G : ℕ) :
    ConstP hd Q ε h (degPrice hd ε h) (contPrice hd ε) C G ↔ NamedConst hd Q ε h C G := Iff.rfl

/-- **R2 + R2′ + R5 in Peel form.** As `ProductBound`, but with any Peel majorant
whose loads are bounded by the named rates. -/
def PeelP (r : Input hd Q ε h p x) (u : U3) (z v : ℂ) (pd pc C : ℝ) (G : ℕ) : Prop :=
  ∀ w, x.P.live w → maskBare x.P x.n x.T w ≠ 0 → ∀ (η : H₀) (a : A₀),
  ∃ b, Paid1 hd Q ε h p x w η a b ∧
  ∀ (θ : Fin x.t → Fin m) (s : Witness.Sig (permBare x.P w)),
  ∃ (f : Finset (Fin x.t) → ℝ) (q : Fin x.t → Finset (Fin x.t) → ℝ),
    (∀ J, massAt hd Q ε h p x w η a u z v θ s J ≤ f J) ∧ (∀ j A, 0 ≤ q j A) ∧
    Copies.Peel f q ∧
    f ∅ ≤ Real.exp (linear (play hd Q ε h p x f₀ r (Score.view hd Q ε h p x η) a u z v) w +
        (τ₀).χ * scoreB26 K₀ x.P X₀ (pay hd Q ε h p x f₀) C₀ w η a / 2) ∧
    ∀ j, Copies.weight q j ≤ rateP hd Q ε h p x pd pc C G w η b j

/-- The product form is a special case of the Peel form. -/
theorem peel_of_product {r : Input hd Q ε h p x} {u : U3} {z v : ℂ} {C : ℝ} (hC : 0 ≤ C)
    {G : ℕ} (hB : ProductBound hd Q ε h p x r u z v C G) :
    PeelP hd Q ε h p x r u z v (degPrice hd ε h) (contPrice hd ε) C G := by
  classical
  intro w hw hm η a
  obtain ⟨b, hb, hB'⟩ := hB w hw hm η a
  refine ⟨b, hb, fun θ s => ?_⟩
  obtain ⟨M, hM, hJ⟩ := hB' θ s
  have ha : ∀ j, 0 ≤ rate hd Q ε h p x C G w η b j := rate_nonneg hd Q ε h p x hC G w η hb.1
  have hw' (j : Fin x.t) : Copies.weight (fun j (A : Finset (Fin x.t)) =>
      if A = ∅ then rate hd Q ε h p x C G w η b j else 0) j = rate hd Q ε h p x C G w η b j := by
    simp [Copies.weight]
  refine ⟨fun J => M * ∏ j ∈ J, rate hd Q ε h p x C G w η b j,
    fun j A => if A = ∅ then rate hd Q ε h p x C G w η b j else 0, hJ, fun j A => ?_,
    fun j T hj => ?_, by simpa using hM, fun j => (hw' j).le⟩
  · dsimp only
    split
    · exact ha j
    · exact le_rfl
  · dsimp only
    rw [Finset.sum_eq_single_of_mem ∅ (Finset.empty_mem_powerset T)
      (fun A _ hA => by simp only [if_neg hA, zero_mul])]
    rw [if_pos rfl, Finset.sdiff_empty, Finset.prod_insert hj]
    exact le_of_eq (by ring)

/-- **A necessary condition of the product form at the concrete D8 masses.** Under
`ProductBound` and `NamedConst`, on every family of disjoint free pairs the pair
masses satisfy `2 ∑ massAt{pair} ≤ χ E · exp(linear + χ E / 2)`, linearly in the
masses. (The Budget itself only forces `∑_J massAt(J)² ≤ e^{2l + 2χE}`.) A family of
two-centred keys violating this refutes `ProductBound`. -/
theorem productBound_pairs (ht : 1 ≤ x.t) {r : Input hd Q ε h p x} {u : U3} {z v : ℂ}
    {C : ℝ} {G : ℕ} (hc : NamedConst hd Q ε h C G)
    (hB : ProductBound hd Q ε h p x r u z v C G) (w : Word d x.t) (hw : x.P.live w)
    (hm : maskBare x.P x.n x.T w ≠ 0) (η : H₀) (a : A₀) (θ : Fin x.t → Fin m)
    (s : Witness.Sig (permBare x.P w)) (P : Finset (Fin x.t × Fin x.t))
    (hne : ∀ k ∈ P, k.1 ≠ k.2)
    (hdisj : (P : Set (Fin x.t × Fin x.t)).PairwiseDisjoint fun k => ({k.1, k.2} : Finset (Fin x.t))) :
    2 * ∑ k ∈ P, massAt hd Q ε h p x w η a u z v θ s {k.1, k.2} ≤
      (τ₀).χ * scoreB26 K₀ x.P X₀ (pay hd Q ε h p x f₀) C₀ w η a *
        Real.exp (linear (play hd Q ε h p x f₀ r (Score.view hd Q ε h p x η) a u z v) w +
          (τ₀).χ * scoreB26 K₀ x.P X₀ (pay hd Q ε h p x f₀) C₀ w η a / 2) := by
  have hbr : (x.P.bareRun w).isSome := x.P.sdl_bareLive_of_live w hw
  obtain ⟨b, hb, hB'⟩ := hB w hw hm η a
  obtain ⟨M, hM, hJ⟩ := hB' θ s
  have hM0 : 0 ≤ M := by
    have h0 := (massAt_nonneg hd Q ε h p x w η a u z v θ s ∅).trans (hJ ∅)
    simpa using h0
  have hpl := product_pairs_load (massAt hd Q ε h p x w η a u z v θ s) hM0
    (rate hd Q ε h p x C G w η b) hJ P hne hdisj
  have hS := scoreB26_ge_one K₀ x.P X₀ (pay hd Q ε h p x f₀)
    (fun w _ _ a => altAgy.euStatic_nonneg hd Q ε h p x w a _) (obstacle_ge hd ε) w η a
  have hS0 : 0 ≤ scoreB26 K₀ x.P X₀ (pay hd Q ε h p x f₀) C₀ w η a := zero_le_one.trans hS
  have hL := product_loads hd Q ε h p x ht G w hbr η a hb (C := C)
  have hR : ∑ j, rate hd Q ε h p x C G w η b j ^ 2 ≤
      (τ₀).χ * scoreB26 K₀ x.P X₀ (pay hd Q ε h p x f₀) C₀ w η a :=
    hL.trans (mul_le_mul_of_nonneg_right hc hS0)
  have hχ : 0 ≤ (τ₀).χ * scoreB26 K₀ x.P X₀ (pay hd Q ε h p x f₀) C₀ w η a :=
    mul_nonneg (D0.tolerance_pos hd ε h).1.le hS0
  calc 2 * ∑ k ∈ P, massAt hd Q ε h p x w η a u z v θ s {k.1, k.2}
      ≤ M * ∑ j, rate hd Q ε h p x C G w η b j ^ 2 := hpl
    _ ≤ M * ((τ₀).χ * scoreB26 K₀ x.P X₀ (pay hd Q ε h p x f₀) C₀ w η a) :=
        mul_le_mul_of_nonneg_left hR hM0
    _ ≤ _ := by rw [mul_comm]; exact mul_le_mul_of_nonneg_left hM hχ

/-- **R6 in Peel form**: `PeelP` and the constant inequality give `LiveCopy`. -/
theorem liveCopy_of_peelP (ht : 1 ≤ x.t) {pd pc C : ℝ} (hdp0 : 0 ≤ pd) (hdp1 : pd < 1)
    (hcp0 : 0 ≤ pc) (hcp1 : pc < 1) (G : ℕ) (hc : ConstP hd Q ε h pd pc C G)
    (r : Input hd Q ε h p x) {u : U3} {z v : ℂ}
    (hP : PeelP hd Q ε h p x r u z v pd pc C G) :
    LiveCopy hd Q ε h p x f₀ r u z v := by
  intro w hw hm η a θ s
  have hbr : (x.P.bareRun w).isSome := x.P.sdl_bareLive_of_live w hw
  obtain ⟨b, hb, hP'⟩ := hP w hw hm η a
  obtain ⟨F, q, hF, hq, hpeel, hF0, hwt⟩ := hP' θ s
  refine ⟨F, q, hF, hq, hpeel, hF0, ?_⟩
  have hS := scoreB26_ge_one K₀ x.P X₀ (pay hd Q ε h p x f₀)
    (fun w _ _ a => altAgy.euStatic_nonneg hd Q ε h p x w a _) (obstacle_ge hd ε) w η a
  have hS0 : 0 ≤ scoreB26 K₀ x.P X₀ (pay hd Q ε h p x f₀) C₀ w η a := zero_le_one.trans hS
  have hL := loadsP hd Q ε h p x ht hdp0 hdp1 hcp0 hcp1 G w hbr η a hb (C := C)
  have hw2 : ∑ j, Copies.weight q j ^ 2 ≤ ∑ j, rateP hd Q ε h p x pd pc C G w η b j ^ 2 :=
    sum_le_sum fun j _ => pow_le_pow_left₀ (sum_nonneg fun A _ => hq j A) (hwt j) 2
  exact hw2.trans (hL.trans (mul_le_mul_of_nonneg_right hc hS0))

/-- The interior hypothesis of the Peel route at one instance. -/
def PeelInterior (pd pc C : ℝ) (G : ℕ) : Prop :=
  (L₀).block.g < x.t → x.t < x.P.S.card →
  (∃ w : Word d x.t, x.P.live w ∧ maskBare x.P x.n x.T w ≠ 0) →
  ∀ u : U3, u ≠ 0 → (∀ j, ‖u j‖ ≤ (L₀).K.ρu) →
  ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ Real.exp (L₀).K.ν →
  ∀ v ∈ InterpLog.tube (L₀).K.rv,
  ∃ r : Input hd Q ε h p x, PeelP hd Q ε h p x r u z v pd pc C G

/-- `out.kbd` at one instance from the Peel route. -/
theorem kbd_of_peelP (hx : OK (L₀).K ε p x) {pd pc C : ℝ} (hdp0 : 0 ≤ pd) (hdp1 : pd < 1)
    (hcp0 : 0 ≤ pc) (hcp1 : pc < 1) (G : ℕ) (hc : ConstP hd Q ε h pd pc C G)
    (hi : PeelInterior hd Q ε h p x pd pc C G) :
    KBDBody hd x.P Q (M₀).kit.model.base.phiAt
      (L₀).K.ρu (L₀).K.ν (L₀).K.rv (L₀).K.CB x.n x.T := by
  have ht1 : 1 ≤ x.t := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,ht1⟩ := hx
    exact ht1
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
    obtain ⟨r, hB⟩ := hi (lt_of_not_ge ht) (lt_of_not_ge hn) hm u hu' hu z hz' hz v hv
    exact square_of_live hd Q ε h p x hx hu hz hv f₀ r
      (altAgy.euStatic_nonneg hd Q ε h p x) (altAgy.euStatic_paid hd Q ε h p x ht1)
      (liveCopy_of_peelP hd Q ε h p x ht1 hdp0 hdp1 hcp0 hcp1 G hc r hB)
  · exact kbd_zero_mask hd Q ε h p x hx fun w hw => by_contra fun he => hm ⟨w,hw,he⟩

/-- **R2 + R5 on the Fibre majorant, Peel form.** A majorant `g ≥ Fibre.joint`
(for instance an absolute polymer cost: the signed required parts in `Fibre.joint`
need not satisfy Peel themselves), the first component of `Fibre.Loads` at `g`, and
a Peel witness for `g` with loads at most the named rates. -/
def JointPeelP (r : Input hd Q ε h p x) (u : U3) (z v : ℂ) (pd pc C : ℝ) (G : ℕ) : Prop :=
  ∀ w, x.P.live w → maskBare x.P x.n x.T w ≠ 0 → ∀ (η : H₀) (a : A₀),
  ∃ b, Paid1 hd Q ε h p x w η a b ∧
  ∀ θ : Fin x.t → Fin m, ∃ δ : ℝ, 0 < δ ∧ ∃ g : Finset (Fin x.t) → ℝ,
    (∀ J, Fibre.joint hd Q ε h p x w η a u z v θ δ J ≤ g J) ∧
    Connected.exponent (Fibre.optional hd Q ε h p x w η a u z v θ) δ + Real.log (g ∅) ≤
      linear (play hd Q ε h p x f₀ r (Score.view hd Q ε h p x η) a u z v) w +
        (τ₀).χ * scoreB26 K₀ x.P X₀ (pay hd Q ε h p x f₀) C₀ w η a / 2 +
          Real.log (D0.base0 hd ε h) ∧
    ∃ q : Fin x.t → Finset (Fin x.t) → ℝ, (∀ j A, 0 ≤ q j A) ∧ Copies.Peel g q ∧
      ∀ j, Copies.weight q j ≤ rateP hd Q ε h p x pd pc C G w η b j

/-- The Fibre form implies the Peel form (via `Fibre.dominates`). -/
theorem peelP_of_joint (hx : OK (L₀).K ε p x) {r : Input hd Q ε h p x} {u : U3} {z v : ℂ}
    {pd pc C : ℝ} {G : ℕ} (hJ : JointPeelP hd Q ε h p x r u z v pd pc C G) :
    PeelP hd Q ε h p x r u z v pd pc C G := by
  intro w hw hm η a
  obtain ⟨b, hb, hJ'⟩ := hJ w hw hm η a
  refine ⟨b, hb, fun θ s => ?_⟩
  obtain ⟨δ, hδ, g, hg, h1, q, hq, hpeel, hwt⟩ := hJ' θ
  set E := Connected.exponent (Fibre.optional hd Q ε h p x w η a u z v θ) δ
  set F := Fibre.joint hd Q ε h p x w η a u z v θ δ
  set B := D0.base0 hd ε h
  have hB : 0 < B := zero_lt_one.trans_le (D0.base0_ge hd ε h)
  have hF : 0 < g ∅ :=
    zero_lt_one.trans_le ((Fibre.empty_ge hd Q ε h p x w η a u z v θ δ).trans (hg ∅))
  have hc : 0 ≤ Real.exp E / B := by positivity
  refine ⟨fun J => Real.exp E / B * g J, q,
    fun J => (Fibre.dominates hd Q ε h p x w η a u z v θ δ hx hw hδ s J).trans
      (mul_le_mul_of_nonneg_left (hg J) hc), hq, ?_, ?_, hwt⟩
  · intro j T hj
    have he := mul_le_mul_of_nonneg_left (hpeel j T hj) hc
    rw [Finset.mul_sum] at he
    exact he.trans_eq (sum_congr rfl fun _ _ => mul_left_comm _ _ _)
  · have he := Real.exp_le_exp.mpr h1
    rw [Real.exp_add, Real.exp_log hF, Real.exp_add _ (Real.log B), Real.exp_log hB] at he
    dsimp only
    rw [div_mul_eq_mul_div, div_le_iff₀ hB]
    exact he

/-- The canonical-charge form (the second component of `Fibre.Loads`, at names). -/
def JointChargeP (r : Input hd Q ε h p x) (u : U3) (z v : ℂ) (pd pc C : ℝ) (G : ℕ) : Prop :=
  ∀ w, x.P.live w → maskBare x.P x.n x.T w ≠ 0 → ∀ (η : H₀) (a : A₀),
  ∃ b, Paid1 hd Q ε h p x w η a b ∧
  ∀ θ : Fin x.t → Fin m, ∃ δ : ℝ, 0 < δ ∧
    Connected.exponent (Fibre.optional hd Q ε h p x w η a u z v θ) δ +
        Real.log (Fibre.joint hd Q ε h p x w η a u z v θ δ ∅) ≤
      linear (play hd Q ε h p x f₀ r (Score.view hd Q ε h p x η) a u z v) w +
        (τ₀).χ * scoreB26 K₀ x.P X₀ (pay hd Q ε h p x f₀) C₀ w η a / 2 +
          Real.log (D0.base0 hd ε h) ∧
    ∀ j, Copies.weight (Incident.charge (Fibre.joint hd Q ε h p x w η a u z v θ δ)) j ≤
      rateP hd Q ε h p x pd pc C G w η b j

theorem jointPeel_of_charge {r : Input hd Q ε h p x} {u : U3} {z v : ℂ} {pd pc C : ℝ} {G : ℕ}
    (hJ : JointChargeP hd Q ε h p x r u z v pd pc C G) :
    JointPeelP hd Q ε h p x r u z v pd pc C G := by
  intro w hw hm η a
  obtain ⟨b, hb, hJ'⟩ := hJ w hw hm η a
  refine ⟨b, hb, fun θ => ?_⟩
  obtain ⟨δ, hδ, h1, hwt⟩ := hJ' θ
  have hF := zero_lt_one.trans_le (Fibre.empty_ge hd Q ε h p x w η a u z v θ δ)
  exact ⟨δ, hδ, _, fun _ => le_rfl, h1, _, Incident.nonneg _, Incident.peel _ hF, hwt⟩

/-! ## 3. Word charges and the kernel -/

/-- **Kernel feeding.** Loads bounded by shape-indexed word charges (name `i`, degree
`k+1`, continuation `l`) with per-degree factor `ρu Γ ≤ pd` and continuation price
`pc` are bounded by the named rate. -/
theorem weight_le_rateP {pd pc C Γ : ℝ} (hpd : (L₀).K.ρu * Γ ≤ pd) (hΓ : 0 ≤ Γ) (hC : 0 ≤ C)
    (hpc : 0 ≤ pc) (G : ℕ) (w : Word d x.t) (η : H₀) (b : Fin x.t → ℝ)
    (q : Fin x.t → Finset (Fin x.t) → ℝ) (ch : Fin x.t → Fin x.t → ℕ → ℕ → ℝ)
    (hq : ∀ j, Copies.weight q j ≤ (∑ i, ∑ k ∈ range (cutoff hd Q ε h p x),
      ∑ l ∈ range (cutoff hd Q ε h p x), ch j i k l) + C * (L₀).K.ρu * b j)
    (hch : ∀ j i k l, ch j i k l ≤ if sep j i ≤ G * (k + 1) + l then
      C * (L₀).K.ρu * ((L₀).K.ρu * Γ) ^ k * pc ^ l * Wone hd Q ε h p x w η i else 0)
    (j : Fin x.t) : Copies.weight q j ≤ rateP hd Q ε h p x pd pc C G w η b j := by
  have hρ : 0 ≤ (L₀).K.ρu := (D0.tube_pos hd ε h).le
  have hρΓ : 0 ≤ (L₀).K.ρu * Γ := mul_nonneg hρ hΓ
  have hCρ : 0 ≤ C * (L₀).K.ρu := mul_nonneg hC hρ
  set N := cutoff hd Q ε h p x
  have hstep (i : Fin x.t) (k l : ℕ) : ch j i k l ≤ C * (L₀).K.ρu *
      ((if sep j i ≤ G * (k + 1) + l then pd ^ k * pc ^ l else 0) * Wone hd Q ε h p x w η i) := by
    refine (hch j i k l).trans ?_
    have hW := Wone_nonneg hd Q ε h p x w η i
    split_ifs
    · have hk := pow_le_pow_left₀ hρΓ hpd k
      have hl : 0 ≤ pc ^ l := pow_nonneg hpc l
      calc C * (L₀).K.ρu * ((L₀).K.ρu * Γ) ^ k * pc ^ l * Wone hd Q ε h p x w η i
          = C * (L₀).K.ρu * (((L₀).K.ρu * Γ) ^ k * pc ^ l * Wone hd Q ε h p x w η i) := by ring
        _ ≤ C * (L₀).K.ρu * (pd ^ k * pc ^ l * Wone hd Q ε h p x w η i) := by
            apply mul_le_mul_of_nonneg_left _ hCρ
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hk hl) hW
    · simp
  calc Copies.weight q j
      ≤ (∑ i, ∑ k ∈ range N, ∑ l ∈ range N, ch j i k l) + C * (L₀).K.ρu * b j := hq j
    _ ≤ (∑ i, ∑ k ∈ range N, ∑ l ∈ range N, C * (L₀).K.ρu *
          ((if sep j i ≤ G * (k + 1) + l then pd ^ k * pc ^ l else 0) *
            Wone hd Q ε h p x w η i)) + C * (L₀).K.ρu * b j := by
        exact add_le_add (sum_le_sum fun i _ => sum_le_sum fun k _ =>
          sum_le_sum fun l _ => hstep i k l) le_rfl
    _ = rateP hd Q ε h p x pd pc C G w η b j := by
        unfold rateP kernel
        rw [mul_add]
        congr 1
        rw [Finset.mul_sum]
        refine sum_congr rfl fun i _ => ?_
        rw [Finset.sum_mul, Finset.mul_sum]
        refine sum_congr rfl fun k _ => ?_
        rw [Finset.sum_mul, Finset.mul_sum]

/-- **R2 + R5, word form** (the remaining concrete target). R5 as in `JointPeelP`; a
Peel witness for `Fibre.joint` whose load at `j` is a sum of shape-indexed charges of
the marked words through `j`, plus the class-1 part `C ρu b j`. -/
def WordJoint (r : Input hd Q ε h p x) (u : U3) (z v : ℂ) (C Γ : ℝ) (G : ℕ) : Prop :=
  ∀ w, x.P.live w → maskBare x.P x.n x.T w ≠ 0 → ∀ (η : H₀) (a : A₀),
  ∃ b, Paid1 hd Q ε h p x w η a b ∧
  ∀ θ : Fin x.t → Fin m, ∃ δ : ℝ, 0 < δ ∧ ∃ g : Finset (Fin x.t) → ℝ,
    (∀ J, Fibre.joint hd Q ε h p x w η a u z v θ δ J ≤ g J) ∧
    Connected.exponent (Fibre.optional hd Q ε h p x w η a u z v θ) δ + Real.log (g ∅) ≤
      linear (play hd Q ε h p x f₀ r (Score.view hd Q ε h p x η) a u z v) w +
        (τ₀).χ * scoreB26 K₀ x.P X₀ (pay hd Q ε h p x f₀) C₀ w η a / 2 +
          Real.log (D0.base0 hd ε h) ∧
    ∃ (q : Fin x.t → Finset (Fin x.t) → ℝ) (ch : Fin x.t → Fin x.t → ℕ → ℕ → ℝ),
      (∀ j A, 0 ≤ q j A) ∧ Copies.Peel g q ∧
      (∀ j, Copies.weight q j ≤ (∑ i, ∑ k ∈ range (cutoff hd Q ε h p x),
        ∑ l ∈ range (cutoff hd Q ε h p x), ch j i k l) + C * (L₀).K.ρu * b j) ∧
      ∀ j i k l, ch j i k l ≤ if sep j i ≤ G * (k + 1) + l then
        C * (L₀).K.ρu * ((L₀).K.ρu * (stageUnit d * Γ)) ^ k *
          contPrice hd ε ^ l * Wone hd Q ε h p x w η i else 0

/-- **(T1)**, the per-degree domination: the tube times the stage factor of
Revision 4 and the remaining per-degree constant `Γ` is at most one half. -/
def DegreeTube (Γ : ℝ) : Prop := D0.tube hd ε h * (stageUnit d * Γ) ≤ 1 / 2

theorem jointPeel_of_word {r : Input hd Q ε h p x} {u : U3} {z v : ℂ} {C Γ : ℝ} (hC : 0 ≤ C)
    (hΓ : 0 ≤ Γ) {G : ℕ} (hT : DegreeTube hd ε h Γ) (hW : WordJoint hd Q ε h p x r u z v C Γ G) :
    JointPeelP hd Q ε h p x r u z v (1 / 2) (contPrice hd ε) C G := by
  intro w hw hm η a
  obtain ⟨b, hb, hW'⟩ := hW w hw hm η a
  refine ⟨b, hb, fun θ => ?_⟩
  obtain ⟨δ, hδ, g, hg, h1, q, ch, hq, hpeel, hlw, hch⟩ := hW' θ
  have hΓ' : 0 ≤ stageUnit d * Γ := mul_nonneg (stageUnit_pos d).le hΓ
  exact ⟨δ, hδ, g, hg, h1, q, hq, hpeel, weight_le_rateP hd Q ε h p x hT hΓ' hC
    (contPrice_pos hd ε).le G w η b q ch hlw hch⟩

/-- **R2 + R5, polymer form.** The Fibre majorant is dominated by the cost of a finite
polymer system (`Polymer.cost`); R5 is paid with the unmarked polymer weights; each
marked polymer through `j` is charged by shape at its name, or to the class-1 part. -/
def PolymerJoint (r : Input hd Q ε h p x) (u : U3) (z v : ℂ) (C Γ : ℝ) (G : ℕ) : Prop :=
  ∀ w, x.P.live w → maskBare x.P x.n x.T w ≠ 0 → ∀ (η : H₀) (a : A₀),
  ∃ b, Paid1 hd Q ε h p x w η a b ∧
  ∀ θ : Fin x.t → Fin m, ∃ δ : ℝ, 0 < δ ∧
    ∃ (n : ℕ) (mk : Fin n → Finset (Fin x.t)) (wt : Fin n → ℝ) (compat : Fin n → Fin n → Bool),
      (∀ γ, 0 ≤ wt γ) ∧
      (∀ J, Fibre.joint hd Q ε h p x w η a u z v θ δ J ≤ Polymer.cost mk wt compat J) ∧
      Connected.exponent (Fibre.optional hd Q ε h p x w η a u z v θ) δ +
          ∑ γ ∈ univ.filter (fun γ => mk γ = ∅), wt γ ≤
        linear (play hd Q ε h p x f₀ r (Score.view hd Q ε h p x η) a u z v) w +
          (τ₀).χ * scoreB26 K₀ x.P X₀ (pay hd Q ε h p x f₀) C₀ w η a / 2 +
            Real.log (D0.base0 hd ε h) ∧
      ∃ ch : Fin x.t → Fin x.t → ℕ → ℕ → ℝ,
        (∀ j, ∑ γ ∈ univ.filter (fun γ => j ∈ mk γ), wt γ ≤
          (∑ i, ∑ k ∈ range (cutoff hd Q ε h p x), ∑ l ∈ range (cutoff hd Q ε h p x),
            ch j i k l) + C * (L₀).K.ρu * b j) ∧
        ∀ j i k l, ch j i k l ≤ if sep j i ≤ G * (k + 1) + l then
          C * (L₀).K.ρu * ((L₀).K.ρu * (stageUnit d * Γ)) ^ k *
            contPrice hd ε ^ l * Wone hd Q ε h p x w η i else 0

/-- The polymer form gives the word form (`Polymer.cost_peel`, `Polymer.charge_weight`,
`Polymer.cost_empty_le`). -/
theorem word_of_polymer {r : Input hd Q ε h p x} {u : U3} {z v : ℂ} {C Γ : ℝ} {G : ℕ}
    (hP : PolymerJoint hd Q ε h p x r u z v C Γ G) : WordJoint hd Q ε h p x r u z v C Γ G := by
  intro w hw hm η a
  obtain ⟨b, hb, hP'⟩ := hP w hw hm η a
  refine ⟨b, hb, fun θ => ?_⟩
  obtain ⟨δ, hδ, n, mk, wt, compat, hwt, hdom, h1, ch, hlw, hch⟩ := hP' θ
  have hF : 0 < Polymer.cost mk wt compat ∅ :=
    zero_lt_one.trans_le ((Fibre.empty_ge hd Q ε h p x w η a u z v θ δ).trans (hdom ∅))
  have hlog : Real.log (Polymer.cost mk wt compat ∅) ≤
      ∑ γ ∈ univ.filter (fun γ => mk γ = ∅), wt γ := by
    rw [Real.log_le_iff_le_exp hF]
    exact Polymer.cost_empty_le hwt
  refine ⟨δ, hδ, Polymer.cost mk wt compat, hdom, by linarith, Polymer.charge mk wt, ch,
    fun j A => Polymer.charge_nonneg hwt j A, Polymer.cost_peel hwt, fun j => ?_, hch⟩
  rw [Polymer.charge_weight]
  exact hlw j

end Concrete

/-! ## 4. The D0 constants -/

section Constants
variable {d : ℕ} (hd : 2 ≤ d) (ε : ℝ) (h : 0 < ε)
local notation "τ₀" => (D0.tolerance hd ε h)

/-- The span coefficient of (W3) at the D0 gap and span (`SC.Words.span_free`;
`P21.initial_span` admits `c₁ = D0.span d (D0.small hd ε)` for the D2 originals). -/
def namedG : ℕ := D0.span d (D0.small hd ε) + 2 * D0.gap d (D0.small hd ε) + 4

/-- The admissible tube for the constant inequality, from D0 data before `D0.tube`. -/
def namedTube (C : ℝ) (G : ℕ) : ℝ :=
  Real.sqrt ((τ₀).χ / (2 * C ^ 2 *
    (64 * ((G : ℝ) + 1) ^ 2 / (1 - contPrice hd ε) ^ 4 * D0.envelope hd ε h + 1)))

theorem bound_half {pc : ℝ} (G : ℕ) : bound (1 / 2) pc G = 8 * ((G : ℝ) + 1) / (1 - pc) ^ 2 := by
  unfold bound
  rw [show ((1 : ℝ) - 1 / 2) ^ 2 * (1 - pc) ^ 2 = (1 - pc) ^ 2 / 4 by ring, div_div_eq_mul_div]
  ring

/-- **(T2) suffices for the constant inequality at degree price one half.** -/
theorem constP_of_tube {m : ℕ} (Q : Quadrature d m) {C : ℝ} (G : ℕ)
    (ht : D0.tube hd ε h ≤ namedTube hd ε h C G) :
    ConstP hd Q ε h (1 / 2) (contPrice hd ε) C G := by
  unfold ConstP
  have hc1 := contPrice_lt_one hd ε h
  have hχ : 0 < (τ₀).χ := (D0.tolerance_pos hd ε h).1
  have he := D0.envelope_pos hd ε h
  have hc : 0 < 1 - contPrice hd ε := by linarith
  have hB2 : bound (1 / 2) (contPrice hd ε) G ^ 2 =
      64 * ((G : ℝ) + 1) ^ 2 / (1 - contPrice hd ε) ^ 4 := by
    rw [bound_half]
    field_simp
    ring
  change 2 * (C * D0.tube hd ε h) ^ 2 *
    (bound (1 / 2) (contPrice hd ε) G ^ 2 * D0.envelope hd ε h + 1) ≤ (τ₀).χ
  rw [hB2]
  set D := 64 * ((G : ℝ) + 1) ^ 2 / (1 - contPrice hd ε) ^ 4 * D0.envelope hd ε h + 1 with hD
  have hD0 : 0 < D := by positivity
  rcases eq_or_ne C 0 with hC0 | hC0
  · rw [hC0]; simp only [zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, mul_zero]
    exact hχ.le
  have hC2 : 0 < C ^ 2 := by positivity
  have ht0 := (D0.tube_pos hd ε h).le
  have hsq : D0.tube hd ε h ^ 2 ≤ (τ₀).χ / (2 * C ^ 2 * D) := by
    have h2 := pow_le_pow_left₀ ht0 ht 2
    rwa [namedTube, ← hD, Real.sq_sqrt (by positivity)] at h2
  rw [le_div_iff₀ (by positivity)] at hsq
  calc 2 * (C * D0.tube hd ε h) ^ 2 * D = D0.tube hd ε h ^ 2 * (2 * C ^ 2 * D) := by ring
    _ ≤ (τ₀).χ := hsq

/-- **(T2) also gives the previous round's `NamedConst`** (`degPrice ≤ 1/2`). -/
theorem namedConst_of_tube {m : ℕ} (Q : Quadrature d m) {C : ℝ} (G : ℕ)
    (ht : D0.tube hd ε h ≤ namedTube hd ε h C G) : NamedConst hd Q ε h C G := by
  have h2 := constP_of_tube hd ε h Q G ht
  unfold ConstP at h2
  unfold NamedConst
  have hnb := namedBound_le hd ε h G
  have hnb0 := namedBound_nonneg hd ε h G
  have he := D0.envelope_pos hd ε h
  have hc1 := contPrice_lt_one hd ε h
  have hB : namedBound hd ε h G ≤ bound (1 / 2) (contPrice hd ε) G := by
    rw [bound_half]; exact hnb
  have hsq : namedBound hd ε h G ^ 2 ≤ bound (1 / 2) (contPrice hd ε) G ^ 2 :=
    pow_le_pow_left₀ hnb0 hB 2
  refine le_trans ?_ h2
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith [mul_le_mul_of_nonneg_right hsq he.le]

end Constants

/-! ## 5. Assembly -/

section Assembly
variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d)
local notation "L₀" => (plan hd Q ε h)

/-- The interior hypothesis of the word route at one instance (open: R2 word bound
and R5 at the concrete D8 coefficients). -/
def WordInterior (C Γ : ℝ) (G : ℕ) : Prop :=
  (L₀).block.g < x.t → x.t < x.P.S.card →
  (∃ w : Word d x.t, x.P.live w ∧ maskBare x.P x.n x.T w ≠ 0) →
  ∀ u : U3, u ≠ 0 → (∀ j, ‖u j‖ ≤ (L₀).K.ρu) →
  ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ Real.exp (L₀).K.ν →
  ∀ v ∈ InterpLog.tube (L₀).K.rv,
  ∃ r : Input hd Q ε h p x, WordJoint hd Q ε h p x r u z v C Γ G

/-- The interior hypothesis of the polymer route at one instance. -/
def PolymerInterior (C Γ : ℝ) (G : ℕ) : Prop :=
  (L₀).block.g < x.t → x.t < x.P.S.card →
  (∃ w : Word d x.t, x.P.live w ∧ maskBare x.P x.n x.T w ≠ 0) →
  ∀ u : U3, u ≠ 0 → (∀ j, ‖u j‖ ≤ (L₀).K.ρu) →
  ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ Real.exp (L₀).K.ν →
  ∀ v ∈ InterpLog.tube (L₀).K.rv,
  ∃ r : Input hd Q ε h p x, PolymerJoint hd Q ε h p x r u z v C Γ G

theorem wordInterior_of_polymer {C Γ : ℝ} {G : ℕ} (hP : PolymerInterior hd Q ε h p x C Γ G) :
    WordInterior hd Q ε h p x C Γ G := by
  intro h1 h2 h3 u hu hu' z hz hz' v hv
  obtain ⟨r, hr⟩ := hP h1 h2 h3 u hu hu' z hz hz' v hv
  exact ⟨r, word_of_polymer hd Q ε h p x hr⟩

theorem peelInterior_of_word (hx : OK (L₀).K ε p x) {C Γ : ℝ} (hC : 0 ≤ C) (hΓ : 0 ≤ Γ)
    {G : ℕ} (hT : DegreeTube hd ε h Γ) (hW : WordInterior hd Q ε h p x C Γ G) :
    PeelInterior hd Q ε h p x (1 / 2) (contPrice hd ε) C G := by
  intro h1 h2 h3 u hu hu' z hz hz' v hv
  obtain ⟨r, hr⟩ := hW h1 h2 h3 u hu hu' z hz hz' v hv
  exact ⟨r, peelP_of_joint hd Q ε h p x hx (jointPeel_of_word hd Q ε h p x hC hΓ hT hr)⟩

end Assembly

/-- **`out.kbd` (`P16.KbdGoal`) from the Peel route.** Constants first: the kernel
prices, `C` and `G` are functions of `(d, ε)` fixed before every instance. -/
theorem kbdGoal_of_peelP
    (pd pc C : ∀ {d : ℕ}, 2 ≤ d → (ε : ℝ) → 0 < ε → ℝ) (G : ∀ {d : ℕ}, 2 ≤ d → ℝ → ℕ)
    (hpd : ∀ {d : ℕ} (hd : 2 ≤ d) (ε : ℝ) (h : 0 < ε), 0 ≤ pd hd ε h ∧ pd hd ε h < 1)
    (hpc : ∀ {d : ℕ} (hd : 2 ≤ d) (ε : ℝ) (h : 0 < ε), 0 ≤ pc hd ε h ∧ pc hd ε h < 1)
    (hc : ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε),
      ConstP hd Q ε h (pd hd ε h) (pc hd ε h) (C hd ε h) (G hd ε))
    (hi : ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
      (p : Par) (x : Instc d), OK (plan hd Q ε h).K ε p x →
        PeelInterior hd Q ε h p x (pd hd ε h) (pc hd ε h) (C hd ε h) (G hd ε)) :
    P16.KbdGoal :=
  fun hd Q ε h p x hx => kbd_of_peelP hd Q ε h p x hx (hpd hd ε h).1 (hpd hd ε h).2
    (hpc hd ε h).1 (hpc hd ε h).2 (G hd ε) (hc hd Q ε h) (hi hd Q ε h p x hx)

/-- **`out.kbd` from the word route with the D0 constants.** `G = namedG`, degree
price one half, continuation price `contPrice`; the two tube inequalities (T1)
(`DegreeTube`, Revision 4) and (T2) (`namedTube`) and the open `WordInterior`. -/
theorem kbdGoal_of_words (C Γ : ∀ {d : ℕ}, 2 ≤ d → (ε : ℝ) → 0 < ε → ℝ)
    (hC : ∀ {d : ℕ} (hd : 2 ≤ d) (ε : ℝ) (h : 0 < ε), 0 ≤ C hd ε h)
    (hΓ : ∀ {d : ℕ} (hd : 2 ≤ d) (ε : ℝ) (h : 0 < ε), 0 ≤ Γ hd ε h)
    (hT1 : ∀ {d : ℕ} (hd : 2 ≤ d) (ε : ℝ) (h : 0 < ε), DegreeTube hd ε h (Γ hd ε h))
    (hT2 : ∀ {d : ℕ} (hd : 2 ≤ d) (ε : ℝ) (h : 0 < ε),
      D0.tube hd ε h ≤ namedTube hd ε h (C hd ε h) (namedG hd ε))
    (hW : ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
      (p : Par) (x : Instc d), OK (plan hd Q ε h).K ε p x →
        WordInterior hd Q ε h p x (C hd ε h) (Γ hd ε h) (namedG hd ε)) :
    P16.KbdGoal :=
  kbdGoal_of_peelP (fun _ _ _ => 1 / 2) (fun hd ε _ => contPrice hd ε) C (fun hd ε => namedG hd ε)
    (fun _ _ _ => ⟨by norm_num, by norm_num⟩)
    (fun hd ε h => ⟨(contPrice_pos hd ε).le, contPrice_lt_one hd ε h⟩)
    (fun hd Q ε h => constP_of_tube hd ε h Q _ (hT2 hd ε h))
    (fun hd Q ε h p x hx => peelInterior_of_word hd Q ε h p x hx (hC hd ε h) (hΓ hd ε h)
      (hT1 hd ε h) (hW hd Q ε h p x hx))

/-- **`out.kbd` from the polymer route with the D0 constants** (the most concrete
form of the remaining hypothesis: a polymer domination of the Fibre majorant, R5 on
the unmarked polymers, and shape bounds on the marked ones). -/
theorem kbdGoal_of_polymers (C Γ : ∀ {d : ℕ}, 2 ≤ d → (ε : ℝ) → 0 < ε → ℝ)
    (hC : ∀ {d : ℕ} (hd : 2 ≤ d) (ε : ℝ) (h : 0 < ε), 0 ≤ C hd ε h)
    (hΓ : ∀ {d : ℕ} (hd : 2 ≤ d) (ε : ℝ) (h : 0 < ε), 0 ≤ Γ hd ε h)
    (hT1 : ∀ {d : ℕ} (hd : 2 ≤ d) (ε : ℝ) (h : 0 < ε), DegreeTube hd ε h (Γ hd ε h))
    (hT2 : ∀ {d : ℕ} (hd : 2 ≤ d) (ε : ℝ) (h : 0 < ε),
      D0.tube hd ε h ≤ namedTube hd ε h (C hd ε h) (namedG hd ε))
    (hP : ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
      (p : Par) (x : Instc d), OK (plan hd Q ε h).K ε p x →
        PolymerInterior hd Q ε h p x (C hd ε h) (Γ hd ε h) (namedG hd ε)) :
    P16.KbdGoal :=
  kbdGoal_of_words C Γ hC hΓ hT1 hT2
    (fun hd Q ε h p x hx => wordInterior_of_polymer hd Q ε h p x (hP hd Q ε h p x hx))


end CritFPTAS.CA1V2J.P16.altNamed
end
