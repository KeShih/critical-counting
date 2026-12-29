import CritFPTAS.CA1V2_P16
import CritFPTAS.CA1V2_P16_alt_agy_Units
import CritFPTAS.CA1V2_P16_alt_named_Kernel

/-!
# P16 (named alternate). R2 at names, R3, the Schur load and R6 → `out.kbd`

CA1V2-design.md, "P16 route" (R0–R6) and "P16 option (B)". Units: the
direct `D0.u7` units `altAgy.euStatic` (CA1V2_P16_alt_agy_Units.lean:506).

* **R3, proved** (`envelope_paid`): the (M3) envelope at names
  `Wone w η i = (∑_k e^{-small·len k} W_fam(i,k)²)^{1/2}` (ties.md:50–52,
  stops.md:91–96; `W_fam` sums the slot prices `Wpr` of N16 `B_i`, `J_i`,
  `A_i(r)`, `E_i(r)`) satisfies `∑_i Wone² ≤ envelope · scoreB26(pay euStatic)`,
  from `altAgy.euStatic_m3`.
* **R2 at names** (`ForeSingletonNamed`, the design's statement with the
  R2′ class-1 envelope `b`, `∑ b² ≤ score`; `b = 0` is R2 itself) and its
  multi-site form `ProductNamed`, with rate
  `a_j = C ρu (∑_i Kn j i · Wone i + b_j)`. `product_of_singletons`:
  singletons plus the factorization `Factorized` give the product form.
  `singletons_insufficient`: without factorization a singleton bound gives
  no load bound (a two-site mass forces `1 ≤ f'∅ · w₀ · (1 + w₁)` for every
  Peel majorant), so the design's R4 step through `singleton_loads` needs
  `Factorized`, or R2 must be stated in product form. `massAt_perm`,
  `foreSingleton_perm`: R2 holds at permanent sites. `singleton_owner`: a
  free singleton has an owner part centring it inside one of its spans.
* **R4, proved** (`product_loads`): the Schur test with the named kernel at
  D0 prices (`namedBound`, CA1V2_P16_alt_named_Kernel.lean), R3 and `b` give
  `∑_j a_j² ≤ 2 (C ρu)² (namedBound² · envelope + 1) · score`.
* **R6, proved** (`liveCopy_of_bound`, `kbd_of_named`, `kbdGoal_of_named`):
  `ProductBound` (R2 + R2′ + R5: a product majorant whose normalization is
  paid by the linear predictor) + `NamedConst`
  (`2 (C ρu)² (namedBound² envelope + 1) ≤ χ`) give `LiveCopy` for
  `euStatic`, hence `KBDBody`, hence `P16.KbdGoal`. Two sufficient forms:
  `bound_of_named` (the design's `ProductNamed`, normalization `massAt ∅`,
  with `EmptyMass` = R5) and `bound_of_joint` (`JointNamed`: the product
  bound on the Fibre majorant `Fibre.joint`, empty value `≥ 1`, with R5 the
  first component of `Fibre.Loads`; through `Fibre.dominates`).

Open hypotheses of `kbdGoal_of_named` (named, constants `C G` first):
`ProductBound` at the concrete D8 coefficients (for instance via
`ProductNamed` and `EmptyMass`) and `NamedConst` (a D0-level inequality;
D0 chooses `tube` after `χ` but not against `C`, `namedBound`, `envelope`).

Revisions 3/4: nothing here reads `D0.margin`, `D5.window`, `D10.tickets`
or `D11.reach` directly; the plan `L₀` (whose readout constants contain
`D0.contour`, `D0.radius`) and `D8.uCap` enter only as unexpanded terms.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.altNamed
open Finset MeasureTheory AH SCB25 ReadoutAsm CA2 SC.Phi Predict

set_option maxHeartbeats 800000
set_option maxRecDepth 4096

/-! ## 1. Abstract steps -/

section Abstract

/-- A product majorant gives the one-copy budget (restated from
`P16.altClaude.budget_of_product`, CA1V2_P16_alt_claude.lean). -/
theorem budget_of_product {V : Type} [Fintype V] [DecidableEq V] {d t : ℕ}
    (P : DirectedProblem V d) (w : Word d t) (K : Finset (Copies.Key d t))
    (b : Copies.Key d t → ℂ) {l loss M : ℝ} (a : Fin t → ℝ) (ha : ∀ j, 0 ≤ a j)
    (hm : ∀ J, Copies.mass P w K b J ≤ M * ∏ j ∈ J, a j)
    (hM : M ≤ Real.exp (l + loss / 2)) (hs : ∑ j, a j ^ 2 ≤ loss) :
    Copies.Budget P w K b l loss := by
  classical
  have hw (j : Fin t) :
      Copies.weight (fun j (A : Finset (Fin t)) => if A = ∅ then a j else 0) j = a j := by
    simp [Copies.weight]
  refine ⟨fun J => M * ∏ j ∈ J, a j, fun j A => if A = ∅ then a j else 0, hm,
    fun j A => ?_, fun j T hj => ?_, by simpa using hM, by simpa only [hw] using hs⟩
  · dsimp only
    split
    · exact ha j
    · exact le_rfl
  · dsimp only
    rw [Finset.sum_eq_single_of_mem ∅ (Finset.empty_mem_powerset T)
      (fun A _ hA => by simp only [if_neg hA, zero_mul])]
    rw [if_pos rfl, Finset.sdiff_empty, Finset.prod_insert hj]
    exact le_of_eq (by ring)

/-- Singleton bounds and factorization give the product form. -/
theorem product_of_singletons {ι : Type} [DecidableEq ι] (f : Finset ι → ℝ) (r : ι → ℝ)
    (hr : ∀ j, 0 ≤ r j) (hf : ∀ J, 0 ≤ f J)
    (hfac : ∀ j S, j ∉ S → f (insert j S) ≤ f {j} / f ∅ * f S)
    (hs : ∀ j, f {j} ≤ r j * f ∅) (J : Finset ι) :
    f J ≤ f ∅ * ∏ j ∈ J, r j := by
  induction J using Finset.induction_on with
  | empty => simp
  | @insert j S hj ih =>
    rw [prod_insert hj]
    have hq : f {j} / f ∅ ≤ r j := by
      rcases (hf ∅).lt_or_eq with h0 | h0
      · exact (div_le_iff₀ h0).mpr (hs j)
      · rw [← h0, div_zero]; exact hr j
    calc f (insert j S) ≤ f {j} / f ∅ * f S := hfac j S hj
      _ ≤ r j * f S := mul_le_mul_of_nonneg_right hq (hf S)
      _ ≤ r j * (f ∅ * ∏ j ∈ S, r j) := mul_le_mul_of_nonneg_left ih (hr j)
      _ = f ∅ * (r j * ∏ j ∈ S, r j) := by ring

/-- Singleton bounds alone do not bound Peel loads: a two-site mass with
vanishing one-site masses forces `1 ≤ f'∅ · w₀ · (1 + w₁)` for every
Peel majorant `(f', q)`, where `w_j = Copies.weight q j`. -/
theorem singletons_insufficient (f' : Finset (Fin 2) → ℝ) (q : Fin 2 → Finset (Fin 2) → ℝ)
    (hq : ∀ j A, 0 ≤ q j A) (hp : Copies.Peel f' q) (h0 : 0 ≤ f' ∅)
    (hpair : 1 ≤ f' {0, 1}) :
    1 ≤ f' ∅ * Copies.weight q 0 * (1 + Copies.weight q 1) := by
  have hw (j : Fin 2) (A : Finset (Fin 2)) : q j A ≤ Copies.weight q j :=
    single_le_sum (f := fun B => q j B) (fun B _ => hq j B) (mem_univ A)
  have hw0 (j : Fin 2) : 0 ≤ Copies.weight q j := sum_nonneg fun B _ => hq j B
  -- Peel at j = 1, T = ∅
  have h1 : f' {1} ≤ q 1 ∅ * f' ∅ := by
    have := hp 1 ∅ (notMem_empty 1)
    simpa using this
  -- Peel at j = 0, T = {1}
  have h2 : f' {0, 1} ≤ q 0 ∅ * f' {1} + q 0 {1} * f' ∅ := by
    have := hp 0 {1} (by decide)
    rw [show insert (0 : Fin 2) ({1} : Finset (Fin 2)) = {0, 1} from rfl] at this
    have hps : ({1} : Finset (Fin 2)).powerset = {∅, {1}} := by decide
    rw [hps, sum_pair (by decide)] at this
    simpa using this
  have h3 : q 0 ∅ * f' {1} ≤ Copies.weight q 0 * (Copies.weight q 1 * f' ∅) := by
    calc q 0 ∅ * f' {1} ≤ q 0 ∅ * (q 1 ∅ * f' ∅) :=
          mul_le_mul_of_nonneg_left h1 (hq 0 ∅)
      _ ≤ Copies.weight q 0 * (Copies.weight q 1 * f' ∅) :=
          mul_le_mul (hw 0 ∅) (mul_le_mul_of_nonneg_right (hw 1 ∅) h0)
            (mul_nonneg (hq 1 ∅) h0) (hw0 0)
  have h4 : q 0 {1} * f' ∅ ≤ Copies.weight q 0 * f' ∅ :=
    mul_le_mul_of_nonneg_right (hw 0 {1}) h0
  nlinarith

end Abstract

/-! ## 2. The concrete instance -/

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
local notation "S_c" => (D0.stops hd ε h)
local notation "f₀" => (altAgy.euStatic hd Q ε h p x)

/-- The masses of the tie classes at fixed data (Copies.mass of the signed,
normalized D8 coefficients; CA1V2_P16_Ties.lean:51). -/
def massAt (w : Word d x.t) (η : H₀) (a : A₀) (u : U3) (z v : ℂ) (θ : Fin x.t → Fin m)
    (s : Witness.Sig (permBare x.P w)) (J : Finset (Fin x.t)) : ℝ :=
  Copies.mass x.P w (Copies.names hd Q ε h p x w)
    (Copies.normalized hd Q ε h p x w η a u z v θ s) J

/-- The D6 status read at the sample (the one used by `euStatic_m3`). -/
def statusAt (η : H₀) : D6.Status x := D6.readStatus x L₀ p (D6.environment x L₀ p η)

/-- The span-discounted (M3) square envelope at an issuing pivot. -/
def envSq (w : Word d x.t) (η : H₀) (pv : Fin (x.t + 1)) : ℝ :=
  ∑ k : altAgy.AuxKey x.t, Real.exp (-(D0.small hd ε * (k.1.1.val : ℝ))) *
    (altAgy.auxSys hd Q ε h x w (statusAt hd Q ε h p x η)).Wfam d (S_c).Kw (S_c).Cb
      (S_c).δW pv k (η.1, η.2.1) ^ 2

lemma envSq_nonneg (w : Word d x.t) (η : H₀) (pv : Fin (x.t + 1)) :
    0 ≤ envSq hd Q ε h p x w η pv :=
  sum_nonneg fun _ _ => mul_nonneg (Real.exp_pos _).le (sq_nonneg _)

/-- The forecast envelope `W^one` at a name (ties.md:50, (M3)). Names use the
key orientation of `Copies.key` (index `i` is the raw position `rev i`), so
`sep j i` is the raw distance from a centred time to the name. -/
def Wone (w : Word d x.t) (η : H₀) (i : Fin x.t) : ℝ :=
  Real.sqrt (envSq hd Q ε h p x w η (Fin.rev i).castSucc)

lemma Wone_nonneg (w : Word d x.t) (η : H₀) (i : Fin x.t) :
    0 ≤ Wone hd Q ε h p x w η i := Real.sqrt_nonneg _

/-- The score of the direct `D0.u7` units dominates their unit value. -/
lemma euStatic_le_score (w : Word d x.t) (η : H₀) (a : A₀) :
    f₀ w a (Score.view hd Q ε h p x η) ≤ scoreB26 K₀ x.P X₀ (pay hd Q ε h p x f₀) C₀ w η a := by
  unfold scoreB26
  rw [rObs_eq_rObsB]
  have h0 := rObsB_nonneg x.P x.t w
  have hc : (0 : ℝ) ≤ C₀ := zero_le_one.trans (obstacle_ge hd ε)
  have : 0 ≤ C₀ * (1 + rObsB x.P x.t w) := mul_nonneg hc (by linarith)
  change f₀ w a (Score.view hd Q ε h p x η) ≤ f₀ w a (Score.view hd Q ε h p x η) + _
  linarith

/-- **R3** (`EnvelopePaid`) for the direct units, with `κ = D0.envelope`. -/
theorem envelope_paid (ht : 1 ≤ x.t) (w : Word d x.t) (hw : (x.P.bareRun w).isSome)
    (η : H₀) (a : A₀) :
    ∑ i, Wone hd Q ε h p x w η i ^ 2 ≤
      D0.envelope hd ε h * scoreB26 K₀ x.P X₀ (pay hd Q ε h p x f₀) C₀ w η a := by
  have hm := altAgy.euStatic_m3 hd Q ε h p x ht w hw η a
  have hz := Score.z_nonneg hd ε x w
  have hsq (i : Fin x.t) :
      Wone hd Q ε h p x w η i ^ 2 = envSq hd Q ε h p x w η (Fin.rev i).castSucc :=
    Real.sq_sqrt (envSq_nonneg hd Q ε h p x w η _)
  have hrev : ∑ i : Fin x.t, envSq hd Q ε h p x w η (Fin.rev i).castSucc =
      ∑ i : Fin x.t, envSq hd Q ε h p x w η i.castSucc :=
    Equiv.sum_comp Fin.revPerm (fun i : Fin x.t => envSq hd Q ε h p x w η i.castSucc)
  have hcast : ∑ i : Fin x.t, envSq hd Q ε h p x w η i.castSucc ≤
      ∑ pv : Fin (x.t + 1), envSq hd Q ε h p x w η pv := by
    rw [Fin.sum_univ_castSucc]
    linarith [envSq_nonneg hd Q ε h p x w η (Fin.last x.t)]
  have he : ∑ pv : Fin (x.t + 1), envSq hd Q ε h p x w η pv ≤
      D0.envelope hd ε h * f₀ w a (Score.view hd Q ε h p x η) := by
    have : Probe2A5.zWord x.P (D0.path hd ε) w + ∑ pv : Fin (x.t + 1),
        envSq hd Q ε h p x w η pv ≤ D0.envelope hd ε h * f₀ w a (Score.view hd Q ε h p x η) :=
      hm
    linarith
  simp_rw [hsq]
  rw [hrev]
  exact hcast.trans (he.trans (mul_le_mul_of_nonneg_left
    (euStatic_le_score hd Q ε h p x w η a) (D0.envelope_pos hd ε h).le))

/-- The degree and continuation cutoff of the named kernel: every degree of
a placement is at most `D8.uCap`, every continuation at most the horizon. -/
def cutoff : ℕ := D8.uCap L₀ p x + x.t + 1

/-- The named kernel on the sites of this instance. -/
def Kn (G : ℕ) (j i : Fin x.t) : ℝ := named hd ε h G (cutoff hd Q ε h p x) j i

/-- The singleton weight `a_j = C ρu (∑_i K j i Wone i + b_j)`. `b` is a
class-1 envelope paid by the score itself (R2′ of the design: arriving
labels, levels and stops against the Z part, ties.md:58–62); `b = 0` is
the design's R2. -/
def rate (C : ℝ) (G : ℕ) (w : Word d x.t) (η : H₀) (b : Fin x.t → ℝ) (j : Fin x.t) : ℝ :=
  C * (L₀).K.ρu * ((∑ i, Kn hd Q ε h p x G j i * Wone hd Q ε h p x w η i) + b j)

lemma rate_nonneg {C : ℝ} (hC : 0 ≤ C) (G : ℕ) (w : Word d x.t) (η : H₀)
    {b : Fin x.t → ℝ} (hb : ∀ j, 0 ≤ b j) (j : Fin x.t) :
    0 ≤ rate hd Q ε h p x C G w η b j := by
  have ht : 0 ≤ (L₀).K.ρu := (D0.tube_pos hd ε h).le
  unfold rate
  exact mul_nonneg (mul_nonneg hC ht) (add_nonneg (sum_nonneg fun i _ =>
    mul_nonneg (named_nonneg hd ε h _ _ _ _) (Wone_nonneg hd Q ε h p x w η i)) (hb j))

/-- A class-1 envelope: nonnegative, with square sum paid by the score. -/
def Paid1 (w : Word d x.t) (η : H₀) (a : A₀) (b : Fin x.t → ℝ) : Prop :=
  (∀ j, 0 ≤ b j) ∧ ∑ j, b j ^ 2 ≤ scoreB26 K₀ x.P X₀ (pay hd Q ε h p x f₀) C₀ w η a

/-- **R2 at names**, as stated in the design (mass ∅ on the right), with the
class-1 envelope `b` of R2′ chosen at fixed `(w, η, a)`. -/
def ForeSingletonNamed (u : U3) (z v : ℂ) (C : ℝ) (G : ℕ) : Prop :=
  ∀ w, x.P.live w → maskBare x.P x.n x.T w ≠ 0 → ∀ (η : H₀) (a : A₀),
  ∃ b, Paid1 hd Q ε h p x w η a b ∧
  ∀ (θ : Fin x.t → Fin m) (s : Witness.Sig (permBare x.P w)) (j : Fin x.t),
    massAt hd Q ε h p x w η a u z v θ s {j} ≤
      rate hd Q ε h p x C G w η b j * massAt hd Q ε h p x w η a u z v θ s ∅

/-- The factorization used by `Envelope.singleton_loads` (`hfac`). -/
def Factorized (u : U3) (z v : ℂ) : Prop :=
  ∀ w, x.P.live w → maskBare x.P x.n x.T w ≠ 0 →
  ∀ (η : H₀) (a : A₀) (θ : Fin x.t → Fin m) (s : Witness.Sig (permBare x.P w))
    (j : Fin x.t) (S : Finset (Fin x.t)), j ∉ S →
    massAt hd Q ε h p x w η a u z v θ s (insert j S) ≤
      massAt hd Q ε h p x w η a u z v θ s {j} / massAt hd Q ε h p x w η a u z v θ s ∅ *
        massAt hd Q ε h p x w η a u z v θ s S

/-- **R2 at names, multi-site form** (what `Copies.Budget` needs). -/
def ProductNamed (u : U3) (z v : ℂ) (C : ℝ) (G : ℕ) : Prop :=
  ∀ w, x.P.live w → maskBare x.P x.n x.T w ≠ 0 → ∀ (η : H₀) (a : A₀),
  ∃ b, Paid1 hd Q ε h p x w η a b ∧
  ∀ (θ : Fin x.t → Fin m) (s : Witness.Sig (permBare x.P w)) (J : Finset (Fin x.t)),
    massAt hd Q ε h p x w η a u z v θ s J ≤
      massAt hd Q ε h p x w η a u z v θ s ∅ * ∏ j ∈ J, rate hd Q ε h p x C G w η b j

lemma massAt_nonneg (w : Word d x.t) (η : H₀) (a : A₀) (u : U3) (z v : ℂ)
    (θ : Fin x.t → Fin m) (s : Witness.Sig (permBare x.P w)) (J : Finset (Fin x.t)) :
    0 ≤ massAt hd Q ε h p x w η a u z v θ s J := by
  unfold massAt Copies.mass
  exact sum_nonneg fun k _ => Copies.c_nonneg x.P w _ J k

/-- R2 is automatic at a permanent site: keys are empty there
(`Copies.key`, CA1V2_P16_Copies.lean:98), so no key allows `{j}`. -/
theorem massAt_perm (w : Word d x.t) (η : H₀) (a : A₀) (u : U3) (z v : ℂ)
    (θ : Fin x.t → Fin m) (s : Witness.Sig (permBare x.P w)) (j : Fin x.t)
    (hj : (Fin.rev j).val ∈ permBare x.P w) :
    massAt hd Q ε h p x w η a u z v θ s {j} = 0 := by
  classical
  unfold massAt Copies.mass
  refine sum_eq_zero fun k hk => ?_
  obtain ⟨i, _, rfl⟩ := mem_image.mp hk
  unfold Copies.contribution
  rw [if_neg]
  rintro ⟨hs, _⟩
  have hjs := hs (mem_singleton_self j)
  simp only [Copies.support, mem_filter, mem_univ, true_and] at hjs
  apply hjs
  simp only [Copies.label, Copies.key, if_pos hj]

/-- The owner of a free singleton (the starting point of R2): a part of the
placement whose source centres `rev j` and one of whose replay spans
(`ReplayScale.spans`, CA1V2_P16_Replay.lean:243) contains `rev j`. -/
theorem singleton_owner (w : Word d x.t) (i : Fin (D8.placements L₀ p x w).length)
    (j : Fin x.t) (v : D2.Row d) (hk : Copies.label hd Q ε h p x w i j = [v]) :
    ∃ I ∈ (D8.placements L₀ p x w).get i, Fin.rev j ∈ I.hist.src.centered ∧
      ∃ z ∈ ReplayScale.spans L₀ p I.hist, (Fin.rev j).val ∈ Icc z.1 z.2 := by
  classical
  simp only [Copies.label, Copies.key] at hk
  split at hk
  · exact absurd hk (by simp)
  have hmem : v ∈ Copies.keep (ReplayScale.owners L₀ p ((D8.placements L₀ p x w).get i)
      (Fin.rev j)) := by rw [hk]; exact List.mem_singleton_self v
  obtain ⟨b, hb, hbv⟩ := List.mem_filterMap.mp hmem
  have hb1 : b.1 = true := by
    by_contra hn
    simp [hn] at hbv
  obtain ⟨I, hI, hbI⟩ := List.mem_flatMap.mp hb
  obtain ⟨z, hz, hbz⟩ := List.mem_flatMap.mp hbI
  refine ⟨I, hI, ?_, z, hz, ?_⟩
  · by_contra hc
    split at hbz
    · simp only [ReplayScale.entry, if_neg hc] at hbz
      split at hbz
      · simp only [List.mem_singleton] at hbz
        rw [hbz] at hb1
        exact Bool.false_ne_true hb1
      · simp at hbz
    · simp at hbz
  · by_contra hc
    rw [if_neg hc] at hbz
    simp at hbz

theorem foreSingleton_perm {C : ℝ} (hC : 0 ≤ C) (G : ℕ) (w : Word d x.t) (η : H₀) (a : A₀)
    (u : U3) (z v : ℂ) (θ : Fin x.t → Fin m) (s : Witness.Sig (permBare x.P w)) (j : Fin x.t)
    (hj : (Fin.rev j).val ∈ permBare x.P w) {b : Fin x.t → ℝ} (hb : ∀ j, 0 ≤ b j) :
    massAt hd Q ε h p x w η a u z v θ s {j} ≤
      rate hd Q ε h p x C G w η b j * massAt hd Q ε h p x w η a u z v θ s ∅ := by
  rw [massAt_perm hd Q ε h p x w η a u z v θ s j hj]
  exact mul_nonneg (rate_nonneg hd Q ε h p x hC G w η hb j)
    (massAt_nonneg hd Q ε h p x w η a u z v θ s ∅)

theorem product_of_named {u : U3} {z v : ℂ} {C : ℝ} (hC : 0 ≤ C) (G : ℕ)
    (hs : ForeSingletonNamed hd Q ε h p x u z v C G) (hf : Factorized hd Q ε h p x u z v) :
    ProductNamed hd Q ε h p x u z v C G := by
  intro w hw hm η a
  obtain ⟨b, hb, hs'⟩ := hs w hw hm η a
  exact ⟨b, hb, fun θ s J =>
    product_of_singletons (massAt hd Q ε h p x w η a u z v θ s)
      (rate hd Q ε h p x C G w η b) (rate_nonneg hd Q ε h p x hC G w η hb.1)
      (massAt_nonneg hd Q ε h p x w η a u z v θ s) (hf w hw hm η a θ s) (hs' θ s) J⟩

/-- **R4**: the Schur test at D0 prices, R3 and the class-1 envelope. -/
theorem product_loads (ht : 1 ≤ x.t) {C : ℝ} (G : ℕ) (w : Word d x.t)
    (hw : (x.P.bareRun w).isSome) (η : H₀) (a : A₀) {b : Fin x.t → ℝ}
    (hb : Paid1 hd Q ε h p x w η a b) :
    ∑ j, rate hd Q ε h p x C G w η b j ^ 2 ≤
      2 * (C * (L₀).K.ρu) ^ 2 * (namedBound hd ε h G ^ 2 * D0.envelope hd ε h + 1) *
        scoreB26 K₀ x.P X₀ (pay hd Q ε h p x f₀) C₀ w η a := by
  have hB := namedBound_nonneg hd ε h G
  have hs := Envelope.schur (Kn hd Q ε h p x G) (Wone hd Q ε h p x w η) hB hB
    (fun j i => named_nonneg hd ε h G _ j i) (Wone_nonneg hd Q ε h p x w η)
    (fun j => named_row_le hd ε h G _ j) (fun i => named_col_le hd ε h G _ i)
  have hR := envelope_paid hd Q ε h p x ht w hw η a
  set E := scoreB26 K₀ x.P X₀ (pay hd Q ε h p x f₀) C₀ w η a with hE
  set g := fun j => ∑ i, Kn hd Q ε h p x G j i * Wone hd Q ε h p x w η i with hg
  have hsplit : ∑ j, (g j + b j) ^ 2 ≤ 2 * ∑ j, g j ^ 2 + 2 * ∑ j, b j ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact sum_le_sum fun j _ => by nlinarith [sq_nonneg (g j - b j)]
  have hgs : ∑ j, g j ^ 2 ≤ namedBound hd ε h G ^ 2 * D0.envelope hd ε h * E := by
    calc ∑ j, g j ^ 2 ≤ namedBound hd ε h G * namedBound hd ε h G *
          ∑ i, Wone hd Q ε h p x w η i ^ 2 := hs
      _ ≤ namedBound hd ε h G * namedBound hd ε h G * (D0.envelope hd ε h * E) := by
          gcongr
      _ = _ := by ring
  calc ∑ j, rate hd Q ε h p x C G w η b j ^ 2
      = (C * (L₀).K.ρu) ^ 2 * ∑ j, (g j + b j) ^ 2 := by
        rw [Finset.mul_sum]
        exact sum_congr rfl fun j _ => by unfold rate; rw [hg]; ring
    _ ≤ (C * (L₀).K.ρu) ^ 2 * (2 * (namedBound hd ε h G ^ 2 * D0.envelope hd ε h * E) +
          2 * E) := by
        refine mul_le_mul_of_nonneg_left (hsplit.trans ?_) (sq_nonneg _)
        linarith [hb.2]
    _ = _ := by ring

/-- **R5** (open): the empty mass against the linear predictor. -/
def EmptyMass (r : Input hd Q ε h p x) (u : U3) (z v : ℂ) : Prop :=
  ∀ w, x.P.live w → maskBare x.P x.n x.T w ≠ 0 →
  ∀ (η : H₀) (a : A₀) (θ : Fin x.t → Fin m) (s : Witness.Sig (permBare x.P w)),
    massAt hd Q ε h p x w η a u z v θ s ∅ ≤
      Real.exp (linear (play hd Q ε h p x f₀ r (Score.view hd Q ε h p x η) a u z v) w +
        (τ₀).χ * scoreB26 K₀ x.P X₀ (pay hd Q ε h p x f₀) C₀ w η a / 2)

/-- The constant inequality closing R4 against the `χ` budget. -/
def NamedConst (C : ℝ) (G : ℕ) : Prop :=
  2 * (C * (L₀).K.ρu) ^ 2 * (namedBound hd ε h G ^ 2 * D0.envelope hd ε h + 1) ≤ (τ₀).χ

/-- **R2 + R5 with a free normalization.** At each `(θ, s)` a product
majorant whose normalization `M` is paid by the linear predictor. `M` may
differ from `massAt ∅` (which can vanish at a nonempty signature while
singleton masses do not). -/
def ProductBound (r : Input hd Q ε h p x) (u : U3) (z v : ℂ) (C : ℝ) (G : ℕ) : Prop :=
  ∀ w, x.P.live w → maskBare x.P x.n x.T w ≠ 0 → ∀ (η : H₀) (a : A₀),
  ∃ b, Paid1 hd Q ε h p x w η a b ∧
  ∀ (θ : Fin x.t → Fin m) (s : Witness.Sig (permBare x.P w)),
  ∃ M, M ≤ Real.exp (linear (play hd Q ε h p x f₀ r (Score.view hd Q ε h p x η) a u z v) w +
        (τ₀).χ * scoreB26 K₀ x.P X₀ (pay hd Q ε h p x f₀) C₀ w η a / 2) ∧
    ∀ J, massAt hd Q ε h p x w η a u z v θ s J ≤ M * ∏ j ∈ J, rate hd Q ε h p x C G w η b j

/-- The design's form (normalization `massAt ∅`) is a special case. -/
theorem bound_of_named {r : Input hd Q ε h p x} {u : U3} {z v : ℂ} {C : ℝ} {G : ℕ}
    (hP : ProductNamed hd Q ε h p x u z v C G) (hE : EmptyMass hd Q ε h p x r u z v) :
    ProductBound hd Q ε h p x r u z v C G := by
  intro w hw hm η a
  obtain ⟨b, hb, hP'⟩ := hP w hw hm η a
  exact ⟨b, hb, fun θ s => ⟨_, hE w hw hm η a θ s, hP' θ s⟩⟩

/-- **R6**: the product bound and the constant inequality give `LiveCopy`. -/
theorem liveCopy_of_bound (ht : 1 ≤ x.t) {C : ℝ} (hC : 0 ≤ C) (G : ℕ)
    (hc : NamedConst hd Q ε h C G) (r : Input hd Q ε h p x) {u : U3} {z v : ℂ}
    (hB : ProductBound hd Q ε h p x r u z v C G) :
    LiveCopy hd Q ε h p x f₀ r u z v := by
  intro w hw hm η a θ s
  have hbr : (x.P.bareRun w).isSome := x.P.sdl_bareLive_of_live w hw
  obtain ⟨b, hb, hB'⟩ := hB w hw hm η a
  obtain ⟨M, hM, hJ⟩ := hB' θ s
  refine budget_of_product x.P w _ _ (rate hd Q ε h p x C G w η b)
    (rate_nonneg hd Q ε h p x hC G w η hb.1) hJ hM ?_
  have hS := scoreB26_ge_one K₀ x.P X₀ (pay hd Q ε h p x f₀)
    (fun w _ _ a => altAgy.euStatic_nonneg hd Q ε h p x w a _) (obstacle_ge hd ε) w η a
  have hL := product_loads hd Q ε h p x ht G w hbr η a hb (C := C)
  have hS0 : 0 ≤ scoreB26 K₀ x.P X₀ (pay hd Q ε h p x f₀) C₀ w η a := zero_le_one.trans hS
  exact hL.trans (mul_le_mul_of_nonneg_right hc hS0)

theorem liveCopy_of_named (ht : 1 ≤ x.t) {C : ℝ} (hC : 0 ≤ C) (G : ℕ)
    (hc : NamedConst hd Q ε h C G) (r : Input hd Q ε h p x) {u : U3} {z v : ℂ}
    (hP : ProductNamed hd Q ε h p x u z v C G) (hE : EmptyMass hd Q ε h p x r u z v) :
    LiveCopy hd Q ε h p x f₀ r u z v :=
  liveCopy_of_bound hd Q ε h p x ht hC G hc r (bound_of_named hd Q ε h p x hP hE)

/-- **R2 + R5 on the Fibre majorant** (CA1V2_P16_Loads.lean:30). With the
optional gas divided out (`Fibre.bill`, B20), the first inequality is the
first component of `Fibre.Loads` at the linear predictor, and the second
is the named product bound on `Fibre.joint`, whose empty value is `≥ 1`. -/
def JointNamed (r : Input hd Q ε h p x) (u : U3) (z v : ℂ) (C : ℝ) (G : ℕ) : Prop :=
  ∀ w, x.P.live w → maskBare x.P x.n x.T w ≠ 0 → ∀ (η : H₀) (a : A₀),
  ∃ b, Paid1 hd Q ε h p x w η a b ∧
  ∀ θ : Fin x.t → Fin m, ∃ δ : ℝ, 0 < δ ∧
    Connected.exponent (Fibre.optional hd Q ε h p x w η a u z v θ) δ +
        Real.log (Fibre.joint hd Q ε h p x w η a u z v θ δ ∅) ≤
      linear (play hd Q ε h p x f₀ r (Score.view hd Q ε h p x η) a u z v) w +
        (τ₀).χ * scoreB26 K₀ x.P X₀ (pay hd Q ε h p x f₀) C₀ w η a / 2 +
          Real.log (D0.base0 hd ε h) ∧
    ∀ J, Fibre.joint hd Q ε h p x w η a u z v θ δ J ≤
      Fibre.joint hd Q ε h p x w η a u z v θ δ ∅ * ∏ j ∈ J, rate hd Q ε h p x C G w η b j

/-- The Fibre form implies the product bound (via `Fibre.dominates`). -/
theorem bound_of_joint (hx : OK (L₀).K ε p x) {r : Input hd Q ε h p x} {u : U3} {z v : ℂ}
    {C : ℝ} {G : ℕ} (hJ : JointNamed hd Q ε h p x r u z v C G) :
    ProductBound hd Q ε h p x r u z v C G := by
  intro w hw hm η a
  obtain ⟨b, hb, hJ'⟩ := hJ w hw hm η a
  refine ⟨b, hb, fun θ s => ?_⟩
  obtain ⟨δ, hδ, h1, h2⟩ := hJ' θ
  set E := Connected.exponent (Fibre.optional hd Q ε h p x w η a u z v θ) δ
  set F := Fibre.joint hd Q ε h p x w η a u z v θ δ
  set B := D0.base0 hd ε h
  have hB : 0 < B := zero_lt_one.trans_le (D0.base0_ge hd ε h)
  have hF : 0 < F ∅ := zero_lt_one.trans_le (Fibre.empty_ge hd Q ε h p x w η a u z v θ δ)
  refine ⟨Real.exp E / B * F ∅, ?_, fun J => ?_⟩
  · have he := Real.exp_le_exp.mpr h1
    rw [Real.exp_add, Real.exp_log hF, Real.exp_add _ (Real.log B), Real.exp_log hB] at he
    rw [div_mul_eq_mul_div, div_le_iff₀ hB]
    exact he
  · refine (Fibre.dominates hd Q ε h p x w η a u z v θ δ hx hw hδ s J).trans ?_
    calc Real.exp E / B * F J ≤ Real.exp E / B * (F ∅ * ∏ j ∈ J, rate hd Q ε h p x C G w η b j) :=
          mul_le_mul_of_nonneg_left (h2 J) (by positivity)
      _ = Real.exp E / B * F ∅ * ∏ j ∈ J, rate hd Q ε h p x C G w η b j := by ring

/-- The interior hypothesis of the named route at one instance. -/
def NamedInterior (C : ℝ) (G : ℕ) : Prop :=
  (L₀).block.g < x.t → x.t < x.P.S.card →
  (∃ w : Word d x.t, x.P.live w ∧ maskBare x.P x.n x.T w ≠ 0) →
  ∀ u : U3, u ≠ 0 → (∀ j, ‖u j‖ ≤ (L₀).K.ρu) →
  ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ Real.exp (L₀).K.ν →
  ∀ v ∈ InterpLog.tube (L₀).K.rv,
  ∃ r : Input hd Q ε h p x, ProductBound hd Q ε h p x r u z v C G

/-- `out.kbd` at one instance from the named route. -/
theorem kbd_of_named (hx : OK (L₀).K ε p x) {C : ℝ} (hC : 0 ≤ C) (G : ℕ)
    (hc : NamedConst hd Q ε h C G) (hi : NamedInterior hd Q ε h p x C G) :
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
      (liveCopy_of_bound hd Q ε h p x ht1 hC G hc r hB)
  · exact kbd_zero_mask hd Q ε h p x hx fun w hw => by_contra fun he => hm ⟨w,hw,he⟩

end Concrete

/-- **`out.kbd` (`P16.KbdGoal`) from the named route.** Constants first:
`C` and `G` are fixed before every instance. -/
theorem kbdGoal_of_named (C : ℝ) (hC : 0 ≤ C) (G : ℕ)
    (hc : ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε),
      NamedConst hd Q ε h C G)
    (hi : ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
      (p : Par) (x : Instc d), OK (plan hd Q ε h).K ε p x → NamedInterior hd Q ε h p x C G) :
    P16.KbdGoal :=
  fun hd Q ε h p x hx => kbd_of_named hd Q ε h p x hx hC G (hc hd Q ε h) (hi hd Q ε h p x hx)

end CritFPTAS.CA1V2J.P16.altNamed
end
