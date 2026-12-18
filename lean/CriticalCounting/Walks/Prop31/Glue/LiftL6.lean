import CriticalCounting.Walks.Prop31.Glue.SimLift
import CriticalCounting.Walks.Prop31.Lift.Sign
import CriticalCounting.Walks.Prop31.Lift.Induction

/-!
# Glue/LiftL6: L8's `LiftSys` from L6's lifts on `ℋ_s` (weights `π(a)`)

Lane L12 (glue). Paper (§6, tex 481–486):

> `(f̃⁺u)(a) = Σ_{b ≼ a} (c_{|a|}/c_{|b|}) ∂_{a∖b} f(b) u(b)` (eq:blocks) … Use the adjoints for
> real symbols as `f̃⁻`, extending complex linearly. … Products and analytic identities are
> preserved.

L6 defines the lifts on functions `Asg Ω → ℂ` (`liftP α`, `liftM ρ α s`, `lift ρ α s σ`) and the
norm `nrm2 ρ s` of `ℋ_s` (sum over `𝒜_s = {a | |a| ≤ s}` with weights `π(a) = wt ρ a`). L8's §8
consumes an abstract `Sec8.LiftSys ι w` on a weighted `ℓ²`. Here `ι = AsgS Ω s` (`= 𝒜_s`) and
`w = piW ρ s` (`a ↦ π(a)`).

## Main definitions and statements
* `liftSysL6 hρ s hα : LiftSys (AsgS Ω s) (piW ρ s)` — **the `LiftSys` of L6** (= `ofSim` of L6's
  similarity `Φ̂ = phiCLE`); `isSimLift_plus` (`Φ̂`), `isSimLift_minus` (`Ψ̂ = psiCLE`),
  `isSimLift_sgn` (`simE σ`), `isSimLift_bool`.
* `liftSysL6_L` — its lifts **are** L6's: `L (sgnB σ) (f|_{𝒜_s}) (u|_{𝒜_s}) = (lift ρ α s σ f u)|_{𝒜_s}`;
  `liftSysL6_plus` (`liftP`), `liftSysL6_minus` (`liftM`). Hence the four `LiftSys` fields
  (multiplicative, additive, unital, adjoint-paired) hold for L6's `liftP`/`liftM` on `ℋ_s`.
* `nrm2_eq`: `nrm2 ρ s u = nsq (piW ρ s) (u|_{𝒜_s})`.
* `nsq_err_eq` — the summand of L6's `Trial`: `‖(Ỹ^σ − Y)u‖²_{ℋ_s} = nsq w (Λ.err σ k u|)` for a
  symbol `Y` real on `𝒜_s` (`Y = k`).
* `trial_w` — L6's `Sys.Trial` in L8's weighted language (`angS`: the angle symbol on `𝒜_s`).

## Deviations
None. `sgnB : Sgn → Bool` maps `plus ↦ true`, `minus ↦ false` (L8's convention `L true` = plus).
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset ComplexConjugate

namespace CriticalCounting.Walks.Prop31.Glue

open Transport Sec8 FC Lift Asg

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {Ω : κ → Type*}
  [∀ j, DecidableEq (Ω j)] [∀ j, Fintype (Ω j)]

/-- L6's signs as L8's Booleans. -/
def sgnB : Sgn → Bool
  | .plus => true
  | .minus => false

/-- L8's Booleans as L6's signs. -/
def sgnOf : Bool → Sgn
  | true => .plus
  | false => .minus

@[simp] lemma sgnB_sgnOf (b : Bool) : sgnB (sgnOf b) = b := by cases b <;> rfl

/-- The weights `π(a)` on `𝒜_s`. -/
def piW (ρ : ∀ j, Ω j → ℝ) (s : ℕ) : AsgS Ω s → ℝ := fun a => wt ρ a.1

lemma piW_pos {ρ : ∀ j, Ω j → ℝ} (hρ : ∀ j ω, 0 < ρ j ω) (s : ℕ) : ∀ a, 0 < piW ρ s a :=
  fun a => wt_pos hρ a.1

/-- Restriction to `𝒜_s`. -/
def res (s : ℕ) (u : Asg Ω → ℂ) : AsgS Ω s → ℂ := fun a => u a.1

/-- Extension by zero from `𝒜_s`. -/
def extZ (s : ℕ) (x : AsgS Ω s → ℂ) : Asg Ω → ℂ :=
  fun a => if h : sz a ≤ s then x ⟨a, h⟩ else 0

lemma res_extZ (s : ℕ) (x : AsgS Ω s → ℂ) : res s (extZ s x) = x := by
  funext a; simp [res, extZ, a.2]

variable {ρ : ∀ j, Ω j → ℝ} (hρ : ∀ j ω, 0 < ρ j ω) (s : ℕ)

lemma toE_eq (u : Asg Ω → ℂ) : toE ρ s u = toW (piW ρ s) (res s u) := rfl

include hρ in
/-- The norm of `ℋ_s` is L4's weighted norm on `𝒜_s`. -/
lemma nrm2_eq (u : Asg Ω → ℂ) : nrm2 ρ s u = nsq (piW ρ s) (res s u) := by
  rw [← norm_toE_sq s hρ, toE_eq, norm_toW_sq (fun a => (piW_pos hρ s a).le)]

variable {α : ℝ} (hα : 0 < α)

/-- **L8's `LiftSys` of L6's lifts** on `ℋ_s` (weights `π(a)`). -/
def liftSysL6 : LiftSys (AsgS Ω s) (piW ρ s) := ofSim (piW_pos hρ s) (phiCLE hρ s hα)

lemma isSimLift_plus : IsSimLift (liftSysL6 hρ s hα) true (phiCLE hρ s hα) :=
  isSimLift_ofSim_true _ _

lemma isSimLift_minus : IsSimLift (liftSysL6 hρ s hα) false (psiCLE hρ s hα) := by
  intro g
  change pullOp _ (liftCLM (dualSim (phiCLE hρ s hα)) g) = pullOp _ (liftCLM (psiCLE hρ s hα) g)
  rw [liftCLM_dualSim, liftCLM_psiCLE]

lemma isSimLift_sgn (σ : Sgn) : IsSimLift (liftSysL6 hρ s hα) (sgnB σ) (simE hρ s hα σ) := by
  cases σ
  · exact isSimLift_plus hρ s hα
  · exact isSimLift_minus hρ s hα

lemma isSimLift_bool (b : Bool) :
    IsSimLift (liftSysL6 hρ s hα) b (simE hρ s hα (sgnOf b)) := by
  have h := isSimLift_sgn hρ s hα (sgnOf b)
  rwa [sgnB_sgnOf] at h

/-- **The lifts of `liftSysL6` are L6's lifts** (both signs), restricted to `𝒜_s`. -/
theorem liftSysL6_L (σ : Sgn) (f u : Asg Ω → ℂ) :
    (liftSysL6 hρ s hα).L (sgnB σ) (res s f) (res s u) = res s (lift ρ α s σ f u) := by
  rw [isSimLift_sgn hρ s hα σ, pullOp_apply, ← toE_eq]
  change ofW (piW ρ s) (liftCLM (simE hρ s hα σ) (fun a : AsgS Ω s => f a.1) (toE ρ s u)) = _
  rw [liftCLM_simE, toE_eq, ofW_toW (piW_pos hρ s)]

theorem liftSysL6_plus (f u : Asg Ω → ℂ) :
    (liftSysL6 hρ s hα).L true (res s f) (res s u) = res s (liftP α f u) :=
  liftSysL6_L hρ s hα .plus f u

theorem liftSysL6_minus (f u : Asg Ω → ℂ) :
    (liftSysL6 hρ s hα).L false (res s f) (res s u) = res s (liftM ρ α s f u) :=
  liftSysL6_L hρ s hα .minus f u

/-- **The summand of (eq:trial)** in L8's form: for a symbol `Y` equal to the real `k` on `𝒜_s`,
`‖(Ỹ^σ − Y)u‖²_{ℋ_s} = nsq w (Λ.err σ k (u|_{𝒜_s}))`. -/
theorem nsq_err_eq (σ : Sgn) (Y : Asg Ω → ℂ) (k : AsgS Ω s → ℝ)
    (hk : ∀ a : AsgS Ω s, Y a.1 = (k a : ℂ)) (u : Asg Ω → ℂ) :
    nsq (piW ρ s) ((liftSysL6 hρ s hα).err (sgnB σ) k (res s u)) =
      nrm2 ρ s (fun a => lift ρ α s σ Y u a - mulF Y u a) := by
  rw [nrm2_eq hρ]
  congr 1
  have hY : cx k = res s Y := funext fun a => (hk a).symm
  funext a
  simp only [LiftSys.err, LiftSys.Lr, LinearMap.sub_apply, dgL_apply, hY, liftSysL6_L, res,
    Pi.sub_apply, dg_apply, mulF, hk]

/-! ### `Trial` in the weighted language -/

variable {V St Pr : Type*} [DecidableEq V]

/-- The angle symbol `Y^D_p` of a §6 system on `𝒜_s` (real-valued). -/
def angS (A : Sys Ω V St Pr) (s : ℕ) (st : St) (p : Pr) (D : Finset V) : AsgS Ω s → ℝ :=
  fun a => A.Ang st p (D ∪ U A.Dw a.1)

/-- **L6's (eq:trial) in L8's weighted language.** -/
theorem trial_w (A : Sys Ω V St Pr) (hρA : ∀ j ω, 0 < A.ρ j ω) {S Vb β : ℝ}
    (hT : A.Trial α S s Vb β) (σ : Sgn) (st : St) (D : Finset V) (hAdm : A.Adm st D)
    (hC : A.Cst D (Vb + 100 * S)) (x : AsgS Ω s → ℂ) :
    ∑ p ∈ A.tree st, A.P st p *
        nsq (piW A.ρ s) ((liftSysL6 hρA s hα).err (sgnB σ) (angS A s st p D) x)
      ≤ β ^ 2 * nsq (piW A.ρ s) x := by
  have h := hT σ st D hAdm hC (extZ s x)
  rw [nrm2_eq hρA, res_extZ] at h
  refine le_of_eq_of_le (sum_congr rfl fun p _ => ?_) h
  rw [← res_extZ s x, nsq_err_eq hρA s hα σ (A.Y st p D) (angS A s st p D) (fun _ => rfl)]
  rw [res_extZ]

end CriticalCounting.Walks.Prop31.Glue
