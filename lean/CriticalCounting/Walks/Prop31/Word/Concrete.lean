import CriticalCounting.Walks.Prop31.Word.Nodes
import CriticalCounting.Walks.Prop31.Word.WordProb

/-!
# Walks Prop 3.1, lane L13: the concrete raw-word data of one outer prefix and word type

Blueprint B4.2.8 ("Probability space for B4.2.9–B4.2.11", Rep-3, Rep-4) on the concrete system:
for a fixed outer prefix `p`, prior `D`, word start dart `σ₀` and input `u`, every raw slot word
`χ : Word d ℓ` defines at each departure `t`

* `DvC = toE (d̃_t u)` and `evC i = toE (d̃_{t,i} u)` (the lifted log-vacancy changes at the word
  node and its candidate children, mapped into `EuclideanSpace` by L6's isometry `toE`);
* `μC = M_t` (`Mnode`), `βC = b'_t` (a node functional `bp` of the context: the paper's
  `b'_t = √(S'_t)` of Lemma 7.1 — any functional of the node satisfying the row hypotheses);
* the ordinary flag `oC` (Rep-4: not exceptional (a)/(b)/(c) **and** the cutoff (d) of the
  prefix list through `t` not fired, so that every node of a run is in range);
* `TbC`, the first (b)-time (after it all departure terms vanish).

## Main statements
* `sum_depV_eq`: `Σ_{t<ℓ} depV = toE (Λ̃ u)` — (eq:tel) in the vector form used by `Runs`.
* `tele_C`: `d_{t,j_t} = d_{t+1}`; `hTb_C`: departures after the first (b)-time are exceptional with
  zero term.
* `meas_*`: all data are `ℱ_t`-measurable on L11's `wordFilt`.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset

namespace CriticalCounting.Walks.Prop31.Word

open CriticalCounting CriticalCounting.Walks.HardCore CriticalCounting.Walks.Prop31.Lift
  CriticalCounting.Walks.Prop31.Scale CriticalCounting.Walks.Prop31.Predict

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : ι → Type*}
  [∀ j, DecidableEq (Ω j)] [∀ j, Fintype (Ω j)]

variable (V d Ω) in
/-- The context of one outer prefix and one word type (B4 §4): lift data, prior, start dart,
calibration and stopping parameters, and the row functional `bp` (= `b'`; it takes the target
`v = v_p` first, then the residual map and the dart of the node). -/
structure Ctx where
  ρw : ∀ j, Ω j → ℝ
  α : ℝ
  s : ℕ
  sg : Sgn
  Dw : ∀ j, Ω j → Finset V
  u : Lift.Asg Ω → ℂ
  st : HState V d
  p : Pref d
  D : Finset V
  σ₀ : Dart V d
  κ₀ : ℝ
  b : ℝ
  R₀ : ℕ
  τ₀ : ℝ
  Sst : Finset V
  Scut : ℝ
  bp : V → (Lift.Asg Ω → Finset V) → Option (Dart V d) → ℝ

namespace Ctx

variable (c : Ctx V d Ω) (P : PortNumbering G d) {ℓ : ℕ}

/-- The target `v = v_p`. -/
abbrev vT : V := pEnd P c.st c.p

/-- Residual map of word node `t`. -/
abbrev Wf (χ : Word d ℓ) (t : ℕ) : Lift.Asg Ω → Finset V := wResF P c.st c.p c.D c.Dw c.σ₀ χ t

/-- `ω`-independent residual of word node `t`. -/
abbrev Rt (χ : Word d ℓ) (t : ℕ) : Finset V := wRes P c.st c.p c.D ∅ c.σ₀ χ t

/-- Lifted vectors of the parent: `toE (d̃_t u)`. -/
def DvC (χ : Word d ℓ) (t : ℕ) : EuclideanSpace ℂ (AsgS Ω c.s) :=
  toE c.ρw c.s (lift c.ρw c.α c.s c.sg (nodeD G d (c.vT P) (c.Wf P χ t) (wPiv P c.σ₀ χ t)) c.u)

/-- Lifted vectors of the candidate children: `toE (d̃_{t,i} u)`. -/
def evC (χ : Word d ℓ) (t : ℕ) (i : Fin d) : EuclideanSpace ℂ (AsgS Ω c.s) :=
  toE c.ρw c.s (lift c.ρw c.α c.s c.sg
    (nodeD G d (c.vT P) (fun a => chRes P (c.Wf P χ t a) (wDart P c.σ₀ χ t) i)
      (slotNbO P (wDart P c.σ₀ χ t) i)) c.u)

/-- `M_t`. -/
def μC (χ : Word d ℓ) (t : ℕ) : ℝ :=
  Mnode P c.ρw c.α c.s c.sg c.κ₀ c.b (c.vT P) (c.Wf P χ t) (wDart P c.σ₀ χ t) c.u

/-- `b'_t`. -/
def βC (χ : Word d ℓ) (t : ℕ) : ℝ := c.bp (c.vT P) (c.Wf P χ t) (wDart P c.σ₀ χ t)

/-- The neighbourhood list of the word prefix through `t` (predecessor and pivots `a_0..a_t`). -/
def preL (χ : Word d ℓ) (t : ℕ) (z : V) : ℝ :=
  nbO G (P.nbr c.σ₀.1 c.σ₀.2) z + ∑ i ∈ range (t + 1), nbO G (wPiv P c.σ₀ χ i) z

/-- **Ordinary** departure on the raw space (Rep-4): not exceptional and not cut off. -/
def oC (χ : Word d ℓ) (t : ℕ) : Prop :=
  t < ℓ ∧ ¬ Exc G d (c.Rt P χ t) c.R₀ c.τ₀ (wPiv P c.σ₀ χ t) (c.vT P) ∧
    AccLe G d c.Sst (c.preL P χ t) c.Scut

instance (χ : Word d ℓ) (t : ℕ) : Decidable (c.oC P χ t) := Classical.dec _

/-- The first (b)-time. -/
def TbC (χ : Word d ℓ) : ℕ := by
  classical exact hitTime ℓ (fun t => stopB (c.Rt P χ t) (c.vT P))

/-! ### Identities -/

lemma filter_lt_eq_Iio (k : Fin d) : univ.filter (fun i : Fin d => i < k) = Iio k := by
  ext i; simp

lemma toE_sum {κ : Type*} (T : Finset κ) (f : κ → Lift.Asg Ω → ℂ) :
    toE c.ρw c.s (∑ k ∈ T, f k) = ∑ k ∈ T, toE c.ρw c.s (f k) := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    have := toE_sub (ρ := c.ρw) (s := c.s) (0 : Lift.Asg Ω → ℂ) 0
    simpa using this
  | insert k T hk ih => rw [sum_insert hk, sum_insert hk, toE_add, ih]

lemma depV_eq (χ : Word d ℓ) (t : ℕ) (k : Fin d) :
    c.DvC P χ t + ∑ i ∈ Iio k, c.evC P χ t i =
      toE c.ρw c.s (lift c.ρw c.α c.s c.sg (depF P c.st c.p c.D c.Dw c.σ₀ χ t k) c.u) := by
  rw [depF, lift_add, lift_sum, toE_add, c.toE_sum, filter_lt_eq_Iio]
  rfl

lemma slotW_eq (hd : 0 < d) (χ : Word d ℓ) (t : Fin ℓ) : slotW hd t χ = χ t := by
  simp [slotW, t.isLt]

/-- **(eq:tel) in vector form**: `Σ_{t<ℓ} depV = toE (Λ̃ u)`. -/
theorem sum_depV_eq (hd2 : 2 ≤ d) (χ : Word d ℓ) :
    ∑ t ∈ range ℓ, depV (c.DvC P χ) (c.evC P χ) (fun t => slotW (by omega) t χ) t =
      toE c.ρw c.s (lift c.ρw c.α c.s c.sg (LamF P c.st c.p c.D c.Dw c.σ₀ χ) c.u) := by
  rw [tel_lift P hd2, c.toE_sum, ← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun t _ => ?_
  rw [depV, slotW_eq, depV_eq]

/-- `d_{t,j_t} = d_{t+1}` (the chosen child is the next word node). -/
theorem tele_C (hd : 0 < d) (χ : Word d ℓ) (t : ℕ) (ht : t + 1 < ℓ) :
    c.evC P χ t (slotW hd t χ) = c.DvC P χ (t + 1) := by
  have h1 := slotNbO_wDart_succ P c.σ₀ χ ⟨t, by omega⟩
  have hs : slotW hd t χ = χ ⟨t, by omega⟩ := by simp [slotW, show t < ℓ by omega]
  simp only [evC, DvC, hs]
  congr 3
  · funext a
    exact chRes_wRes_succ P c.st c.p c.D _ c.σ₀ χ ⟨t, by omega⟩

/-- After the first (b)-time every departure is exceptional with zero term. -/
theorem hTb_C (hd : 0 < d) (χ : Word d ℓ) (t : ℕ) (h1 : c.TbC P χ ≤ t) (h2 : t < ℓ) :
    ¬ c.oC P χ t ∧ depV (c.DvC P χ) (c.evC P χ) (fun t => slotW hd t χ) t = 0 := by
  classical
  have hlt : c.TbC P χ < ℓ := lt_of_le_of_lt h1 h2
  have hb : stopB (c.Rt P χ (c.TbC P χ)) (c.vT P) := by
    have := hitTime_spec (Q := fun t => stopB (c.Rt P χ t) (c.vT P)) hlt
    unfold TbC
    convert this
  have hbt : stopB (c.Rt P χ t) (c.vT P) := stopB_mono P c.st c.p c.D c.σ₀ χ h1 _ hb
  refine ⟨fun ho => ho.2.1 (Or.inr (Or.inl hbt)), ?_⟩
  rw [depV, depV_eq, depF_eq_zero_of_stopB P c.st c.p c.D c.Dw c.σ₀ χ t _ hbt, lift_zero]
  simpa using toE_sub (ρ := c.ρw) (s := c.s) (0 : Lift.Asg Ω → ℂ) 0

/-! ### Measurability on the raw word space -/

section Meas

variable (hd : 0 < d)

lemma meas_node {β : Type*} (f : Option (Dart V d) → Finset V → β) (t : ℕ) :
    (wordFilt d ℓ hd).Meas t (fun χ => f (wDart P c.σ₀ χ t) (emit P c.σ₀ χ t)) := by
  intro ω ω' h
  by_cases ht : t ≤ ℓ
  · simp only
    rw [wDart_congr P c.σ₀ ht h, emit_congr P c.σ₀ ht h]
  · have : ω = ω' := funext fun i => h i (by omega)
    rw [this]

lemma meas_wPiv {i t : ℕ} (hit : i ≤ t) :
    (wordFilt d ℓ hd).Meas t (fun χ => wPiv P c.σ₀ χ i) :=
  (c.meas_node P hd (fun β _ => β.map Prod.fst) i).mono hit

lemma meas_DvC (t : ℕ) : (wordFilt d ℓ hd).Meas t (fun χ => c.DvC P χ t) :=
  c.meas_node P hd (fun β E => toE c.ρw c.s (lift c.ρw c.α c.s c.sg
    (nodeD G d (c.vT P) (fun a => (pSet P c.st c.p \ (c.D ∪ Lift.Asg.U c.Dw a)) \ E)
      (β.map Prod.fst)) c.u)) t

lemma meas_evC (t : ℕ) : (wordFilt d ℓ hd).Meas t (fun χ => c.evC P χ t) :=
  c.meas_node P hd (fun β E i => toE c.ρw c.s (lift c.ρw c.α c.s c.sg
    (nodeD G d (c.vT P) (fun a => chRes P ((pSet P c.st c.p \ (c.D ∪ Lift.Asg.U c.Dw a)) \ E) β i)
      (slotNbO P β i)) c.u)) t

lemma meas_μC (t : ℕ) : (wordFilt d ℓ hd).Meas t (fun χ => c.μC P χ t) :=
  c.meas_node P hd (fun β E => Mnode P c.ρw c.α c.s c.sg c.κ₀ c.b (c.vT P)
    (fun a => (pSet P c.st c.p \ (c.D ∪ Lift.Asg.U c.Dw a)) \ E) β c.u) t

lemma meas_βC (t : ℕ) : (wordFilt d ℓ hd).Meas t (fun χ => c.βC P χ t) :=
  c.meas_node P hd (fun β E => c.bp (c.vT P) (fun a => (pSet P c.st c.p \ (c.D ∪ Lift.Asg.U c.Dw a)) \ E) β) t

lemma meas_preL (t : ℕ) : (wordFilt d ℓ hd).Meas t (fun χ => c.preL P χ t) := by
  intro ω ω' h
  funext z
  simp only [preL]
  congr 1
  refine sum_congr rfl fun i hi => ?_
  have hit : i ≤ t := Nat.lt_succ_iff.1 (mem_range.1 hi)
  have := c.meas_wPiv P hd hit ω ω' h
  simp only at this
  rw [this]

lemma meas_oC (t : ℕ) : (wordFilt d ℓ hd).Meas t (fun χ => c.oC P χ t) := by
  intro ω ω' h
  have h1 := c.meas_node P hd (fun β E => ¬ Exc G d ((pSet P c.st c.p \ (c.D ∪ ∅)) \ E) c.R₀ c.τ₀
    (β.map Prod.fst) (c.vT P)) t ω ω' h
  have h2 := c.meas_preL P hd t ω ω' h
  simp only [oC]
  simp only at h1 h2
  rw [show c.Rt P ω t = (pSet P c.st c.p \ (c.D ∪ ∅)) \ emit P c.σ₀ ω t from rfl,
    show c.Rt P ω' t = (pSet P c.st c.p \ (c.D ∪ ∅)) \ emit P c.σ₀ ω' t from rfl]
  rw [show wPiv P c.σ₀ ω t = (wDart P c.σ₀ ω t).map Prod.fst from rfl,
    show wPiv P c.σ₀ ω' t = (wDart P c.σ₀ ω' t).map Prod.fst from rfl, h1, h2]

end Meas

end Ctx

end CriticalCounting.Walks.Prop31.Word
