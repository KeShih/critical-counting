import CriticalCounting.Walks.Prop31.WordA.NodeBd

/-!
# Walks Prop 3.1, lane L16: in-range nodes and the bounds on `M` and `d̃` (B4.0.1, B4.2.1, B4.2.5)

Paper (*Critical Ising and hard-core counting by compressing walks*, §9.2):

> Compare the angles at `a_t` in the presence of `D_p ∪ D_{<t} ∪ U` with and without the additional
> deletion of `v`. Include all candidate children with their prescribed earlier deletions. [...]
> denote the maximum of `‖W̃u‖` at the parent and its candidate children by `M_t`.

Blueprint B4.0.1 ("every node [...] has a prior of the form `D ∪ E_p ∪ D_{<t} ∪ C_{<s} ∪ (bounded
local set) [∪ {v}]`, of cost `≤ V + 100S` [...] Hence all lifted angles entering §9 are within `β`
in operator norm of the true ones"), B4.2.1 (`M_t ≤ C_M`), B4.2.5 (`‖s̃_t(j)u‖ ≤ C M_t`).

## Main statements
* `NodeIn R β c`: an `ω`-independent residual `R ⊆ S_*` without the `q_j`, whose site (the vertex of
  the dart `β`, if alive) has its predecessor outside `R`, and whose prior `S_* ∖ R` costs `≤ c`.
  `NodeIn.erase` (delete `v`), `NodeIn.child` (candidate child through slot `i`): local cost added.
* `NodeIn.inpOK`: B4.0.1 for the node's angle (`node_close'`), `NClose` (both compared angles).
* **`mnode_le`**: `M ≤ 320e⁵b²‖u‖` (B4.2.1) for a node whose parent and children are `NClose`.
* **`nodeD_le_M`**, **`childD_le_M`**: `‖d̃u‖ ≤ C_D M` for the parent and every candidate child
  (B4.2.5), `C_D = C_m · 64e⁵b²` with `C_m` from `mdiv_lift`.
* `nclose_of_nodeIn`: from `NodeIn` of a node (cost `c`) and the local costs, all four families of
  inputs of `mnode_le` (residual maps of the form `a ↦ R ∖ U(a)`).

## Deviations
None beyond `Close.lean` (prior = complement of the residual).
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset

namespace CriticalCounting.Walks.Prop31.WordA

open CriticalCounting CriticalCounting.Walks.HardCore CriticalCounting.Walks.Prop31.Lift
  CriticalCounting.Walks.Prop31.Scale CriticalCounting.Walks.Prop31.FC
  CriticalCounting.Walks.Prop31.Word

/-! ### Bounds at one node (any residual map) -/

section Bounds

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ} (P : PortNumbering G d) {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : ι → Type*}
  [∀ j, DecidableEq (Ω j)] [∀ j, Fintype (Ω j)]

variable (G d) in
/-- Both compared angles of a node (residual map `Wf`, site `y`, target `v`) are inputs within `γ`. -/
def NClose (s : ℕ) (Ψ : EuclideanSpace ℂ (AsgS Ω s) ≃L[ℂ] EuclideanSpace ℂ (AsgS Ω s)) (γ : ℝ)
    (v : V) (Wf : Asg Ω → Finset V) (y : Option V) : Prop :=
  InpOK Ψ γ (inY0 G d s Wf y) ∧ InpOK Ψ γ (inY1 G d s v Wf y)

/-- The child residual map of a node. -/
abbrev chF (Wf : Asg Ω → Finset V) (β : Option (Dart V d)) (i : Fin d) : Asg Ω → Finset V :=
  fun a => chRes P (Wf a) β i

/-- **B4.2.1: `M ≤ 320e⁵b² ‖u‖`.** -/
theorem mnode_le {ρ : ∀ j, Ω j → ℝ} (hρ : ∀ j ω, 0 < ρ j ω) (s : ℕ) {α : ℝ} (hα : 0 < α)
    (sg : Sgn) (hd : 2 ≤ d) {κ₀ b γ : ℝ} (hκ : 0 ≤ κ₀) (hκ1 : κ₀ ≤ 1) (hb : 1 ≤ b)
    (hγ : γ ≤ 1 / (8 * b)) (v : V) (Wf : Asg Ω → Finset V) (β : Option (Dart V d))
    (hpar : NClose G d s (simE hρ s hα sg) γ v Wf (β.map Prod.fst))
    (hch : ∀ i, NClose G d s (simE hρ s hα sg) γ v (chF P Wf β i) (slotNbO P β i))
    (u : Asg Ω → ℂ) :
    Mnode P ρ α s sg κ₀ b v Wf β u ≤ 320 * Real.exp 5 * b ^ 2 * nrm ρ s u := by
  have hK : 0 ≤ 320 * Real.exp 5 * b ^ 2 * nrm ρ s u := by
    have := Real.sqrt_nonneg (nrm2 ρ s u)
    unfold nrm; positivity
  refine max_le (nrm_nodeW_le hρ s hα sg hd hκ hκ1 hb hγ v Wf _ hpar.1 hpar.2 u) ?_
  refine (Finset.fold_max_le _).2 ⟨hK, fun i _ => ?_⟩
  exact nrm_nodeW_le hρ s hα sg hd hκ hκ1 hb hγ v _ _ (hch i).1 (hch i).2 u

lemma nrm_parent_le_M {ρ : ∀ j, Ω j → ℝ} (s : ℕ) {α : ℝ} (sg : Sgn) (κ₀ b : ℝ) (v : V)
    (Wf : Asg Ω → Finset V) (β : Option (Dart V d)) (u : Asg Ω → ℂ) :
    nrm ρ s (lift ρ α s sg (nodeW G d κ₀ b v Wf (β.map Prod.fst)) u) ≤
      Mnode P ρ α s sg κ₀ b v Wf β u := le_max_left _ _

lemma nrm_child_le_M {ρ : ∀ j, Ω j → ℝ} (s : ℕ) {α : ℝ} (sg : Sgn) (κ₀ b : ℝ) (v : V)
    (Wf : Asg Ω → Finset V) (β : Option (Dart V d)) (u : Asg Ω → ℂ) (i : Fin d) :
    nrm ρ s (lift ρ α s sg (nodeW G d κ₀ b v (chF P Wf β i) (slotNbO P β i)) u) ≤
      Mnode P ρ α s sg κ₀ b v Wf β u :=
  le_trans ((Finset.le_fold_max _).2 (Or.inr ⟨i, mem_univ _, le_rfl⟩)) (le_max_right _ _)

/-- **B4.2.5 at the parent: `‖d̃u‖ ≤ C_m · 64e⁵b² · M`.** -/
theorem nodeD_le_M {ρ : ∀ j, Ω j → ℝ} (hρ : ∀ j ω, 0 < ρ j ω) (s : ℕ) {α : ℝ} (hα : 0 < α)
    (sg : Sgn) (hd : 2 ≤ d) {κ₀ b γ : ℝ} (hκ : 0 ≤ κ₀) (hκ1 : κ₀ ≤ 1) (hb : 1 ≤ b)
    (hγ : γ ≤ 1 / (8 * b)) (v : V) (Wf : Asg Ω → Finset V) (β : Option (Dart V d))
    (hpar : NClose G d s (simE hρ s hα sg) γ v Wf (β.map Prod.fst)) {Cm : ℝ} (hCm : 0 ≤ Cm)
    (hm : ‖liftCLM (simE hρ s hα sg) (fun a => ((Join.mDiv (inY0 G d s Wf (β.map Prod.fst) a)
      (inY1 G d s v Wf (β.map Prod.fst) a) : ℝ) : ℂ))‖ ≤ Cm) (u : Asg Ω → ℂ) :
    ‖toE ρ s (lift ρ α s sg (nodeD G d v Wf (β.map Prod.fst)) u)‖ ≤
      Cm * (64 * Real.exp 5 * b ^ 2) * Mnode P ρ α s sg κ₀ b v Wf β u :=
  (toE_nodeD_le hρ s hα sg hd hκ hκ1 hb hγ v Wf _ hpar.1 hpar.2 hm u).trans
    (mul_le_mul_of_nonneg_left (nrm_parent_le_M P s sg κ₀ b v Wf β u) (by positivity))

/-- **B4.2.5 at a candidate child: `‖d̃_i u‖ ≤ C_m · 64e⁵b² · M`.** -/
theorem childD_le_M {ρ : ∀ j, Ω j → ℝ} (hρ : ∀ j ω, 0 < ρ j ω) (s : ℕ) {α : ℝ} (hα : 0 < α)
    (sg : Sgn) (hd : 2 ≤ d) {κ₀ b γ : ℝ} (hκ : 0 ≤ κ₀) (hκ1 : κ₀ ≤ 1) (hb : 1 ≤ b)
    (hγ : γ ≤ 1 / (8 * b)) (v : V) (Wf : Asg Ω → Finset V) (β : Option (Dart V d)) (i : Fin d)
    (hch : NClose G d s (simE hρ s hα sg) γ v (chF P Wf β i) (slotNbO P β i)) {Cm : ℝ}
    (hCm : 0 ≤ Cm)
    (hm : ‖liftCLM (simE hρ s hα sg) (fun a => ((Join.mDiv (inY0 G d s (chF P Wf β i)
      (slotNbO P β i) a) (inY1 G d s v (chF P Wf β i) (slotNbO P β i) a) : ℝ) : ℂ))‖ ≤ Cm)
    (u : Asg Ω → ℂ) :
    ‖toE ρ s (lift ρ α s sg (nodeD G d v (chF P Wf β i) (slotNbO P β i)) u)‖ ≤
      Cm * (64 * Real.exp 5 * b ^ 2) * Mnode P ρ α s sg κ₀ b v Wf β u :=
  (toE_nodeD_le hρ s hα sg hd hκ hκ1 hb hγ v _ _ hch.1 hch.2 hm u).trans
    (mul_le_mul_of_nonneg_left (nrm_child_le_M P s sg κ₀ b v Wf β u i) (by positivity))

end Bounds

/-! ### In-range nodes of the concrete system -/

section InRange

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ} (P : PortNumbering G d) (Sst : Finset V) {m : ℕ} {ℓ : Fin m → ℕ}
  (σw : Fin m → Dart V d) (qw : Fin m → V) (ρ : Anova.PW (fun j => Word d (ℓ j)))

/-- An in-range node base (B4.0.1): residual `R`, site dart `β`, prior cost `≤ c`. -/
structure NodeIn (R : Finset V) (β : Option (Dart V d)) (c : ℝ) : Prop where
  sub : R ⊆ Sst
  q : ∀ j, qw j ∉ R
  pred : ∀ b, β = some b → b.1 ∈ R → ∃ u, P.nbr b.1 b.2 = some u ∧ u ∉ R
  cost : AccLe G d Sst (indS (Sst \ R)) c

variable {P Sst qw}

lemma accLe_sdiff_le {R X : Finset V} {c c' : ℝ} (h : AccLe G d Sst (indS (Sst \ R)) c)
    (h' : AccLe G d Sst (indS X) c') : AccLe G d Sst (indS (Sst \ (R \ X))) (c + c') := by
  refine (h.add h').mono (fun z => ?_) le_rfl
  refine (indS_mono (D' := (Sst \ R) ∪ X) (fun x hx => ?_) z).trans (indS_union_le _ _ z)
  simp only [mem_sdiff, mem_union] at hx ⊢
  tauto

lemma NodeIn.mono {R : Finset V} {β : Option (Dart V d)} {c c' : ℝ}
    (h : NodeIn P Sst qw R β c) (hc : c ≤ c') : NodeIn P Sst qw R β c' :=
  ⟨h.sub, h.q, h.pred, h.cost.mono (fun _ => le_rfl) hc⟩

/-- Deleting `v` (the second recursion). -/
lemma NodeIn.erase {R : Finset V} {β : Option (Dart V d)} {c c' : ℝ}
    (h : NodeIn P Sst qw R β c) (v : V) (hv : AccLe G d Sst (indS {v}) c') :
    NodeIn P Sst qw (R.erase v) β (c + c') where
  sub := (erase_subset _ _).trans h.sub
  q j hj := h.q j (mem_of_mem_erase hj)
  pred b hb hbR := by
    obtain ⟨u, hu, huR⟩ := h.pred b hb (mem_of_mem_erase hbR)
    exact ⟨u, hu, fun h' => huR (mem_of_mem_erase h')⟩
  cost := by
    have e : R.erase v = R \ {v} := by ext; simp [and_comm]
    rw [e]; exact accLe_sdiff_le h.cost hv

/-- The candidate child through slot `i` (site `n_i`, prior `+ er(β, i)`). -/
lemma NodeIn.child {R : Finset V} {β : Dart V d} {c c' : ℝ}
    (h : NodeIn P Sst qw R (some β) c) (i : Fin d) (he : AccLe G d Sst (indS (er P β i)) c') :
    NodeIn P Sst qw (R \ er P β i) (Sample.nom P β i) (c + c') where
  sub := sdiff_subset.trans h.sub
  q j hj := h.q j (mem_sdiff.1 hj).1
  pred b hb hbR := by
    unfold Sample.nom at hb
    rcases hn : P.nbr β.1 (β.2.succAbove i) with _ | n
    · rw [hn] at hb; cases hb
    · rw [hn] at hb
      simp only [Option.map_some, Option.some.injEq] at hb
      subst hb
      have hadj : G.Adj n β.1 := ((P.adj_iff β.1 n).2 ⟨_, hn⟩).symm
      refine ⟨β.1, P.nbr_backPort ((P.adj_iff n β.1).1 hadj), fun h' => ?_⟩
      exact (mem_sdiff.1 h').2 (mem_er_self P β i)
  cost := accLe_sdiff_le h.cost he

lemma slotNbO_eq_nom (β : Dart V d) (i : Fin d) :
    slotNbO P (some β) i = (Sample.nom P β i).map Prod.fst := by
  simp only [slotNbO, slotNb, Sample.nom, Option.map_map]
  rcases P.nbr β.1 (β.2.succAbove i) with _ | n <;> rfl

/-- **B4.0.1 at an in-range node**: its angle (residual `R ∖ U(a)`) is an input within `β`. -/
theorem NodeIn.inpOK (hd : 2 ≤ d) {α S Vb β' : ℝ} {s : ℕ}
    (hT : (sysOf P Sst ℓ σw qw ρ).Trial α S s Vb β') (hα : 0 < α) (hβ : 0 ≤ β') (sg : Sgn)
    {R : Finset V} {β : Option (Dart V d)} {c : ℝ} (h : NodeIn P Sst qw R β c)
    (hc : c ≤ Vb + 100 * S) :
    InpOK (simE (rhoS_pos ρ) s hα sg) β' (fun a : AsgS (Supp ρ) s =>
      angO G d (R \ Asg.U (sysOf P Sst ℓ σw qw ρ).Dw a.1) (β.map Prod.fst)) where
  mem a := angO_mem hd _ _
  close := by
    have := node_close' P Sst σw qw ρ hT hα hβ sg (y := β.map Prod.fst) h.sub h.q
      (fun z hz hzR => by
        rcases β with _ | b
        · cases hz
        · simp only [Option.map_some, Option.some.injEq] at hz
          subst hz
          obtain ⟨u, hu, huR⟩ := h.pred b rfl hzR
          exact ⟨b.2, u, hu, huR⟩) (h.cost.mono (fun _ => le_rfl) hc)
    simpa using this

lemma erase_sdiff_eq (R X : Finset V) (v : V) : (R \ X).erase v = R.erase v \ X := by
  ext; simp [and_assoc]

lemma chRes_sdiff_eq (R X : Finset V) (β : Option (Dart V d)) (i : Fin d) :
    chRes P (R \ X) β i = (R \ erD P β i) \ X := by
  simp only [chRes]
  exact sdiff_right_comm _ _ _

/-- **Both compared angles of an in-range node** are inputs within `β` (`NClose`), given the local
cost of `{v}`. -/
theorem NodeIn.nclose (hd : 2 ≤ d) {α S Vb β' : ℝ} {s : ℕ}
    (hT : (sysOf P Sst ℓ σw qw ρ).Trial α S s Vb β') (hα : 0 < α) (hβ : 0 ≤ β') (sg : Sgn)
    {R : Finset V} {β : Option (Dart V d)} {c cv : ℝ} (h : NodeIn P Sst qw R β c) (v : V)
    (hv : AccLe G d Sst (indS {v}) cv) (hcv : 0 ≤ cv) (hc : c + cv ≤ Vb + 100 * S) :
    NClose G d s (simE (rhoS_pos ρ) s hα sg) β' v
      (fun a => R \ Asg.U (sysOf P Sst ℓ σw qw ρ).Dw a) (β.map Prod.fst) := by
  refine ⟨h.inpOK σw ρ hd hT hα hβ sg (by linarith), ?_⟩
  have h1 := (h.erase v hv).inpOK σw ρ hd hT hα hβ sg hc
  have e : inY1 G d s v (fun a => R \ Asg.U (sysOf P Sst ℓ σw qw ρ).Dw a) (β.map Prod.fst) =
      fun a : AsgS (Supp ρ) s =>
        angO G d (R.erase v \ Asg.U (sysOf P Sst ℓ σw qw ρ).Dw a.1) (β.map Prod.fst) := by
    funext a; simp only [inY1, erase_sdiff_eq]
  rw [e]; exact h1

/-- **All inputs of `mnode_le` at an in-range node** (parent and the `d` candidate children). -/
theorem NodeIn.nclose_all (hd : 2 ≤ d) {α S Vb β' : ℝ} {s : ℕ}
    (hT : (sysOf P Sst ℓ σw qw ρ).Trial α S s Vb β') (hα : 0 < α) (hβ : 0 ≤ β') (sg : Sgn)
    {R : Finset V} {β : Option (Dart V d)} {c cv ce : ℝ} (h : NodeIn P Sst qw R β c) (v : V)
    (hv : AccLe G d Sst (indS {v}) cv) (hcv : 0 ≤ cv)
    (he : ∀ b, β = some b → ∀ i, AccLe G d Sst (indS (er P b i)) ce) (hce : 0 ≤ ce)
    (hc : c + ce + cv ≤ Vb + 100 * S) :
    NClose G d s (simE (rhoS_pos ρ) s hα sg) β' v
        (fun a => R \ Asg.U (sysOf P Sst ℓ σw qw ρ).Dw a) (β.map Prod.fst) ∧
      ∀ i, NClose G d s (simE (rhoS_pos ρ) s hα sg) β' v
        (chF P (fun a => R \ Asg.U (sysOf P Sst ℓ σw qw ρ).Dw a) β i) (slotNbO P β i) := by
  refine ⟨h.nclose σw ρ hd hT hα hβ sg v hv hcv (by linarith), fun i => ?_⟩
  rcases β with _ | b
  · -- no site: every angle is `0`
    have e : ∀ (W : Asg (Supp ρ) → Finset V), NClose G d s (simE (rhoS_pos ρ) s hα sg) β' v W
        (slotNbO P none i) := fun W => by
      refine ⟨⟨fun a => angO_mem hd _ _, ?_⟩, ⟨fun a => angO_mem hd _ _, ?_⟩⟩ <;>
      · simp only [inY0, inY1, slotNbO, angO, Complex.ofReal_zero]
        exact close_const _ 0 hβ
    exact e _
  · have hch := h.child i (he b rfl i)
    have e : chF P (fun a => R \ Asg.U (sysOf P Sst ℓ σw qw ρ).Dw a) (some b) i =
        fun a => (R \ er P b i) \ Asg.U (sysOf P Sst ℓ σw qw ρ).Dw a := by
      funext a; rw [chF, chRes_sdiff_eq]; rfl
    rw [e, slotNbO_eq_nom]
    exact hch.nclose σw ρ hd hT hα hβ sg v hv hcv (by linarith)

end InRange

end CriticalCounting.Walks.Prop31.WordA
