import CritFPTAS.sngenFinal

/-!
# Probe 3, track GEOM (Lean leg), part 1: ADL engine extensions

**SC-GEOMETRY port (obligation `scgeom`, 2026-12-23).** Verbatim port of the probe-3 module
`Probe3GEOMEngine.lean` (sha256 `ed6ed36bb8c67c49d7ac82c12fd0b9608a0979aeca61bbf91645a7f6a58d8980`, GEOM-lean.md §1), proofs unchanged; namespace
`CritFPTAS.Probe3GEOM` → `CritFPTAS.SCGen` (GEOM-VERDICT §6.1 G-4: the engine goes to the root ADL
namespace `SCGen`, the per-shape and class theorems to `SCGeom`), imports renamed. Design log:
`formalization/reports/SCGEOM-design.md`. The original probe report references below are kept.

Report: `reports/simplify/probe3/GEOM-lean.md`.  Outside the root (imported by nothing in
`CritFPTAS.lean`).  Engine: the root ADL `CritFPTAS.SCGen` (`Diagram`, `massOn`, `pin`, `FwdBd`,
`adl_tree`, `adl_schur`, `adl_l2_le`, `massOn_eq_sum_pin`, `adl_count`), imported through
`CritFPTAS.sngenFinal`.  Every statement here is unconditional (no geometric input): these are
positive-sum identities and inequalities that geometry §§3–5 use.

Contents (source lines refer to `proof/geometry.md`, sha256 prefix e4437a26):

1. **Loop node** (derivation B's repair E1; statements and proofs ported from the scratch file
   `Probe3GeomB.lean`): `massOn_loop`, `pin_massOn_loop`, `adl_component_loop`,
   `adl_component_loop_fix`.  The root ADL cycle lemmas are indexed by `Fin (m+2)` (length `≥ 2`);
   a loop (`π v = v`, `geometry.md:60` "An allowed loop is a scalar arrow into the preceding stretch
   of its own carrier") needs these.
2. **Branch split** (derivation B's repair E2, **stated but unproved there; proved here**):
   `branchMass`, `massOn_union_split`, `massOn_branch_split`:
   `mass(C ∪ B) = Σ_ℓ μ_R(ℓ)·F_R(ℓ)·G_br(ℓ)` for a closed `C ∋ R` and a set `B` whose arrows stay in
   `B ∪ {R}`.  This is the form `geometry.md:101–106` consumes ("The integral `G` over this
   branch").  `branchMass_pair`: the two-vertex branch `u → w → R` of case (c).
   `branchMass_le_relax`: a pointwise relaxation of the first contact (`geometry.md:56`) passes
   through the branch integral.
3. **Restricted measures** (`restrictAt`): the issuing pivot of a named row constrained
   (`geometry.md:60` "`f_v(i)` … with its issuing pivot constrained to `i`"); row sums and the
   commutation used by (G11).
4. **Cores** of geometry §4 (ported, with credit, from the two derivations' scratch files):
   `fiber_regroup`, `group_sum_eq`, `caseA_core` (case `t ≤ c₁A/2`), `caseC_sum` (case "`w` has a
   child"), `best_of_three`, `class1_rate`, `caseb_Again`, `cheap_pair`.
5. **(G11) algebra**: `schur_signed_rect`, `hs_le_rowsq`, `minkowski_sum`, `sum_sq_embed_le`
   (embedding by an injective partial map, `ties.md:48, 56`).
6. **Acyclicity**: `leaf_ord` (a branch whose head has no child consists of its head only, so the
   ordinary row of the branch is the head; used for the exhaustiveness of case (b)).

All proofs are sorry-free; `#print axioms` in `Probe3GEOMAudit.lean`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.SCGen

open Finset

variable {ι Λ : Type*} [Fintype ι] [DecidableEq ι] [Fintype Λ] [DecidableEq Λ]

/-! ## 1. The loop node (ported from derivation B, `Probe3GeomB.lean` §1) -/

/-- The positive mass of a loop `{v}` (`π v = v`) is `Σ_ℓ μ_v(ℓ) A_v(ℓ,ℓ)`. -/
theorem massOn_loop (D : Diagram ι Λ) (ℓ₀ : Λ) {v : ι} (hv : D.π v = v) :
    D.massOn ℓ₀ {v} = ∑ ℓ, D.μ v ℓ * D.A v ℓ ℓ := by
  unfold Diagram.massOn
  simp only [Finset.prod_singleton, hv]
  refine Finset.sum_bij' (fun ℓ _ => ℓ v) (fun l _ => Function.update (fun _ => ℓ₀) v l)
    ?_ ?_ ?_ ?_ ?_
  · intro _ _; exact mem_univ _
  · intro l _
    rw [mem_labelsOn]
    intro u hu
    have huv : u ≠ v := fun h => hu (h ▸ mem_singleton_self v)
    rw [Function.update_of_ne huv]
  · intro ℓ hℓ
    funext u
    by_cases huv : u = v
    · subst huv; simp
    · rw [Function.update_of_ne huv]
      exact ((mem_labelsOn.1 hℓ) u (by simpa using huv)).symm
  · intro l _; simp
  · intro ℓ _; rfl

/-- The pinned loop: `F(ℓR) = A_v(ℓR, ℓR)` (`geometry.md:73` "For a loop … the supremum is
bounded"). -/
theorem pin_massOn_loop (D : Diagram ι Λ) (ℓ₀ : Λ) {v : ι} (hv : D.π v = v) (ℓR : Λ) :
    (D.pin v ℓR).massOn ℓ₀ {v} = D.A v ℓR ℓR := by
  have h := massOn_loop (D.pin v ℓR) ℓ₀ (v := v) hv
  rw [h]
  simp [Diagram.pin, Pi.single_apply]

/-- **ADL-LOOP-COMPONENT** ((G10) for a loop): trees removed by `adl_tree`. -/
theorem adl_component_loop (D : Diagram ι Λ) (hD : D.Pos) (ℓ₀ : Λ) {T : Finset ι}
    (hT : D.Closed T) {v : ι} (hv : D.π v = v) (hvT : v ∈ T)
    (hper : ∀ u ∈ T, D.Periodic u → u = v) (aoff : ι → ℝ)
    (haoff : ∀ u ∈ T \ {v}, D.FwdBd u (aoff u)) :
    D.massOn ℓ₀ T ≤ (∏ u ∈ T \ {v}, aoff u) * ∑ ℓ, D.μ v ℓ * D.A v ℓ ℓ := by
  have hC : D.Closed {v} := by
    intro u hu
    rw [mem_singleton] at hu
    subst hu
    rw [hv]
    exact mem_singleton_self _
  have hCT : ({v} : Finset ι) ⊆ T := singleton_subset_iff.2 hvT
  have hper' : ∀ u ∈ T, D.Periodic u → u ∈ ({v} : Finset ι) :=
    fun u hu hp => mem_singleton.2 (hper u hu hp)
  have := adl_tree D hD ℓ₀ hT hC hCT hper' aoff haoff
  rwa [massOn_loop D ℓ₀ hv] at this

/-- Pinning keeps positivity. -/
theorem pin_pos (D : Diagram ι Λ) (hD : D.Pos) (v : ι) (ℓR : Λ) : (D.pin v ℓR).Pos := by
  refine ⟨fun u ℓ => ?_, hD.2⟩
  by_cases hu : u = v
  · subst hu
    show 0 ≤ Function.update D.μ u (Pi.single ℓR (1 : ℝ)) u ℓ
    rw [Function.update_self, Pi.single_apply]
    split_ifs <;> norm_num
  · show 0 ≤ Function.update D.μ v (Pi.single ℓR (1 : ℝ)) u ℓ
    rw [Function.update_of_ne hu]; exact hD.1 u ℓ

/-- Pinning `v` does not change the forward bound at `u ≠ v`. -/
theorem pin_fwdBd (D : Diagram ι Λ) {u v : ι} (huv : u ≠ v) (ℓR : Λ) {a : ℝ}
    (h : D.FwdBd u a) : (D.pin v ℓR).FwdBd u a := by
  intro ℓ'
  show ∑ ℓ, Function.update D.μ v (Pi.single ℓR (1 : ℝ)) u ℓ * D.A u ℓ ℓ' ≤ a
  rw [Function.update_of_ne huv]
  exact h ℓ'

/-- **ADL-LOOP-COMPONENT-FIX** (the pinned loop, used by the (G6)/(G11) row sums of a loop). -/
theorem adl_component_loop_fix (D : Diagram ι Λ) (hD : D.Pos) (ℓ₀ : Λ) {T : Finset ι}
    (hT : D.Closed T) {v : ι} (hv : D.π v = v) (hvT : v ∈ T)
    (hper : ∀ u ∈ T, D.Periodic u → u = v) (aoff : ι → ℝ)
    (haoff : ∀ u ∈ T \ {v}, D.FwdBd u (aoff u)) (ℓR : Λ) {s : ℝ}
    (hs : D.A v ℓR ℓR ≤ s) :
    (D.pin v ℓR).massOn ℓ₀ T ≤ (∏ u ∈ T \ {v}, aoff u) * s := by
  set D' := D.pin v ℓR with hD'def
  have hPos : D'.Pos := pin_pos D hD v ℓR
  have haoff' : ∀ u ∈ T \ {v}, D'.FwdBd u (aoff u) := by
    intro u hu
    have hne : u ≠ v := fun h => (mem_sdiff.1 hu).2 (h ▸ mem_singleton_self v)
    exact pin_fwdBd D hne ℓR (haoff u hu)
  have hper' : ∀ u ∈ T, D'.Periodic u → u = v := hper
  have h1 := adl_component_loop D' hPos ℓ₀ hT (v := v) hv hvT hper' aoff haoff'
  have h2 : ∑ ℓ, D'.μ v ℓ * D'.A v ℓ ℓ = D.A v ℓR ℓR := by
    have := pin_massOn_loop D ℓ₀ hv ℓR
    rw [massOn_loop D' ℓ₀ (v := v) hv] at this
    exact this
  rw [h2] at h1
  have hprod : 0 ≤ ∏ u ∈ T \ {v}, aoff u := by
    refine prod_nonneg fun u hu => ?_
    exact le_trans (sum_nonneg fun ℓ _ => mul_nonneg (hD.1 u ℓ) (hD.2 u ℓ ℓ₀)) (haoff u hu ℓ₀)
  exact h1.trans (mul_le_mul_of_nonneg_left hs hprod)

/-- A forward bound is nonnegative (the measures and kernels are). -/
theorem fwdBd_nonneg (D : Diagram ι Λ) (hD : D.Pos) (ℓ₀ : Λ) {v : ι} {a : ℝ}
    (h : D.FwdBd v a) : 0 ≤ a :=
  le_trans (sum_nonneg fun ℓ _ => mul_nonneg (hD.1 v ℓ) (hD.2 v ℓ ℓ₀)) (h ℓ₀)

/-- Masses are nonnegative. -/
theorem massOn_nonneg (D : Diagram ι Λ) (hD : D.Pos) (ℓ₀ : Λ) (T : Finset ι) :
    0 ≤ D.massOn ℓ₀ T :=
  sum_nonneg fun _ _ => prod_nonneg fun v _ => mul_nonneg (hD.1 _ _) (hD.2 _ _ _)

/-! ## 2. The branch split (derivation B's E2, proved) -/

/-- **The branch integral** with the label of `R` held at `ℓ` (`geometry.md:101` "The integral `G`
over this branch"): `Σ_{labels on B} ∏_{v ∈ B} μ_v(λ_v) A_v(λ_v, λ_{πv})` with `λ_R = ℓ`. -/
def branchMass (D : Diagram ι Λ) (ℓ₀ : Λ) (R : ι) (B : Finset ι) (ℓ : Λ) : ℝ :=
  ∑ L ∈ Diagram.labelsOn ℓ₀ B,
    ∏ v ∈ B, D.μ v (L v) * D.A v (L v) (Function.update L R ℓ (D.π v))

theorem branchMass_nonneg (D : Diagram ι Λ) (hD : D.Pos) (ℓ₀ : Λ) (R : ι) (B : Finset ι)
    (ℓ : Λ) : 0 ≤ branchMass D ℓ₀ R B ℓ :=
  sum_nonneg fun _ _ => prod_nonneg fun _ _ => mul_nonneg (hD.1 _ _) (hD.2 _ _ _)

/-- Splitting the labels of `C ∪ B` into those of `C` and those of `B`: the factors of `B` see
`C` only through the label of `R`. -/
theorem massOn_union_split (D : Diagram ι Λ) (ℓ₀ : Λ) {C B : Finset ι} {R : ι}
    (hdisj : Disjoint C B) (hC : D.Closed C) (hR : R ∈ C)
    (hB : ∀ v ∈ B, D.π v ∈ B ∨ D.π v = R) :
    D.massOn ℓ₀ (C ∪ B) = ∑ L ∈ Diagram.labelsOn ℓ₀ C,
      (∏ v ∈ C, D.μ v (L v) * D.A v (L v) (L (D.π v))) * branchMass D ℓ₀ R B (L R) := by
  classical
  have hRB : R ∉ B := fun h => Finset.disjoint_left.1 hdisj hR h
  unfold Diagram.massOn branchMass
  simp_rw [Finset.mul_sum]
  rw [← Finset.sum_product']
  refine Finset.sum_bij'
    (fun L _ => ((fun v => if v ∈ C then L v else ℓ₀), (fun v => if v ∈ B then L v else ℓ₀)))
    (fun p _ => fun v => if v ∈ B then p.2 v else p.1 v) ?_ ?_ ?_ ?_ ?_
  · intro L _
    rw [Finset.mem_product, mem_labelsOn, mem_labelsOn]
    exact ⟨fun u hu => by simp [hu], fun u hu => by simp [hu]⟩
  · intro p hp
    rw [Finset.mem_product, mem_labelsOn, mem_labelsOn] at hp
    rw [mem_labelsOn]
    intro u hu
    have huC : u ∉ C := fun h => hu (Finset.mem_union_left _ h)
    have huB : u ∉ B := fun h => hu (Finset.mem_union_right _ h)
    simp only [huB, if_false]
    exact hp.1 u huC
  · intro L hL
    funext v
    by_cases hvB : v ∈ B
    · simp [hvB]
    · by_cases hvC : v ∈ C
      · simp [hvB, hvC]
      · simp only [hvB, hvC, if_false]
        exact ((mem_labelsOn.1 hL) v (by simp [hvB, hvC])).symm
  · intro p hp
    rw [Finset.mem_product, mem_labelsOn, mem_labelsOn] at hp
    refine Prod.ext ?_ ?_
    · funext v
      by_cases hvC : v ∈ C
      · have hvB : v ∉ B := fun h => Finset.disjoint_left.1 hdisj hvC h
        simp [hvC, hvB]
      · simp only [hvC, if_false]
        exact (hp.1 v hvC).symm
    · funext v
      by_cases hvB : v ∈ B
      · simp [hvB]
      · simp only [hvB, if_false]
        exact (hp.2 v hvB).symm
  · intro L _
    rw [Finset.prod_union hdisj]
    congr 1
    · refine Finset.prod_congr rfl fun v hv => ?_
      have hπ := hC v hv
      simp [hv, hπ]
    · refine Finset.prod_congr rfl fun v hv => ?_
      have e : Function.update (fun u => if u ∈ B then L u else ℓ₀) R
          (if R ∈ C then L R else ℓ₀) (D.π v) = L (D.π v) := by
        rcases hB v hv with h | h
        · have hne : D.π v ≠ R := fun e => hRB (e ▸ h)
          rw [Function.update_of_ne hne, if_pos h]
        · rw [h, Function.update_self, if_pos hR]
      simp only [hv, if_true]
      rw [e]

/-- **E2: the branch split** (`geometry.md:101–106`).  For `C` closed with `R ∈ C`, `B` disjoint
from `C` with every arrow of `B` ending in `B ∪ {R}`:
`mass(C ∪ B) = Σ_ℓ μ_R(ℓ) · F_R(ℓ) · G_br(ℓ)`, where `F_R(ℓ) = (pin R ℓ).massOn C` is the cycle
integral with `λ_R = ℓ` and `G_br = branchMass`. -/
theorem massOn_branch_split (D : Diagram ι Λ) (ℓ₀ : Λ) {C B : Finset ι} {R : ι}
    (hdisj : Disjoint C B) (hC : D.Closed C) (hR : R ∈ C)
    (hB : ∀ v ∈ B, D.π v ∈ B ∨ D.π v = R) :
    D.massOn ℓ₀ (C ∪ B) =
      ∑ ℓ, D.μ R ℓ * (D.pin R ℓ).massOn ℓ₀ C * branchMass D ℓ₀ R B ℓ := by
  rw [massOn_union_split D ℓ₀ hdisj hC hR hB]
  set G := branchMass D ℓ₀ R B with hGdef
  let D'' : Diagram ι Λ := { D with μ := Function.update D.μ R (fun ℓ => D.μ R ℓ * G ℓ) }
  have hμ'' : ∀ v, v ≠ R → D''.μ v = D.μ v := fun v hv => Function.update_of_ne hv _ _
  have h1 : ∑ L ∈ Diagram.labelsOn ℓ₀ C,
      (∏ v ∈ C, D.μ v (L v) * D.A v (L v) (L (D.π v))) * G (L R) = D''.massOn ℓ₀ C := by
    unfold Diagram.massOn
    refine sum_congr rfl fun L _ => ?_
    rw [← mul_prod_erase C _ hR, ← mul_prod_erase C _ hR]
    have e : ∏ v ∈ C.erase R, D''.μ v (L v) * D''.A v (L v) (L (D''.π v)) =
        ∏ v ∈ C.erase R, D.μ v (L v) * D.A v (L v) (L (D.π v)) :=
      prod_congr rfl fun v hv => by rw [hμ'' v (ne_of_mem_erase hv)]
    rw [e]
    have e2 : D''.μ R (L R) = D.μ R (L R) * G (L R) := by
      show Function.update D.μ R (fun ℓ => D.μ R ℓ * G ℓ) R (L R) = _
      rw [Function.update_self]
    rw [e2]
    show _ = D.μ R (L R) * G (L R) * D.A R (L R) (L (D.π R)) * _
    ring
  have h2 := massOn_eq_sum_pin D'' ℓ₀ hR
  have h3 : ∀ ℓ, D''.pin R ℓ = D.pin R ℓ := by
    intro ℓ
    simp only [Diagram.pin, D'', Function.update_idem]
  rw [h1, h2]
  refine sum_congr rfl fun ℓ _ => ?_
  rw [h3]
  have e2 : D''.μ R ℓ = D.μ R ℓ * G ℓ := by
    show Function.update D.μ R (fun ℓ => D.μ R ℓ * G ℓ) R ℓ = _
    rw [Function.update_self]
  rw [e2]; ring

/-- Sums over labelings of a two-element set are double sums. -/
theorem sum_labelsOn_pair (ℓ₀ : Λ) {u w : ι} (huw : u ≠ w) (h : Λ → Λ → ℝ) :
    ∑ L ∈ Diagram.labelsOn ℓ₀ {u, w}, h (L u) (L w) = ∑ x, ∑ y, h x y := by
  rw [← Fintype.sum_prod_type']
  refine Finset.sum_bij' (fun L _ => (L u, L w))
    (fun p _ => Function.update (Function.update (fun _ => ℓ₀) u p.1) w p.2) ?_ ?_ ?_ ?_ ?_
  · intro _ _; exact mem_univ _
  · intro p _
    rw [mem_labelsOn]
    intro v hv
    have hvu : v ≠ u := by rintro rfl; exact hv (by simp)
    have hvw : v ≠ w := by rintro rfl; exact hv (by simp)
    rw [Function.update_of_ne hvw, Function.update_of_ne hvu]
  · intro L hL
    funext v
    by_cases hvw : v = w
    · subst hvw; simp
    · rw [Function.update_of_ne hvw]
      by_cases hvu : v = u
      · subst hvu; simp
      · rw [Function.update_of_ne hvu]
        exact ((mem_labelsOn.1 hL) v (by simp [hvu, hvw])).symm
  · intro p _
    simp [Function.update_of_ne huw]
  · intro _ _; rfl

/-- **The two-vertex branch** `u → w → R` (case (c) of `geometry.md:106`):
`G_br(ℓ) = Σ_{x,y} μ_u(x) A_u(x,y) μ_w(y) A_w(y,ℓ)`. -/
theorem branchMass_pair (D : Diagram ι Λ) (ℓ₀ : Λ) {R u w : ι} (huw : u ≠ w) (hwR : w ≠ R)
    (hu : D.π u = w) (hw : D.π w = R) (ℓ : Λ) :
    branchMass D ℓ₀ R {u, w} ℓ =
      ∑ x, ∑ y, D.μ u x * D.A u x y * (D.μ w y * D.A w y ℓ) := by
  unfold branchMass
  have e : ∀ L : ι → Λ, (∏ v ∈ ({u, w} : Finset ι),
      D.μ v (L v) * D.A v (L v) (Function.update L R ℓ (D.π v))) =
      D.μ u (L u) * D.A u (L u) (L w) * (D.μ w (L w) * D.A w (L w) ℓ) := by
    intro L
    rw [prod_pair huw, hu, hw, Function.update_of_ne hwR, Function.update_self]
  simp_rw [e]
  exact sum_labelsOn_pair ℓ₀ huw
    (fun x y => D.μ u x * D.A u x y * (D.μ w y * D.A w y ℓ))

/-- **Relaxing the first contact** (`geometry.md:56` "After relaxing extra restrictions we may keep
just a test of the two named prefixes"; `:101` "with its first contact relaxed to the prefix
test"): if the kernel of the head `w` (with `π w = R`) is dominated by a kernel `Ã` reading only
the named prefix `pref ℓ`, then `G_br(ℓ) ≤ G̃(pref ℓ)`. -/
theorem branchMass_le_relax {P : Type*} (D : Diagram ι Λ) (hD : D.Pos) (ℓ₀ : Λ) {R w : ι}
    {B : Finset ι} (hRB : R ∉ B) (hw : w ∈ B) (hπw : D.π w = R)
    (hB : ∀ v ∈ B, v ≠ w → D.π v ≠ R) (pref : Λ → P) (Ã : Λ → P → ℝ)
    (hÃ : ∀ x ℓ, D.A w x ℓ ≤ Ã x (pref ℓ)) (ℓ : Λ) :
    branchMass D ℓ₀ R B ℓ ≤
      ∑ L ∈ Diagram.labelsOn ℓ₀ B, ∏ v ∈ B,
        D.μ v (L v) * (if v = w then Ã (L w) (pref ℓ) else D.A v (L v) (L (D.π v))) := by
  unfold branchMass
  refine sum_le_sum fun L _ => prod_le_prod₀ (fun v _ => mul_nonneg (hD.1 _ _) (hD.2 _ _ _))
    fun v hv => ?_
  by_cases hvw : v = w
  · subst hvw
    rw [if_pos rfl, hπw, Function.update_self]
    exact mul_le_mul_of_nonneg_left (hÃ _ _) (hD.1 _ _)
  · rw [if_neg hvw, Function.update_of_ne (hB v hv hvw)]

/-! ## 3. Restricted label measures -/

/-- The diagram with the label measure of `v` multiplied by `χ`. -/
def restrictAt (D : Diagram ι Λ) (v : ι) (χ : Λ → ℝ) : Diagram ι Λ :=
  { D with μ := Function.update D.μ v (fun ℓ => χ ℓ * D.μ v ℓ) }

theorem restrictAt_pos (D : Diagram ι Λ) (hD : D.Pos) (v : ι) {χ : Λ → ℝ}
    (hχ : ∀ ℓ, 0 ≤ χ ℓ) : (restrictAt D v χ).Pos := by
  refine ⟨fun u ℓ => ?_, hD.2⟩
  by_cases hu : u = v
  · subst hu
    show 0 ≤ Function.update D.μ u (fun ℓ => χ ℓ * D.μ u ℓ) u ℓ
    rw [Function.update_self]; exact mul_nonneg (hχ ℓ) (hD.1 u ℓ)
  · show 0 ≤ Function.update D.μ v (fun ℓ => χ ℓ * D.μ v ℓ) u ℓ
    rw [Function.update_of_ne hu]; exact hD.1 u ℓ

theorem pin_restrictAt_self (D : Diagram ι Λ) (v : ι) (χ : Λ → ℝ) (ℓ : Λ) :
    (restrictAt D v χ).pin v ℓ = D.pin v ℓ := by
  simp only [Diagram.pin, restrictAt, Function.update_idem]

/-- `mass(restrict_v χ) = Σ_ℓ χ(ℓ) μ_v(ℓ) F_v(ℓ)`. -/
theorem massOn_restrictAt (D : Diagram ι Λ) (ℓ₀ : Λ) {T : Finset ι} {v : ι} (hv : v ∈ T)
    (χ : Λ → ℝ) :
    (restrictAt D v χ).massOn ℓ₀ T = ∑ ℓ, χ ℓ * D.μ v ℓ * (D.pin v ℓ).massOn ℓ₀ T := by
  rw [massOn_eq_sum_pin (restrictAt D v χ) ℓ₀ hv]
  refine sum_congr rfl fun ℓ _ => ?_
  rw [pin_restrictAt_self]
  show Function.update D.μ v (fun ℓ => χ ℓ * D.μ v ℓ) v ℓ * _ = _
  rw [Function.update_self]

theorem restrictAt_comm (D : Diagram ι Λ) {u v : ι} (huv : u ≠ v) (χ ψ : Λ → ℝ) :
    restrictAt (restrictAt D u χ) v ψ = restrictAt (restrictAt D v ψ) u χ := by
  simp only [restrictAt]
  congr 1
  funext x
  by_cases hxu : x = u
  · subst hxu
    rw [Function.update_of_ne huv, Function.update_self, Function.update_self,
      Function.update_of_ne huv]
  · by_cases hxv : x = v
    · subst hxv
      rw [Function.update_self, Function.update_of_ne (Ne.symm huv), Function.update_of_ne
        (Ne.symm huv), Function.update_self]
    · rw [Function.update_of_ne hxv, Function.update_of_ne hxu, Function.update_of_ne hxu,
        Function.update_of_ne hxv]

theorem restrictAt_mu_ne (D : Diagram ι Λ) {u v : ι} (huv : u ≠ v) (χ : Λ → ℝ) :
    (restrictAt D v χ).μ u = D.μ u := Function.update_of_ne huv _ _

/-- A partition of unity in the restricted coordinate sums back to the full mass. -/
theorem sum_massOn_restrictAt (D : Diagram ι Λ) (ℓ₀ : Λ) {T : Finset ι} {v : ι} (hv : v ∈ T)
    {κ : Type*} [Fintype κ] (χ : κ → Λ → ℝ) (hχ : ∀ ℓ, ∑ q, χ q ℓ = 1) :
    ∑ q, (restrictAt D v (χ q)).massOn ℓ₀ T = D.massOn ℓ₀ T := by
  simp_rw [massOn_restrictAt D ℓ₀ hv]
  rw [Finset.sum_comm, massOn_eq_sum_pin D ℓ₀ hv]
  refine sum_congr rfl fun ℓ _ => ?_
  rw [← Finset.sum_mul, ← Finset.sum_mul, hχ ℓ, one_mul]

/-- The indicator of the issuing pivot. -/
def pivInd {I : Type*} [DecidableEq I] (piv : Λ → I) (p : I) : Λ → ℝ :=
  fun ℓ => if piv ℓ = p then 1 else 0

theorem pivInd_nonneg {I : Type*} [DecidableEq I] (piv : Λ → I) (p : I) (ℓ : Λ) :
    0 ≤ pivInd piv p ℓ := by unfold pivInd; split_ifs <;> norm_num

theorem sum_pivInd {I : Type*} [Fintype I] [DecidableEq I] (piv : Λ → I) (ℓ : Λ) :
    ∑ p, pivInd piv p ℓ = 1 := by
  unfold pivInd
  rw [Finset.sum_ite_eq]; simp

/-! ## 4. Cores of geometry §4 -/

/-- Regrouping a label sum whose branch factor reads only the named prefix (derivation B). -/
theorem fiber_regroup {P : Type*} [Fintype P] [DecidableEq P] (h : Λ → ℝ) (pref : Λ → P)
    (G : P → ℝ) :
    ∑ ℓ, h ℓ * G (pref ℓ) = ∑ π, (∑ ℓ ∈ univ.filter (fun ℓ => pref ℓ = π), h ℓ) * G π := by
  rw [← sum_fiberwise univ pref (fun ℓ => h ℓ * G (pref ℓ))]
  refine sum_congr rfl fun π _ => ?_
  rw [sum_mul]
  refine sum_congr rfl fun ℓ hℓ => ?_
  rw [(mem_filter.1 hℓ).2]

/-- (G8) as an identity (derivation A): the group integrals at a pivot sum to `f(i)`. -/
theorem group_sum_eq {P I : Type*} [Fintype P] [DecidableEq P] [DecidableEq I]
    (h : Λ → ℝ) (pf : Λ → P) (piv : P → I) (i : I) :
    ∑ p ∈ univ.filter (fun p => piv p = i), ∑ l ∈ univ.filter (fun l => pf l = p), h l =
      ∑ l ∈ univ.filter (fun l => piv (pf l) = i), h l := by
  rw [sum_filter, sum_filter]
  have e1 : ∀ p : P, (if piv p = i then ∑ l ∈ univ.filter (fun l => pf l = p), h l else 0) =
      ∑ l ∈ univ.filter (fun l => pf l = p), (if piv (pf l) = i then h l else 0) := by
    intro p
    by_cases hp : piv p = i
    · rw [if_pos hp]
      refine sum_congr rfl fun l hl => ?_
      rw [(mem_filter.1 hl).2, if_pos hp]
    · rw [if_neg hp]
      refine (sum_eq_zero fun l hl => ?_).symm
      rw [(mem_filter.1 hl).2, if_neg hp]
  rw [sum_congr rfl fun p _ => e1 p]
  exact sum_fiberwise univ pf (fun l => if piv (pf l) = i then h l else 0)

/-- **Case `t ≤ c₁A/2` core** (derivation B's `caseA_core`; `geometry.md:106` "combine (G8) and
(G7) with the `L²` estimate for `G`"): with prefix measure `ν = d^{−t}`,
`Σ_π Φ(π)G(π) ≤ √(ν⁻¹ Σ_i f(i)²) · √(‖G‖_∞ ‖G‖_{L¹(ν)})`, `f(i) = Σ_{piv π = i} Φ(π)`. -/
theorem caseA_core {P κ : Type*} [Fintype P] [DecidableEq P] [Fintype κ] [DecidableEq κ]
    (Φ G : P → ℝ) (piv : P → κ) (hΦ : ∀ π, 0 ≤ Φ π) (hG : ∀ π, 0 ≤ G π)
    {ν SG : ℝ} (hν : 0 < ν) (hSG : ∀ π, G π ≤ SG) :
    ∑ π, Φ π * G π ≤
      Real.sqrt (ν⁻¹ * ∑ i, (∑ π ∈ univ.filter (fun π => piv π = i), Φ π) ^ 2) *
        Real.sqrt (SG * ∑ π, ν * G π) := by
  have hcs : (∑ π, Φ π * G π) ^ 2 ≤ (∑ π, ν⁻¹ * Φ π ^ 2) * (∑ π, ν * G π ^ 2) := by
    have e : ∑ π, Φ π * G π =
        ∑ π, (Real.sqrt ν⁻¹ * Φ π) * (Real.sqrt ν * G π) := by
      refine sum_congr rfl fun π _ => ?_
      have : Real.sqrt ν⁻¹ * Real.sqrt ν = 1 := by
        rw [← Real.sqrt_mul (inv_nonneg.2 hν.le), inv_mul_cancel₀ hν.ne', Real.sqrt_one]
      calc Φ π * G π = (Real.sqrt ν⁻¹ * Real.sqrt ν) * (Φ π * G π) := by rw [this, one_mul]
        _ = _ := by ring
    rw [e]
    have h := sum_mul_sq_le_sq_mul_sq univ (fun π => Real.sqrt ν⁻¹ * Φ π)
      (fun π => Real.sqrt ν * G π)
    have e1 : ∑ π, (Real.sqrt ν⁻¹ * Φ π) ^ 2 = ∑ π, ν⁻¹ * Φ π ^ 2 := by
      refine sum_congr rfl fun π _ => ?_
      rw [mul_pow, Real.sq_sqrt (inv_nonneg.2 hν.le)]
    have e2 : ∑ π, (Real.sqrt ν * G π) ^ 2 = ∑ π, ν * G π ^ 2 := by
      refine sum_congr rfl fun π _ => ?_
      rw [mul_pow, Real.sq_sqrt hν.le]
    rw [e1, e2] at h
    exact h
  have hfib : ∑ π, Φ π ^ 2 ≤ ∑ i, (∑ π ∈ univ.filter (fun π => piv π = i), Φ π) ^ 2 := by
    rw [← sum_fiberwise univ piv (fun π => Φ π ^ 2)]
    refine sum_le_sum fun i _ => ?_
    exact sum_sq_le_sq_sum_of_nonneg fun π _ => hΦ π
  have h1 : ∑ π, ν⁻¹ * Φ π ^ 2 ≤
      ν⁻¹ * ∑ i, (∑ π ∈ univ.filter (fun π => piv π = i), Φ π) ^ 2 := by
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left hfib (inv_nonneg.2 hν.le)
  have h2 : ∑ π, ν * G π ^ 2 ≤ SG * ∑ π, ν * G π :=
    adl_l2_le (fun _ => ν) G (fun _ => hν.le) hG hSG
  have hA0 : 0 ≤ ∑ π, ν⁻¹ * Φ π ^ 2 :=
    sum_nonneg fun π _ => mul_nonneg (inv_nonneg.2 hν.le) (sq_nonneg _)
  have hB0 : 0 ≤ ∑ π, ν * G π ^ 2 := sum_nonneg fun π _ => mul_nonneg hν.le (sq_nonneg _)
  have hsq : (∑ π, Φ π * G π) ^ 2 ≤
      (ν⁻¹ * ∑ i, (∑ π ∈ univ.filter (fun π => piv π = i), Φ π) ^ 2) *
        (SG * ∑ π, ν * G π) :=
    hcs.trans (mul_le_mul h1 h2 hB0 (le_trans hA0 h1))
  rw [← Real.sqrt_mul' _ (le_trans hB0 h2)]
  exact Real.le_sqrt_of_sq_le hsq

/-- **Case "`w` has a child" core** (`geometry.md:106` "Use the contact from that child to `w`
for (G3), summing `R` at fixed `w` with `‖F‖_∞ ≤ C^k` and the second estimate of (G4)"):
`Σ_ℓ μ_R(ℓ) F(ℓ) G_br(ℓ) ≤ P_{uw} · b_{wR} · ‖F‖_∞` for the two-vertex branch of
`branchMass_pair`. -/
theorem caseC_sum (μu μw μR F : Λ → ℝ) (Au Aw : Λ → Λ → ℝ)
    (hμu : ∀ x, 0 ≤ μu x) (hμw : ∀ x, 0 ≤ μw x) (hμR : ∀ x, 0 ≤ μR x)
    (hAu : ∀ x y, 0 ≤ Au x y) (hAw : ∀ x y, 0 ≤ Aw x y) (hF : ∀ x, 0 ≤ F x)
    {P b sF : ℝ} (hP : ∑ x, ∑ y, μu x * Au x y * μw y ≤ P)
    (hb : ∀ y, ∑ z, Aw y z * μR z ≤ b) (hsF : ∀ z, F z ≤ sF) (hb0 : 0 ≤ b) (hs0 : 0 ≤ sF) :
    ∑ ℓ, μR ℓ * F ℓ * (∑ x, ∑ y, μu x * Au x y * (μw y * Aw y ℓ)) ≤ P * (b * sF) := by
  have hG0 : ∀ ℓ, 0 ≤ ∑ x, ∑ y, μu x * Au x y * (μw y * Aw y ℓ) := fun ℓ =>
    sum_nonneg fun x _ => sum_nonneg fun y _ =>
      mul_nonneg (mul_nonneg (hμu x) (hAu x y)) (mul_nonneg (hμw y) (hAw y ℓ))
  have step1 : ∑ ℓ, μR ℓ * F ℓ * (∑ x, ∑ y, μu x * Au x y * (μw y * Aw y ℓ)) ≤
      sF * ∑ ℓ, μR ℓ * (∑ x, ∑ y, μu x * Au x y * (μw y * Aw y ℓ)) := by
    rw [mul_sum]
    refine sum_le_sum fun ℓ _ => ?_
    have := mul_le_mul_of_nonneg_left (hsF ℓ) (mul_nonneg (hμR ℓ) (hG0 ℓ))
    nlinarith
  have step2 : ∑ ℓ, μR ℓ * (∑ x, ∑ y, μu x * Au x y * (μw y * Aw y ℓ)) =
      ∑ x, ∑ y, μu x * Au x y * μw y * ∑ ℓ, Aw y ℓ * μR ℓ := by
    calc ∑ ℓ, μR ℓ * (∑ x, ∑ y, μu x * Au x y * (μw y * Aw y ℓ))
        = ∑ ℓ, ∑ x, ∑ y, μR ℓ * (μu x * Au x y * (μw y * Aw y ℓ)) := by
          simp_rw [mul_sum]
      _ = ∑ x, ∑ ℓ, ∑ y, μR ℓ * (μu x * Au x y * (μw y * Aw y ℓ)) := Finset.sum_comm
      _ = ∑ x, ∑ y, ∑ ℓ, μR ℓ * (μu x * Au x y * (μw y * Aw y ℓ)) :=
          sum_congr rfl fun x _ => Finset.sum_comm
      _ = ∑ x, ∑ y, μu x * Au x y * μw y * ∑ ℓ, Aw y ℓ * μR ℓ := by
          refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
          rw [mul_sum]
          exact sum_congr rfl fun ℓ _ => by ring
  have step3 : ∑ x, ∑ y, μu x * Au x y * μw y * ∑ ℓ, Aw y ℓ * μR ℓ ≤ P * b := by
    calc ∑ x, ∑ y, μu x * Au x y * μw y * ∑ ℓ, Aw y ℓ * μR ℓ
        ≤ ∑ x, ∑ y, μu x * Au x y * μw y * b :=
          sum_le_sum fun x _ => sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hb y)
            (mul_nonneg (mul_nonneg (hμu x) (hAu x y)) (hμw y))
      _ = (∑ x, ∑ y, μu x * Au x y * μw y) * b := by rw [sum_mul]; simp_rw [sum_mul]
      _ ≤ P * b := mul_le_mul_of_nonneg_right hP hb0
  calc _ ≤ sF * ∑ ℓ, μR ℓ * (∑ x, ∑ y, μu x * Au x y * (μw y * Aw y ℓ)) := step1
    _ ≤ sF * (P * b) := by rw [step2]; exact mul_le_mul_of_nonneg_left step3 hs0
    _ = P * (b * sF) := by ring

/-- "Taking geometric means" (derivation B): the best of three exponential bounds beats their
average rate. -/
theorem best_of_three {X P α β δ : ℝ} (hP : 0 ≤ P) (h1 : X ≤ P * Real.exp (-α))
    (h2 : X ≤ P * Real.exp (-β)) (h3 : X ≤ P * Real.exp (-δ)) :
    X ≤ P * Real.exp (-((α + β + δ) / 3)) := by
  have key : ∀ x : ℝ, (α + β + δ) / 3 ≤ x → X ≤ P * Real.exp (-x) →
      X ≤ P * Real.exp (-((α + β + δ) / 3)) := by
    intro x hx h
    exact h.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) hP)
  by_cases ha : (α + β + δ) / 3 ≤ α
  · exact key α ha h1
  · by_cases hb : (α + β + δ) / 3 ≤ β
    · exact key β hb h2
    · exact key δ (by push Not at ha hb; linarith) h3

/-- The class-1 rate (derivation B): with `κ_A ≤ γ/2`, the average of the three exponents
`γM_off`, `γB/2`, `κ_A A` is at least `(κ_A/3)(A+B+M_off)`. -/
theorem class1_rate {A B Moff γ κA : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hM : 0 ≤ Moff)
    (hk : 0 ≤ κA) (hkg : κA ≤ γ / 2) :
    κA / 3 * (A + B + Moff) ≤ (γ * Moff + γ / 2 * B + κA * A) / 3 := by
  nlinarith

/-- The case-(b) rate `κ_A = γc₁/(2S)` is dominated by each of `c₁/4`, `γc₁/2` and `γ/2`
(needs `2γ ≤ S`, `1 ≤ S`, `c₁ ≤ 1`; derivation A's `caseb_Again` arithmetic). -/
theorem kappaA_le {γ c₁ S : ℝ} (hγ : 0 < γ) (hc₁ : 0 < c₁) (hc₁1 : c₁ ≤ 1) (hS1 : 1 ≤ S)
    (hS : 2 * γ ≤ S) :
    γ * c₁ / (2 * S) ≤ c₁ / 4 ∧ γ * c₁ / (2 * S) ≤ γ * c₁ / 2 ∧ γ * c₁ / (2 * S) ≤ γ / 2 ∧
      0 ≤ γ * c₁ / (2 * S) := by
  have hSpos : 0 < S := by linarith
  refine ⟨?_, ?_, ?_, by positivity⟩
  · rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  · apply div_le_div_of_nonneg_left (by positivity) (by norm_num); linarith
  · rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith

/-- **Cheap pair** (derivation A; `geometry.md:99` "retain a pair with the sum of lengths at most
`2/l` times the total cycle length … Their lengths total at least a third"): on a cycle of
`l = n + 3 ≥ 3` vertices some adjacent pair has `m_k + m_{k+1} ≤ 2M/l`, so the others carry
at least `M/3`. -/
theorem cheap_pair {n : ℕ} (m : Fin (n + 3) → ℝ) :
    ∃ k : Fin (n + 3), m k + m (finRotate (n + 3) k) ≤ 2 * (∑ j, m j) / (n + 3) ∧
      (0 ≤ ∑ j, m j → (∑ j, m j) / 3 ≤ (∑ j, m j) - (m k + m (finRotate (n + 3) k))) := by
  have hrot : ∑ k, m (finRotate (n + 3) k) = ∑ j, m j :=
    Equiv.sum_comp (finRotate (n + 3)) m
  have hpos : (0 : ℝ) < (n : ℝ) + 3 := by positivity
  have hsum : ∑ k, (m k + m (finRotate (n + 3) k)) ≤
      ∑ _k : Fin (n + 3), 2 * (∑ j, m j) / (n + 3) := by
    rw [sum_add_distrib, hrot, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    field_simp
    ring_nf
    exact le_rfl
  obtain ⟨k, -, hk⟩ := exists_le_of_sum_le (s := (univ : Finset (Fin (n + 3))))
    univ_nonempty hsum
  refine ⟨k, hk, fun hM => ?_⟩
  have h3 : (2 : ℝ) * (∑ j, m j) / (n + 3) ≤ 2 * (∑ j, m j) / 3 := by
    apply div_le_div_of_nonneg_left (by positivity) (by norm_num)
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith
  linarith

/-! ## 5. (G11) algebra -/

/-- **Signed Schur test, rectangular** (`geometry.md:114` "Apply Schur's test"; the root
`M1Hyp.opnorm` quantifies over signed vectors, derivation B's E3): a nonnegative array with column
sums `≤ a` and row sums `≤ b` satisfies `Σ x K y ≤ √(ab)‖x‖‖y‖` for all real `x, y`. -/
theorem schur_signed_rect {I J : Type*} [Fintype I] [Fintype J] (K : I → J → ℝ)
    (hK : ∀ i j, 0 ≤ K i j) {a b : ℝ}
    (hcol : ∀ j, ∑ i, K i j ≤ a) (hrow : ∀ i, ∑ j, K i j ≤ b) (x : I → ℝ) (y : J → ℝ) :
    ∑ i, ∑ j, x i * K i j * y j ≤
      Real.sqrt (a * b) * Real.sqrt (∑ i, x i ^ 2) * Real.sqrt (∑ j, y j ^ 2) := by
  classical
  have habs : ∑ i, ∑ j, x i * K i j * y j ≤ ∑ i, ∑ j, |x i| * 1 * K i j * 1 * |y j| := by
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    calc x i * K i j * y j ≤ |x i * K i j * y j| := le_abs_self _
      _ = |x i| * 1 * K i j * 1 * |y j| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (hK i j)]; ring
  have hs := adl_schur (fun _ : I => (1 : ℝ)) (fun _ : J => (1 : ℝ)) K (fun _ => zero_le_one)
    (fun _ => zero_le_one) hK (a := a) (b := b)
    (fun j => by simpa using hcol j) (fun i => by simpa using hrow i)
    (fun i => |x i|) (fun j => |y j|) (fun _ => abs_nonneg _) (fun _ => abs_nonneg _)
  simp only [one_mul, sq_abs] at hs
  refine habs.trans ?_
  simpa using hs

/-- (G11) Hilbert–Schmidt step ("the inequality between the sum of squares in a row and its squared
sum", `geometry.md:114`). -/
theorem hs_le_rowsq {I J : Type*} [Fintype I] [Fintype J] (K : I → J → ℝ)
    (hK : ∀ i j, 0 ≤ K i j) :
    ∑ i, ∑ j, K i j ^ 2 ≤ ∑ i, (∑ j, K i j) ^ 2 :=
  sum_le_sum fun i _ => sum_sq_le_sq_sum_of_nonneg fun j _ => hK i j

/-- Minkowski in `ℓ²` for two vectors (squared form). -/
theorem sum_sq_add_le' {N : Type*} [Fintype N] (u v : N → ℝ) (r s : ℝ) (hr : 0 ≤ r)
    (hs : 0 ≤ s) (hu : ∑ i, u i ^ 2 ≤ r ^ 2) (hv : ∑ i, v i ^ 2 ≤ s ^ 2) :
    ∑ i, (u i + v i) ^ 2 ≤ (r + s) ^ 2 := by
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ u v
  have hsu : Real.sqrt (∑ i, u i ^ 2) ≤ r := by
    calc Real.sqrt (∑ i, u i ^ 2) ≤ Real.sqrt (r ^ 2) := Real.sqrt_le_sqrt hu
      _ = r := Real.sqrt_sq hr
  have hsv : Real.sqrt (∑ i, v i ^ 2) ≤ s := by
    calc Real.sqrt (∑ i, v i ^ 2) ≤ Real.sqrt (s ^ 2) := Real.sqrt_le_sqrt hv
      _ = s := Real.sqrt_sq hs
  have huv : ∑ i, u i * v i ≤ r * s :=
    hcs.trans (mul_le_mul hsu hsv (Real.sqrt_nonneg _) hr)
  have e : ∑ i, (u i + v i) ^ 2 = ∑ i, u i ^ 2 + 2 * ∑ i, u i * v i + ∑ i, v i ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e]
  nlinarith

/-- **Minkowski over a finite family** (`geometry.md:124` "Use Minkowski for the norm
estimates"): `‖Σ_σ u_σ‖₂ ≤ Σ_σ r_σ` when `‖u_σ‖₂ ≤ r_σ`. -/
theorem minkowski_sum {N σ : Type*} [Fintype N] (s : Finset σ) (u : σ → N → ℝ) (r : σ → ℝ)
    (hr : ∀ a ∈ s, 0 ≤ r a) (hu : ∀ a ∈ s, ∑ i, u a i ^ 2 ≤ r a ^ 2) :
    ∑ i, (∑ a ∈ s, u a i) ^ 2 ≤ (∑ a ∈ s, r a) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ih' := ih (fun b hb => hr b (mem_insert_of_mem hb))
      (fun b hb => hu b (mem_insert_of_mem hb))
    simp_rw [Finset.sum_insert ha]
    exact sum_sq_add_le' _ _ _ _ (hr a (mem_insert_self a s))
      (sum_nonneg fun b hb => hr b (mem_insert_of_mem hb)) (hu a (mem_insert_self a s)) ih'

/-- The array of a partial map, extended by zero. -/
def embed {N I : Type*} (pos : N → Option I) (f : I → ℝ) (i : N) : ℝ :=
  match pos i with
  | some p => f p
  | none => 0

theorem embed_nonneg {N I : Type*} (pos : N → Option I) {f : I → ℝ} (hf : ∀ p, 0 ≤ f p)
    (i : N) : 0 ≤ embed pos f i := by
  unfold embed; cases pos i <;> simp [hf]

theorem embed_eq_sum {N I : Type*} [Fintype I] [DecidableEq I] (pos : N → Option I)
    (f : I → ℝ) (i : N) : embed pos f i = ∑ p, if pos i = some p then f p else 0 := by
  unfold embed
  cases h : pos i with
  | none => simp
  | some q => simp

/-- Partial injective sums are dominated by full sums (nonnegative entries). -/
theorem sum_embed_le {N I : Type*} [Fintype N] [Fintype I] (pos : N → Option I)
    (hinj : ∀ i i' p, pos i = some p → pos i' = some p → i = i') {f : I → ℝ}
    (hf : ∀ p, 0 ≤ f p) : ∑ i, embed pos f i ≤ ∑ p, f p := by
  classical
  simp_rw [embed_eq_sum pos f]
  rw [Finset.sum_comm]
  refine sum_le_sum fun p _ => ?_
  rw [← Finset.sum_filter, sum_const, nsmul_eq_mul]
  have hcard : (univ.filter (fun i => pos i = some p)).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro a ha b hb
    exact hinj a b p (mem_filter.1 ha).2 (mem_filter.1 hb).2
  calc ((univ.filter (fun i => pos i = some p)).card : ℝ) * f p ≤ 1 * f p :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (hf p)
    _ = f p := one_mul _

/-- **Embedding by injective translations** (`ties.md:48` "For fixed description and role, the
mapping from translate to issuing position is injective"; `ties.md:56` "embed each bounded array
in the corresponding name space by the injective translations"): `‖embed f‖₂ ≤ ‖f‖₂`. -/
theorem sum_sq_embed_le {N I : Type*} [Fintype N] [Fintype I] (pos : N → Option I)
    (hinj : ∀ i i' p, pos i = some p → pos i' = some p → i = i') (f : I → ℝ) :
    ∑ i, embed pos f i ^ 2 ≤ ∑ p, f p ^ 2 := by
  have e : ∀ i, embed pos f i ^ 2 = embed pos (fun p => f p ^ 2) i := by
    intro i; unfold embed; cases pos i <;> simp
  simp_rw [e]
  exact sum_embed_le pos hinj (fun p => sq_nonneg (f p))

/-- The array of two partial maps, extended by zero. -/
def embed2 {N I J : Type*} (posA : N → Option I) (posB : N → Option J) (K : I → J → ℝ)
    (i j : N) : ℝ :=
  match posA i, posB j with
  | some p, some q => K p q
  | _, _ => 0

theorem embed2_nonneg {N I J : Type*} (posA : N → Option I) (posB : N → Option J)
    {K : I → J → ℝ} (hK : ∀ p q, 0 ≤ K p q) (i j : N) : 0 ≤ embed2 posA posB K i j := by
  unfold embed2; cases posA i <;> cases posB j <;> simp [hK]

theorem embed2_row {N I J : Type*} (posA : N → Option I) (posB : N → Option J)
    (K : I → J → ℝ) (i j : N) :
    embed2 posA posB K i j = embed posB (fun q => embed posA (fun p => K p q) i) j := by
  unfold embed2 embed; cases posA i <;> cases posB j <;> rfl

/-- Row sums of an embedded array are dominated by those of the array. -/
theorem embed2_rowsum_le {N I J : Type*} [Fintype N] [Fintype I] [Fintype J]
    (posA : N → Option I) (posB : N → Option J)
    (hinjB : ∀ j j' q, posB j = some q → posB j' = some q → j = j') {K : I → J → ℝ}
    (hK : ∀ p q, 0 ≤ K p q) {b : ℝ} (hb0 : 0 ≤ b) (hrow : ∀ p, ∑ q, K p q ≤ b) (i : N) :
    ∑ j, embed2 posA posB K i j ≤ b := by
  unfold embed2
  cases h : posA i with
  | none => simpa using hb0
  | some p =>
    have := sum_embed_le posB hinjB (f := fun q => K p q) (fun q => hK p q)
    refine le_trans (le_of_eq ?_) (this.trans (hrow p))
    refine sum_congr rfl fun j _ => ?_
    unfold embed; cases posB j <;> rfl

/-- Column sums of an embedded array are dominated by those of the array. -/
theorem embed2_colsum_le {N I J : Type*} [Fintype N] [Fintype I] [Fintype J]
    (posA : N → Option I) (posB : N → Option J)
    (hinjA : ∀ i i' p, posA i = some p → posA i' = some p → i = i') {K : I → J → ℝ}
    (hK : ∀ p q, 0 ≤ K p q) {a : ℝ} (ha0 : 0 ≤ a) (hcol : ∀ q, ∑ p, K p q ≤ a) (j : N) :
    ∑ i, embed2 posA posB K i j ≤ a := by
  cases h : posB j with
  | none =>
    have : ∀ i, embed2 posA posB K i j = 0 := by
      intro i; unfold embed2; rw [h]; cases posA i <;> rfl
    simp only [this, sum_const_zero]; exact ha0
  | some q =>
    have := sum_embed_le posA hinjA (f := fun p => K p q) (fun p => hK p q)
    refine le_trans (le_of_eq ?_) (this.trans (hcol q))
    refine sum_congr rfl fun i _ => ?_
    unfold embed2 embed; rw [h]; cases posA i <;> rfl

/-- Hilbert–Schmidt norms of an embedded array are dominated by those of the array. -/
theorem embed2_hs_le {N I J : Type*} [Fintype N] [Fintype I] [Fintype J]
    (posA : N → Option I) (posB : N → Option J)
    (hinjA : ∀ i i' p, posA i = some p → posA i' = some p → i = i')
    (hinjB : ∀ j j' q, posB j = some q → posB j' = some q → j = j') (K : I → J → ℝ) :
    ∑ i, ∑ j, embed2 posA posB K i j ^ 2 ≤ ∑ p, ∑ q, K p q ^ 2 := by
  have h1 : ∀ i, ∑ j, embed2 posA posB K i j ^ 2 =
      ∑ j, embed posB (fun q => embed posA (fun p => K p q) i) j ^ 2 := by
    intro i; refine sum_congr rfl fun j _ => ?_; rw [embed2_row]
  simp_rw [h1]
  calc ∑ i, ∑ j, embed posB (fun q => embed posA (fun p => K p q) i) j ^ 2
      ≤ ∑ i, ∑ q, embed posA (fun p => K p q) i ^ 2 :=
        sum_le_sum fun i _ => sum_sq_embed_le posB hinjB _
    _ = ∑ q, ∑ i, embed posA (fun p => K p q) i ^ 2 := Finset.sum_comm
    _ ≤ ∑ q, ∑ p, K p q ^ 2 := sum_le_sum fun q _ => sum_sq_embed_le posA hinjA _
    _ = ∑ p, ∑ q, K p q ^ 2 := Finset.sum_comm

/-! ## 6. Acyclicity: a childless head carries the branch's ordinary row -/

/-- If no vertex of the branch `Br` points to its head `w`, and every other vertex of `Br` points
into `Br`, then `Br = {w}` up to the predicate: an ordinary row of `Br` is `w` itself.  Otherwise
iterating `π` from it stays in `Br ∖ {w}` and produces a periodic point off the cycle. -/
theorem leaf_ord (D : Diagram ι Λ) {T C Br : Finset ι} {w : ι} (hBrT : Br ⊆ T)
    (hBrC : Disjoint C Br) (hper : ∀ v ∈ T, D.Periodic v → v ∈ C)
    (hBr : ∀ v ∈ Br, v ≠ w → D.π v ∈ Br) (hleaf : ∀ u ∈ Br, D.π u ≠ w) {ord : ι → Prop}
    (hord : ∃ v ∈ Br, ord v) : ord w := by
  obtain ⟨v, hv, hov⟩ := hord
  by_cases hvw : v = w
  · exact hvw ▸ hov
  exfalso
  have hstay : ∀ n, D.π^[n] v ∈ Br ∧ D.π^[n] v ≠ w := by
    intro n
    induction n with
    | zero => exact ⟨hv, hvw⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact ⟨hBr _ ih.1 ih.2, hleaf _ ih.1⟩
  have key : ∀ i j, i < j → D.π^[i] v = D.π^[j] v → False := by
    intro i j hlt he
    have hp : D.Periodic (D.π^[i] v) := by
      refine ⟨j - i, by omega, ?_⟩
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel hlt.le]
      exact he.symm
    have hmem := hper _ (hBrT (hstay i).1) hp
    exact Finset.disjoint_left.1 hBrC hmem (hstay i).1
  obtain ⟨i, j, hij, heq⟩ := Finite.exists_ne_map_eq_of_infinite (fun n => D.π^[n] v)
  rcases Nat.lt_or_gt_of_ne hij with h | h
  · exact key i j h heq
  · exact key j i h heq.symm

end CritFPTAS.SCGen
