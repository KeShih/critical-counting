import CritFPTAS.SCArmsDefsPlan
import CritFPTAS.SCArmsAssembly

/-!
# SC-ARMS sub-node [A4-L′] `a4l_fix`: proof (the frozen type `A4LFixStmt d`, from `a4l_hit`,
`a4l_sum`, `a4l_root`)

arms.md:66–89 with the exponent repaired (`SCARMS-design.md` §11.3): "Thus, for `ζ=1+η−2b>1`,
`Σ_v w_v(L_v^0)^{1+η} ≤ C Σ_v d^{−2r(v)}L̃_v^ζ`", with `ζ = 1+η−4b`. Frozen statement:
`A4LFixStmt` in `SCArmsDefsPlan.lean:320` (sha256
`805de1f548c528563601b50dfcefbfb7fa00340f3f1ee38b9d4ba15f554049f8`); template
`SCArmsSubNodes.lean:65` (sha256 `7465764b6183af37d13515022f0125483609196f3df26e1276347995f8f2c1e8`).
`may_assume`: `A4LHitStmt d`, `A4LSumStmt d`, `A4LRootStmt d` (explicit binders, same file).

Proof (deterministic, pointwise then summed; `D = crowdSet L ⊆ chordEnds = W`, `ζ = 1+η−4b > 1`,
`C₁, C₂, C₃` the constants of [A4L-HIT], [A4L-SUM] at `ζ`, [A4L-ROOT] at `L`):
1. Off the active trees `w4 = 0`.
2. If `D` is unreachable from `v` (`setEDist = ⊤`), then `v ∉ D` and no first visit exists, so
   `L_v^0 = 0` and the term is `0`.
3. Otherwise, with `k = dist_H(v, D)`: `w4 ≤ d^{−2r} d^{4bk}`; [A4L-HIT] (ii) gives
   `L^0 ≤ C₁ d^{−k}`, so `d^{4bk}(L^0)^{4b} ≤ C₁^{4b}`; [A4L-HIT] (i) gives
   `(L^0)^ζ ≤ C₁^ζ L̃^ζ`. Hence `w4 (L^0)^{1+η} ≤ C₁^{4b} C₁^ζ d^{−2r} L̃^ζ`.
4. Sum over the rooted `v` with [A4L-SUM] at `ζ`, then [A4L-ROOT]:
   `Σ_v w4 (L^0)^{1+η} ≤ C₁^{4b}C₁^ζ C₂ Σ_{i∈X} L_i ≤ C₁^{4b}C₁^ζ C₂ C₃ M`.

Main theorems: `CritFPTAS.SCArms.N.a4l_fix` (signature of `scratch/scarms/plan/PlanSigs.lean`, the
name used by `checks/Check_a4l_fix.lean`) and its alias `CritFPTAS.SCArms.a4l_fix_proof`.
Reuse: `SCObs.L0_nonneg` (`SCObsBasic`), `SCArms.w4` / `crowdSet` / `chordEnds` / `lTil` / `lSub`
(frozen definitions), `Walks.mem_pl`, `Walks.ne_nil_of_head` (`WalksCycleA`), the walk-from-list
pattern of `SCObs.o2_rem_reach_of_mem` (`SCObsN_o2_rem.lean`, an upstream proof file node files must
not import; re-proved locally, 6 lines), Mathlib `Real.rpow_add'`, `Real.mul_rpow`, `Real.inv_rpow`,
`Real.rpow_natCast_mul`, `Real.rpow_le_rpow`, `Real.zero_rpow`, `Finset.inf_le`,
`SimpleGraph.edist_self`, `SimpleGraph.edist_ne_top_iff_reachable`, `Finset.sum_filter`.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace CritFPTAS
namespace SCArms
namespace N

open Finset SimpleGraph SCForest SCObs Walks

section helpers

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `D = crowdSet L ⊆ W = chordEnds` (the crowded endpoints are chord endpoints). -/
theorem a4l_fix_crowd_sub (H : SimpleGraph V) (X : Finset V) (par : V → Option V) (L : ℕ) :
    crowdSet H X par L ⊆ chordEnds H X par := by
  classical
  intro x hx
  unfold crowdSet at hx
  unfold chordEnds
  rw [mem_filter] at hx ⊢
  obtain ⟨_, e, he, _, hxe⟩ := hx
  exact ⟨mem_univ _, e, he, hxe⟩

/-- A simple path list from `v` to `z` gives reachability (pattern of `SCObs.o2_rem_reach_of_mem`). -/
theorem a4l_fix_reach_of_mem_pl (H : SimpleGraph V) [DecidableRel H.Adj] {v z : V} {l : List V}
    (hl : l ∈ pl H v z) : H.Reachable v z := by
  rw [mem_pl] at hl
  obtain ⟨h1, h2, _, hch⟩ := hl
  have hne : l ≠ [] := ne_nil_of_head h1
  have e1 : l.head hne = v := by rw [List.head?_eq_some_head hne] at h1; simpa using h1
  have e2 : l.getLast hne = z := by rw [List.getLast?_eq_some_getLast hne] at h2; simpa using h2
  exact ⟨(Walk.ofSupport l hne hch).copy e1 e2⟩

/-- If `D` is unreachable from `v` (`setEDist = ⊤`), then `L_v^0 = 0`: `v ∉ D` and there is no
first visit. -/
theorem a4l_fix_L0_top (H : SimpleGraph V) [DecidableRel H.Adj] (d : ℕ) (D : Finset V) (v : V)
    (h : setEDist H v D = ⊤) : L0 H d D v = 0 := by
  classical
  have hall : ∀ z ∈ D, H.edist v z = ⊤ := fun z hz => by
    have h1 : setEDist H v D ≤ H.edist v z := Finset.inf_le (f := fun z => H.edist v z) hz
    rw [h] at h1
    exact top_le_iff.1 h1
  have hv : v ∉ D := fun hv => by
    have h1 := hall v hv
    rw [SimpleGraph.edist_self] at h1
    simp at h1
  unfold L0
  rw [if_neg hv]
  refine Finset.sum_eq_zero fun x hx => ?_
  exfalso
  rw [mem_filter] at hx
  obtain ⟨hxD, ⟨_, l, hl, _, _⟩⟩ := hx
  exact (SimpleGraph.edist_ne_top_iff_reachable.2 (a4l_fix_reach_of_mem_pl H hl)) (hall x hxD)

end helpers

/-- The pointwise real inequality: if `0 ≤ x ≤ C₁ t`, `x ≤ C₁ e`, and `A e^{4b} ≤ 1`, then
`A x^{1+η} ≤ C₁^{4b} C₁^ζ t^ζ` with `ζ = 1+η−4b ≥ 0`. -/
theorem a4l_fix_real {x t e A C₁ η b : ℝ} (hb : 0 < b) (hηb : 4 * b < η)
    (hx0 : 0 ≤ x) (ht : x ≤ C₁ * t) (he : x ≤ C₁ * e) (hC₁ : 0 ≤ C₁) (ht0 : 0 ≤ t)
    (he0 : 0 ≤ e) (hA0 : 0 ≤ A) (hAe : A * e ^ (4 * b) ≤ 1) :
    A * x ^ (1 + η) ≤ C₁ ^ (4 * b) * C₁ ^ (1 + η - 4 * b) * t ^ (1 + η - 4 * b) := by
  have hζ : 0 ≤ 1 + η - 4 * b := by linarith
  have hsplit : x ^ (1 + η) = x ^ (4 * b) * x ^ (1 + η - 4 * b) := by
    rw [← Real.rpow_add' hx0 (by linarith)]
    congr 1
    ring
  have h1 : x ^ (4 * b) ≤ C₁ ^ (4 * b) * e ^ (4 * b) := by
    rw [← Real.mul_rpow hC₁ he0]
    exact Real.rpow_le_rpow hx0 he (by linarith)
  have h2 : x ^ (1 + η - 4 * b) ≤ C₁ ^ (1 + η - 4 * b) * t ^ (1 + η - 4 * b) := by
    rw [← Real.mul_rpow hC₁ ht0]
    exact Real.rpow_le_rpow hx0 ht hζ
  have hx4 : 0 ≤ x ^ (4 * b) := Real.rpow_nonneg hx0 _
  have hxζ : 0 ≤ x ^ (1 + η - 4 * b) := Real.rpow_nonneg hx0 _
  have hC4 : 0 ≤ C₁ ^ (4 * b) := Real.rpow_nonneg hC₁ _
  have hCζ : 0 ≤ C₁ ^ (1 + η - 4 * b) * t ^ (1 + η - 4 * b) :=
    mul_nonneg (Real.rpow_nonneg hC₁ _) (Real.rpow_nonneg ht0 _)
  calc A * x ^ (1 + η) = A * x ^ (4 * b) * x ^ (1 + η - 4 * b) := by rw [hsplit]; ring
    _ ≤ A * (C₁ ^ (4 * b) * e ^ (4 * b)) * (C₁ ^ (1 + η - 4 * b) * t ^ (1 + η - 4 * b)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left h1 hA0) h2 hxζ
          (mul_nonneg hA0 (mul_nonneg hC4 (Real.rpow_nonneg he0 _)))
    _ = C₁ ^ (4 * b) * (A * e ^ (4 * b)) * (C₁ ^ (1 + η - 4 * b) * t ^ (1 + η - 4 * b)) := by
        ring
    _ ≤ C₁ ^ (4 * b) * 1 * (C₁ ^ (1 + η - 4 * b) * t ^ (1 + η - 4 * b)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hAe hC4) hCζ
    _ = C₁ ^ (4 * b) * C₁ ^ (1 + η - 4 * b) * t ^ (1 + η - 4 * b) := by ring

/-- `d^{4bk} · (d^{−k})^{4b} = 1` (`d > 0`). -/
theorem a4l_fix_pow_cancel {d : ℕ} (hd : 2 ≤ d) (b : ℝ) (k : ℕ) :
    (d : ℝ) ^ (4 * b * (k : ℝ)) * (((d : ℝ)⁻¹) ^ k) ^ (4 * b) = 1 := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hA : 0 < (d : ℝ) ^ (4 * b * (k : ℝ)) := Real.rpow_pos_of_pos hd0 _
  rw [inv_pow, Real.inv_rpow (pow_nonneg hd0.le _), ← Real.rpow_natCast_mul hd0.le,
    mul_comm (k : ℝ) (4 * b)]
  exact mul_inv_cancel₀ hA.ne'

/-- `lTil ≥ 0`. -/
theorem a4l_fix_lTil_nonneg {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    (X : Finset V) (d : ℕ) (par : V → Option V) (D : Finset V) (v : V) :
    0 ≤ lTil H X d par D v := by
  classical
  have hdi : 0 ≤ (d : ℝ)⁻¹ := inv_nonneg.2 (Nat.cast_nonneg _)
  unfold lTil
  refine sum_nonneg fun k _ => mul_nonneg (pow_nonneg hdi _) ?_
  unfold lSub
  refine sum_nonneg fun z _ => mul_nonneg (pow_nonneg hdi _) ?_
  unfold hWt
  split_ifs
  · exact expDistWt_nonneg H _ _ _
  · exact le_rfl

/-- **[A4-L′] proved** from [A4L-HIT], [A4L-SUM], [A4L-ROOT] (the frozen type `A4LFixStmt d`;
signature of `PlanSigs.lean`). -/
theorem a4l_fix {d : ℕ} (hd : 2 ≤ d)
    (H_a4l_hit : A4LHitStmt d) (H_a4l_sum : A4LSumStmt d) (H_a4l_root : A4LRootStmt d) :
    A4LFixStmt d := by
  intro η b hb hηb L
  obtain ⟨C₁, hC₁, Hhit⟩ := H_a4l_hit
  have hζ : 1 < 1 + η - 4 * b := by linarith
  obtain ⟨C₂, hC₂, Hsum⟩ := H_a4l_sum (1 + η - 4 * b) hζ
  obtain ⟨C₃, hC₃, Hroot⟩ := H_a4l_root L
  have hK : 0 ≤ C₁ ^ (4 * b) * C₁ ^ (1 + η - 4 * b) :=
    mul_nonneg (Real.rpow_nonneg hC₁ _) (Real.rpow_nonneg hC₁ _)
  refine ⟨C₁ ^ (4 * b) * C₁ ^ (1 + η - 4 * b) * C₂ * C₃,
    mul_nonneg (mul_nonneg hK hC₂) hC₃, ?_⟩
  intro V _ _ H _ X par hdeg hbfs M hM Y'
  classical
  set D := crowdSet H X par L with hD
  set K := C₁ ^ (4 * b) * C₁ ^ (1 + η - 4 * b) with hKdef
  have hDsub : D ⊆ chordEnds H X par := a4l_fix_crowd_sub H X par L
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hdi : 0 ≤ (d : ℝ)⁻¹ := inv_nonneg.2 hd0.le
  have hη1 : (1 + η) ≠ 0 := by linarith
  -- the rooted sum of [A4L-SUM], in `if` form
  have hS := Hsum V H X par hdeg hbfs D
  rw [Finset.sum_filter] at hS
  have hR := Hroot V H X par hbfs M hM
  -- pointwise bound
  have hpt : ∀ v : V, w4 H X d par D Y' b v * L0 H d D v ^ (1 + η) ≤
      K * (if Rooted H X v then ((d : ℝ)⁻¹) ^ (2 * depth H X v) *
        lTil H X d par D v ^ (1 + η - 4 * b) else 0) := by
    intro v
    have hRHS : 0 ≤ K * (if Rooted H X v then ((d : ℝ)⁻¹) ^ (2 * depth H X v) *
        lTil H X d par D v ^ (1 + η - 4 * b) else 0) := by
      refine mul_nonneg hK ?_
      split_ifs
      · exact mul_nonneg (pow_nonneg hdi _)
          (Real.rpow_nonneg (a4l_fix_lTil_nonneg H X d par D v) _)
      · exact le_rfl
    by_cases hact : Rooted H X v ∧ treeRoot H X par v ∈ Y'
    · have hroot : Rooted H X v := hact.1
      by_cases htop : setEDist H v D = ⊤
      · rw [a4l_fix_L0_top H d D v htop, Real.zero_rpow hη1, mul_zero]
        exact hRHS
      · -- the finite-distance case
        obtain ⟨hhit1, hhit2⟩ := Hhit V H X par hdeg hbfs D hDsub v hroot
        have hhit2' := hhit2 htop
        set k := (setEDist H v D).toNat with hk
        set A : ℝ := (d : ℝ) ^ (4 * b * (k : ℝ)) with hA
        have hA0 : 0 ≤ A := Real.rpow_nonneg hd0.le _
        have hw : w4 H X d par D Y' b v ≤ ((d : ℝ)⁻¹) ^ (2 * depth H X v) * A := by
          unfold w4
          rw [if_pos hact, if_neg htop]
          exact mul_le_mul_of_nonneg_left (min_le_right _ _) (pow_nonneg hdi _)
        have hL0 : 0 ≤ L0 H d D v := L0_nonneg H d D v
        have hreal := a4l_fix_real (x := L0 H d D v) (t := lTil H X d par D v)
          (e := ((d : ℝ)⁻¹) ^ k) (A := A) (C₁ := C₁) hb hηb hL0 hhit1 hhit2' hC₁
          (a4l_fix_lTil_nonneg H X d par D v) (pow_nonneg hdi _) hA0
          (le_of_eq (a4l_fix_pow_cancel hd b k))
        rw [if_pos hroot]
        calc w4 H X d par D Y' b v * L0 H d D v ^ (1 + η)
            ≤ ((d : ℝ)⁻¹) ^ (2 * depth H X v) * A * L0 H d D v ^ (1 + η) :=
              mul_le_mul_of_nonneg_right hw (Real.rpow_nonneg hL0 _)
          _ = ((d : ℝ)⁻¹) ^ (2 * depth H X v) * (A * L0 H d D v ^ (1 + η)) := by ring
          _ ≤ ((d : ℝ)⁻¹) ^ (2 * depth H X v) *
                (K * lTil H X d par D v ^ (1 + η - 4 * b)) :=
              mul_le_mul_of_nonneg_left hreal (pow_nonneg hdi _)
          _ = K * (((d : ℝ)⁻¹) ^ (2 * depth H X v) *
                lTil H X d par D v ^ (1 + η - 4 * b)) := by ring
    · have hw0 : w4 H X d par D Y' b v = 0 := by
        unfold w4
        rw [if_neg hact]
      rw [hw0, zero_mul]
      exact hRHS
  calc ∑ v, w4 H X d par D Y' b v * L0 H d D v ^ (1 + η)
      ≤ ∑ v, K * (if Rooted H X v then ((d : ℝ)⁻¹) ^ (2 * depth H X v) *
          lTil H X d par D v ^ (1 + η - 4 * b) else 0) := sum_le_sum fun v _ => hpt v
    _ = K * ∑ v, (if Rooted H X v then ((d : ℝ)⁻¹) ^ (2 * depth H X v) *
          lTil H X d par D v ^ (1 + η - 4 * b) else 0) := by rw [Finset.mul_sum]
    _ ≤ K * (C₂ * ∑ i ∈ X, lSub H X d par D i) := by
        refine mul_le_mul_of_nonneg_left (Eq.trans_le ?_ hS) hK
        refine sum_congr rfl fun v _ => ?_
        split_ifs <;> rfl
    _ ≤ K * (C₂ * (C₃ * M)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hR hC₂) hK
    _ = K * C₂ * C₃ * M := by ring

end N

/-- Alias of `N.a4l_fix` (the name of the task text). -/
theorem a4l_fix_proof {d : ℕ} (hd : 2 ≤ d)
    (H_a4l_hit : A4LHitStmt d) (H_a4l_sum : A4LSumStmt d) (H_a4l_root : A4LRootStmt d) :
    A4LFixStmt d :=
  N.a4l_fix hd H_a4l_hit H_a4l_sum H_a4l_root

end SCArms
end CritFPTAS
