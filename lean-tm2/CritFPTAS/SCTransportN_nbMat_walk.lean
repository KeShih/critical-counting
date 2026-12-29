import CritFPTAS.SCTransportDefs
import CritFPTAS.SCTransportStmts
import CritFPTAS.SCTransportN_res
import CritFPTAS.WalksPaths
import CritFPTAS.WalksPhiFacts

/-!
# SC-TRANSPORT-A node [NB] `nbMat_walk`: proof

`nbMat_walk_proof hd : NBStmt d`, where `NBStmt d` is the Prop form of the frozen node
`SCTransport.nbMat_walk` (`SCTransportStmts`; identity checked by `rfl` in `StmtCheck.lean`; the
verbatim frozen text is also restated and proved at the end of this file). No `may_assume`.
Imports only sorry-free modules: `SCTransportDefs`, `SCTransportStmts`, the proved node file
`SCTransportN_res` (for `holdP0_apply`, `holdP0_symm`, `holdP0_transpose`) and the root modules
`WalksPaths`, `WalksPhiFacts`.

Sources: transport.md §2 "Let `N_j` denote the uniform nonreversing averages on the padded graph,
starting with all slots, `N_0 = I`"; §3 "`N_j = Q_j(P₀)` for polynomials with `Q_0 = 1, Q_1 = z,
dQ_{j+1} = ΔzQ_j − Q_{j−1}`, by removing the immediate reversal of a prepended step."

Proof (all on the finite port space, `U = portU V d`, `J = σ.Jm`, `C = Cd V d = ρ UUᵀ − b I`,
`b = 1/d`, `ρ = 1 + 1/d`, `K_t = KK σ t`):
* `walkP σ t v w = (Uᵀ K_t U) w v` for `t ≥ 1` (`nb_walkP_eq_UKU`);
* the bridge `Uᵀ J U = P₀` (`nb_UJU_eq_holdP0`): a real slot of `v` leads to its neighbour, a
  missing slot is a `jmap` fixed point, which gives the holding `m(v) = 1 − deg v/(d+1)`
  (`nb_jmap_count`);
* `K_{t+1} = J C K_t` (`Walks.KK_succ_left`, `t ≥ 1`), hence with `W_t = Uᵀ K_t U`, `W_0 = I`:
  `Uᵀ J K_{t+1} U = W_t` (`J² = I`, `Uᵀ C K U = (ρ − b) Uᵀ K U`, `UᵀU = I`) and
  `W_{t+2} = ρ P₀ W_{t+1} − b W_t`, the recurrence of `nbMat` (`nb_nbMat_eq_vblock`);
* `N_j` is symmetric (a polynomial in the symmetric `P₀`), which matches the orientation.

Reused (exact names): `Walks.KK_succ_left`, `Walks.KK_one`, `Walks.walkP_one`, `Walks.Cd`,
`Walks.Cop`, `Walks.portU`, `Walks.portU_transpose_mul`, `Walks.SlotLabel.Jm_mul_Jm`,
`Walks.SlotLabel.jmap_edge`, `Walks.SlotLabel.jmap`, `SCTransport.holdP0_apply`,
`SCTransport.holdP0_symm`, `SCTransport.holdP0_transpose`; Mathlib `Commute.mul_right`,
`Commute.smul_right`, `Commute.sub_right`, `Matrix.transpose_mul`, `Finset.card_image_of_injOn`,
`Finset.sum_boole`, `Real.mul_self_sqrt`.

AI work, not human-reviewed; Lean-checked.
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS
namespace SCTransport

open Finset Walks Matrix

section NB

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ)

/-! ### `N_j` commutes with `P₀` and is symmetric -/

lemma nb_nbMat_comm : ∀ j : ℕ, Commute (SCGen.holdP0 G d) (nbMat G d j)
  | 0 => Commute.one_right _
  | 1 => Commute.refl _
  | j + 2 => by
    rw [nbMat.eq_3]
    exact ((((Commute.refl (SCGen.holdP0 G d)).mul_right (nb_nbMat_comm (j + 1))).smul_right
      ((d : ℝ) + 1)).sub_right (nb_nbMat_comm j)).smul_right (d : ℝ)⁻¹

lemma nb_nbMat_transpose : ∀ j : ℕ, (nbMat G d j)ᵀ = nbMat G d j
  | 0 => by rw [nbMat.eq_1, Matrix.transpose_one]
  | 1 => by rw [nbMat.eq_2, holdP0_transpose]
  | j + 2 => by
    rw [nbMat.eq_3, Matrix.transpose_smul, Matrix.transpose_sub, Matrix.transpose_smul,
      Matrix.transpose_mul, nb_nbMat_transpose (j + 1), nb_nbMat_transpose j, holdP0_transpose,
      ← (nb_nbMat_comm G d (j + 1)).eq]

lemma nb_nbMat_symm (j : ℕ) (x y : V) : nbMat G d j x y = nbMat G d j y x := by
  have h := congrFun (congrFun (nb_nbMat_transpose G d j) y) x
  rw [Matrix.transpose_apply] at h
  exact h

variable {G} {d}

/-! ### One step: the bridge `Uᵀ J U = P₀` -/

/-- One step of the bounce-completed walk: `#{p : J(v,p) is at w}/(d+1) = P₀(v,w)`. A real slot of
`v` leads to its neighbour; a missing slot is a fixed point of `jmap` (holding). -/
lemma nb_jmap_count (σ : SlotLabel G d) (v w : V) :
    (1 / ((d : ℝ) + 1)) * ∑ p : Fin (d + 1), (if (σ.jmap (v, p)).1 = w then (1 : ℝ) else 0) =
      SCGen.holdP0 G d v w := by
  rw [holdP0_apply]
  by_cases hvw : v = w
  · subst hvw
    set R : Finset (Fin (d + 1)) := (G.neighborFinset v).image (σ.slot v) with hR
    have hcard : R.card = G.degree v := by
      rw [hR, Finset.card_image_of_injOn, SimpleGraph.card_neighborFinset_eq_degree]
      intro u hu u' hu' h
      exact σ.inj ((G.mem_neighborFinset v u).1 hu) ((G.mem_neighborFinset v u').1 hu') h
    have hiff : ∀ p : Fin (d + 1), (σ.jmap (v, p)).1 = v ↔ p ∉ R := by
      intro p
      constructor
      · intro h hp
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hp
        have hadj := (G.mem_neighborFinset v u).1 hu
        rw [σ.jmap_edge hadj] at h
        exact G.ne_of_adj hadj h.symm
      · intro hp
        have hn : ¬ ∃ u, G.Adj (v, p).1 u ∧ σ.slot (v, p).1 u = (v, p).2 := by
          rintro ⟨u, hu, hs⟩
          exact hp (Finset.mem_image.2 ⟨u, (G.mem_neighborFinset v u).2 hu, hs⟩)
        have hj : σ.jmap (v, p) = (v, p) := dif_neg hn
        rw [hj]
    simp_rw [hiff]
    rw [if_pos trivial, if_neg (G.irrefl), add_zero]
    have h1 : ∑ p : Fin (d + 1), (if p ∈ R then (1 : ℝ) else 0) = R.card := by
      rw [Finset.sum_boole]
      congr 2
      ext p; simp
    have h2 : ∑ p : Fin (d + 1),
        ((if p ∈ R then (1 : ℝ) else 0) + (if p ∉ R then 1 else 0)) = (d : ℝ) + 1 := by
      have : ∀ p : Fin (d + 1),
          ((if p ∈ R then (1 : ℝ) else 0) + (if p ∉ R then 1 else 0)) = 1 := by
        intro p; by_cases h : p ∈ R <;> simp [h]
      simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_one]
      push_cast; ring
    rw [Finset.sum_add_distrib, h1] at h2
    have hsum : ∑ p : Fin (d + 1), (if p ∉ R then (1 : ℝ) else 0) = (d : ℝ) + 1 - R.card :=
      by linarith
    rw [hsum, hcard]
    unfold SCGen.degDefect
    have hd1 : (d : ℝ) + 1 ≠ 0 := by positivity
    field_simp
  · rw [if_neg hvw, zero_add]
    have hiff : ∀ p : Fin (d + 1),
        (σ.jmap (v, p)).1 = w ↔ (G.Adj v w ∧ σ.slot v w = p) := by
      intro p
      by_cases h : ∃ u, G.Adj v u ∧ σ.slot v u = p
      · obtain ⟨u, hu, rfl⟩ := h
        rw [σ.jmap_edge hu]
        constructor
        · rintro rfl; exact ⟨hu, rfl⟩
        · rintro ⟨hw, hs⟩; exact σ.inj hu hw hs.symm
      · have hj : σ.jmap (v, p) = (v, p) := dif_neg h
        rw [hj]
        constructor
        · intro h'; exact absurd h' hvw
        · rintro ⟨hw, hs⟩; exact absurd ⟨w, hw, hs⟩ h
    simp_rw [hiff]
    by_cases ha : G.Adj v w
    · simp only [ha, true_and, if_true]
      rw [Finset.sum_ite_eq]
      simp
    · simp [ha]

/-- `walkP σ t v w = (Uᵀ K_t U)(w, v)` for `t ≥ 1`. -/
lemma nb_walkP_eq_UKU (σ : SlotLabel G d) {t : ℕ} (ht : t ≠ 0) (v w : V) :
    walkP σ t v w = ((portU V d)ᵀ * KK σ t * portU V d) w v := by
  have hs : Real.sqrt ((d : ℝ) + 1) * Real.sqrt ((d : ℝ) + 1) = (d : ℝ) + 1 :=
    Real.mul_self_sqrt (by positivity)
  have hc : (1 / Real.sqrt ((d : ℝ) + 1)) * (1 / Real.sqrt ((d : ℝ) + 1)) =
      1 / ((d : ℝ) + 1) := by
    rw [div_mul_div_comm, one_mul, hs]
  rw [walkP, if_neg ht]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, portU]
  rw [Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Finset.sum_mul]
  by_cases hq : q.1 = v
  · rw [if_pos hq, Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases hp : p.1 = w
    · rw [if_pos hp, if_pos hp, if_pos hq, ← hc]; ring
    · rw [if_neg hp, if_neg hp]; ring
  · rw [if_neg hq, mul_zero]
    refine (Finset.sum_eq_zero fun p _ => ?_).symm
    rw [if_neg hq, mul_zero]

/-- **The bridge** `Uᵀ J U = P₀`. -/
lemma nb_UJU_eq_holdP0 (σ : SlotLabel G d) :
    (portU V d)ᵀ * σ.Jm * portU V d = SCGen.holdP0 G d := by
  ext w v
  have h := nb_walkP_eq_UKU σ one_ne_zero v w
  rw [KK_one] at h
  rw [← h, walkP_one, nb_jmap_count, holdP0_symm]

/-! ### The vertex block of `K_t` and its recurrence -/

/-- `Uᵀ J C K U = ρ (Uᵀ J U)(Uᵀ K U) − b Uᵀ J K U`. -/
lemma nb_UJCK (σ : SlotLabel G d) (K : Matrix (V × Fin (d + 1)) (V × Fin (d + 1)) ℝ) :
    (portU V d)ᵀ * (σ.Jm * (Cd V d * K)) * portU V d =
      (1 + 1 / (d : ℝ)) •
          (((portU V d)ᵀ * σ.Jm * portU V d) * ((portU V d)ᵀ * K * portU V d)) -
        (1 / (d : ℝ)) • ((portU V d)ᵀ * (σ.Jm * K) * portU V d) := by
  simp only [Cd, Cop, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.one_mul, Matrix.mul_assoc]

/-- `Uᵀ C K U = (ρ − b) Uᵀ K U = Uᵀ K U` (`UᵀU = I`). -/
lemma nb_UCK (K : Matrix (V × Fin (d + 1)) (V × Fin (d + 1)) ℝ) :
    (portU V d)ᵀ * (Cd V d * K) * portU V d = (portU V d)ᵀ * K * portU V d := by
  have hUU : (portU V d)ᵀ * portU V d = 1 := portU_transpose_mul
  have e : (portU V d)ᵀ * (Cd V d * K) * portU V d =
      (1 + 1 / (d : ℝ)) • (((portU V d)ᵀ * portU V d) * ((portU V d)ᵀ * K * portU V d)) -
      (1 / (d : ℝ)) • ((portU V d)ᵀ * K * portU V d) := by
    simp only [Cd, Cop, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.one_mul, Matrix.mul_assoc]
  rw [e, hUU, Matrix.one_mul, ← sub_smul, add_sub_cancel_right, one_smul]

/-- `W_t = Uᵀ K_t U` (`t ≥ 1`), `W_0 = I`. -/
noncomputable def nb_vblock (σ : SlotLabel G d) (t : ℕ) : Matrix V V ℝ :=
  if t = 0 then 1 else (portU V d)ᵀ * KK σ t * portU V d

/-- The bounce-reversal lag: `Uᵀ J K_{t+1} U = W_t`. -/
lemma nb_UJK_succ (σ : SlotLabel G d) (t : ℕ) :
    (portU V d)ᵀ * (σ.Jm * KK σ (t + 1)) * portU V d = nb_vblock σ t := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · rw [zero_add, KK_one, σ.Jm_mul_Jm, Matrix.mul_one, portU_transpose_mul]
    simp [nb_vblock]
  · rw [KK_succ_left σ ht, ← Matrix.mul_assoc σ.Jm σ.Jm, σ.Jm_mul_Jm, Matrix.one_mul, nb_UCK]
    simp [nb_vblock, ht.ne']

lemma nb_vblock_one (σ : SlotLabel G d) : nb_vblock σ 1 = SCGen.holdP0 G d := by
  simp only [nb_vblock, one_ne_zero, if_false, KK_one, nb_UJU_eq_holdP0]

lemma nb_vblock_succ_succ (σ : SlotLabel G d) (j : ℕ) : nb_vblock σ (j + 2) =
    (1 + 1 / (d : ℝ)) • (SCGen.holdP0 G d * nb_vblock σ (j + 1)) -
      (1 / (d : ℝ)) • nb_vblock σ j := by
  have h1 : nb_vblock σ (j + 2) = (portU V d)ᵀ * KK σ (j + 1 + 1) * portU V d := by
    simp [nb_vblock]
  have h2 : nb_vblock σ (j + 1) = (portU V d)ᵀ * KK σ (j + 1) * portU V d := by
    simp [nb_vblock]
  rw [h1, h2, ← nb_UJK_succ σ j, KK_succ_left σ (by omega : 1 ≤ j + 1), nb_UJCK,
    nb_UJU_eq_holdP0]

/-- `N_j = W_j`. -/
lemma nb_nbMat_eq_vblock (σ : SlotLabel G d) (hd : d ≠ 0) :
    ∀ j : ℕ, nbMat G d j = nb_vblock σ j
  | 0 => by simp [nb_vblock, nbMat.eq_1]
  | 1 => by rw [nb_vblock_one, nbMat.eq_2]
  | j + 2 => by
    rw [nb_vblock_succ_succ, ← nb_nbMat_eq_vblock σ hd (j + 1), ← nb_nbMat_eq_vblock σ hd j,
      nbMat.eq_3]
    have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hd
    have hρ : (d : ℝ)⁻¹ * ((d : ℝ) + 1) = 1 + 1 / (d : ℝ) := by field_simp
    rw [smul_sub, smul_smul, hρ, one_div]

end NB

/-- **[NB] `N_j` is the nonreversing average** (frozen node `SCTransport.nbMat_walk`, Prop form
`NBStmt`). transport.md §2: "Let `N_j` denote the uniform nonreversing averages on the padded
graph, starting with all slots, `N_0 = I`"; §3: "`N_j = Q_j(P₀)` … by removing the immediate
reversal of a prepended step." -/
theorem nbMat_walk_proof.{u} {d : ℕ} (hd : 2 ≤ d) : NBStmt.{u} d := by
  intro V _ _ G _ hdeg σ j v w
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp [nbMat.eq_1, walkP, Matrix.one_apply]
  · rw [nb_walkP_eq_UKU σ hj.ne' v w, nb_nbMat_symm, nb_nbMat_eq_vblock σ (by omega) j]
    simp [nb_vblock, hj.ne']

/-- The verbatim frozen statement of `SCTransport.nbMat_walk` (`SCTransportNodes.lean:135`),
proved from `nbMat_walk_proof`. -/
example {d : ℕ} (hd : 2 ≤ d) {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hdeg : ∀ v, G.degree v ≤ d + 1)
    (σ : SlotLabel G d) (j : ℕ) (v w : V) : nbMat G d j v w = walkP σ j v w :=
  nbMat_walk_proof hd hdeg σ j v w

end SCTransport
end CritFPTAS
