import CritFPTAS.SCCubeDefsTies
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# sncube node M2-SUPER (`TieData.m2_super`), round 1

Workstream `sncube`; design log `reports/SCCUBE-design.md` §10.2 row 15, hint §10.3.15.
Frozen statement: `SCCubeTies.lean:104` (`CritFPTAS.SCCube.TieData.m2_super`).  No `may_assume`.

Source (`proof/ties.md` §1): "Thus `‖u‖₂ ≤ a√ℰ/(1−a)`, `‖D‖ ≤ (1−a)^{-1}`." and "A path with `l`
intermediate class 3 components costs at most `gᵀJ(KJ)^l g ≤ a^{l+2}ℰ`. Oriented cycles of length
`l` cost at most `tr((KJ)^l)`. For `l=1` this is zero. For `l≥2` bound two factors in
Hilbert–Schmidt norm and the others in operator norm, giving `a^lℰ`."

## Proof

Write `A v = J K v`, i.e. `(A v)_s = Σ_y K_{Js,y} v_y` (`N_m2_super.tw`).  Reindexing along the
fixed-point-free involution `J` (a permutation) turns the (M1) bilinear bound into
`⟨x, A v⟩ ≤ a‖x‖‖v‖` (`tw_bilin`), hence `‖A v‖ ≤ a‖v‖` (`tw_norm_le`).

* **Solutions exist** (`exists_sol`): `v ↦ v − A v` is injective (a kernel vector has
  `‖v‖ ≤ a‖v‖`, `a ≤ 1/2`), hence surjective on the finite-dimensional space `Name → ℝ`
  (`LinearMap.injective_iff_surjective`; pattern of `CriticalCounting`'s `kernel_solvable`).
  Take `u = Jg + Au` and, column by column, `Dm_{·t} = (JKJ)_{·t} + A Dm_{·t}`; the supersolution
  inequalities of the statement hold with equality.
* **Size** (`sol_norm_le`): `d = b + A d` gives `‖d‖² ≤ ‖d‖‖b‖ + a‖d‖²`, so `‖d‖ ≤ 2‖b‖`.
* **Positivity** (`sol_nonneg`): for `b ≥ 0`, the negative part `v = max(−d, 0)` satisfies
  `v ≤ A v` entrywise (`K ≥ 0`), so `‖v‖² ≤ ⟨v, A v⟩ ≤ a‖v‖²` and `v = 0`.
* **Bounds**: `‖u‖ ≤ 2‖g‖` (so `‖u‖² ≤ 4a²ℰ`); `gᵀu ≤ ‖g‖‖u‖ ≤ 2a²ℰ`; `uᵀKu ≤ a‖u‖² ≤ 4a³ℰ`;
  `Σ K∘Dm = Σ_y ⟨k_y, Dm_{·y}⟩ ≤ Σ_y ‖k_y‖ · 2‖k_{Jy}‖ ≤ 2‖K‖²_HS ≤ 2a²ℰ` (`k_y` the `y`-th column
  of `K`); for `z = Dm w`, `z = A(w∘J) + A z`, so `‖z‖ ≤ 2a‖w‖` and `vᵀ Dm w ≤ 2a‖v‖‖w‖`.

No symmetry of `K` is used.

Reused (Mathlib, exact names): `LinearMap.injective_iff_surjective`, `LinearMap.ker_eq_bot`,
`LinearMap.ker_eq_bot'`, `Function.Involutive.toPerm`, `Equiv.sum_comp`,
`Real.sum_mul_le_sqrt_mul_sqrt`, `Real.sq_sqrt`, `Real.sqrt_nonneg`, `Real.sqrt_le_sqrt`,
`Real.sqrt_sq`, `Real.mul_self_sqrt`, `Finset.sum_eq_zero_iff_of_nonneg`, `Finset.sum_comm`,
`Finset.mul_sum`, `Finset.sum_mul`, `Finset.sum_add_distrib`, `Finset.sum_le_sum`,
`Finset.sum_nonneg`, `pow_le_pow_left₀`.  Reused (pattern, previous project):
`CriticalCounting.Walks.HardCore.Fit` `kernelMap`/`kernel_solvable` (hand-built linear map, kernel
trivial, `injective_iff_surjective`).  Reused (bundle): `TieData`, `TieData.gVec`,
`TieData.Kmat`, `TieData.M1Hyp`, `TieData.J_invol`, `TieData.w_nonneg` (`SCCubeDefsTies`).

Helpers live in `CritFPTAS.SCCube.N_m2_super`.  The node theorem `m2_super_node` has the template
signature (`frozen-snapshots/sncube/plan/SCCubeNodeTemplates.lean`), and `m2_super_proof` restates
it verbatim with the frozen type of `m2_super`.
-/

namespace CritFPTAS.SCCube

open Finset

namespace N_m2_super

variable {Name Comp : Type*} [Fintype Name] [DecidableEq Name] [Fintype Comp]
variable (D : TieData Name Comp)

omit [DecidableEq Name] [Fintype Comp] in
/-- Reindexing a sum over names along the involution `J`. -/
theorem sum_J (f : Name → ℝ) : ∑ s, f (D.J s) = ∑ s, f s :=
  Equiv.sum_comp (Function.Involutive.toPerm D.J D.J_invol) f

omit [Fintype Name] in
/-- The class-2 vector is nonnegative. -/
theorem gVec_nonneg (i : Name) : 0 ≤ D.gVec i := by
  unfold TieData.gVec
  exact Finset.sum_nonneg fun c _ => D.w_nonneg c

omit [Fintype Name] in
/-- The class-3 matrix is nonnegative. -/
theorem Kmat_nonneg (i j : Name) : 0 ≤ D.Kmat i j := by
  unfold TieData.Kmat
  exact Finset.sum_nonneg fun c _ => D.w_nonneg c

/-- The twisted operator `A = J K`: `(A v)_s = Σ_y K_{Js,y} v_y`. -/
noncomputable def tw (v : Name → ℝ) (s : Name) : ℝ := ∑ y, D.Kmat (D.J s) y * v y

/-- The (M1) bilinear bound, transported along `J`: `⟨x, A v⟩ ≤ a‖x‖‖v‖`. -/
theorem tw_bilin {a E : ℝ} (h : D.M1Hyp a E) (x v : Name → ℝ) :
    ∑ s, x s * tw D v s ≤ a * √(∑ s, x s ^ 2) * √(∑ s, v s ^ 2) := by
  have h1 := h.opnorm (fun i => x (D.J i)) v
  have e1 : ∑ s, x s * tw D v s = ∑ i, ∑ j, x (D.J i) * D.Kmat i j * v j := by
    calc ∑ s, x s * tw D v s = ∑ i, x (D.J i) * tw D v (D.J i) :=
          (sum_J D (fun s => x s * tw D v s)).symm
      _ = ∑ i, ∑ j, x (D.J i) * D.Kmat i j * v j := by
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [tw, D.J_invol, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by ring
  have e2 : ∑ i, x (D.J i) ^ 2 = ∑ s, x s ^ 2 := sum_J D (fun s => x s ^ 2)
  rw [e1]
  rw [e2] at h1
  exact h1

/-- `‖A v‖ ≤ a‖v‖`. -/
theorem tw_norm_le {a E : ℝ} (h : D.M1Hyp a E) (v : Name → ℝ) :
    √(∑ s, tw D v s ^ 2) ≤ a * √(∑ s, v s ^ 2) := by
  have h1 := tw_bilin D h (tw D v) v
  have hr2 : √(∑ s, tw D v s ^ 2) ^ 2 = ∑ s, tw D v s ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have e : ∑ s, tw D v s * tw D v s = √(∑ s, tw D v s ^ 2) ^ 2 := by
    rw [hr2]
    exact Finset.sum_congr rfl fun s _ => by ring
  rw [e] at h1
  have hr0 : 0 ≤ √(∑ s, tw D v s ^ 2) := Real.sqrt_nonneg _
  have hq0 : 0 ≤ √(∑ s, v s ^ 2) := Real.sqrt_nonneg _
  have ha0 := h.ha0
  rcases hr0.eq_or_lt with h0 | h0
  · rw [← h0]
    positivity
  · nlinarith

/-- The size bound for solutions of `d = b + A d`: `‖d‖ ≤ 2‖b‖` (`a ≤ 1/2`). -/
theorem sol_norm_le {a E : ℝ} (h : D.M1Hyp a E) (b d : Name → ℝ)
    (hd : ∀ s, d s = b s + tw D d s) :
    √(∑ s, d s ^ 2) ≤ 2 * √(∑ s, b s ^ 2) := by
  have hCS := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ d b
  have hB := tw_bilin D h d d
  have e : ∑ s, d s ^ 2 = ∑ s, d s * b s + ∑ s, d s * tw D d s := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    calc d s ^ 2 = d s * d s := sq _
      _ = d s * (b s + tw D d s) := by rw [← hd s]
      _ = d s * b s + d s * tw D d s := by ring
  have hr2 : √(∑ s, d s ^ 2) ^ 2 = ∑ s, d s ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hr0 : 0 ≤ √(∑ s, d s ^ 2) := Real.sqrt_nonneg _
  have hb0 : 0 ≤ √(∑ s, b s ^ 2) := Real.sqrt_nonneg _
  have ha := h.ha
  -- `r² ≤ r β + a r²`
  have key : √(∑ s, d s ^ 2) ^ 2 ≤ √(∑ s, d s ^ 2) * √(∑ s, b s ^ 2) +
      a * √(∑ s, d s ^ 2) * √(∑ s, d s ^ 2) := by
    rw [hr2]
    calc ∑ s, d s ^ 2 = ∑ s, d s * b s + ∑ s, d s * tw D d s := e
      _ ≤ _ := add_le_add hCS hB
  rcases hr0.eq_or_lt with h0 | h0
  · rw [← h0]
    positivity
  · nlinarith [mul_nonneg (sub_nonneg.2 ha) (sq_nonneg (√(∑ s, d s ^ 2)))]

/-- The squared size bound: `‖d‖² ≤ 4‖b‖²`. -/
theorem sol_sq_le {a E : ℝ} (h : D.M1Hyp a E) (b d : Name → ℝ)
    (hd : ∀ s, d s = b s + tw D d s) :
    ∑ s, d s ^ 2 ≤ 4 * ∑ s, b s ^ 2 := by
  have h1 := pow_le_pow_left₀ (Real.sqrt_nonneg _) (sol_norm_le D h b d hd) 2
  rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at h1
  linarith

/-- Positivity: a solution of `d = b + A d` with `b ≥ 0` is nonnegative (`K ≥ 0`, `a < 1`). -/
theorem sol_nonneg {a E : ℝ} (h : D.M1Hyp a E) (b d : Name → ℝ) (hb : ∀ s, 0 ≤ b s)
    (hd : ∀ s, d s = b s + tw D d s) (s₀ : Name) : 0 ≤ d s₀ := by
  -- the negative part
  set v : Name → ℝ := fun s => max (-d s) 0 with hv
  have hv0 : ∀ s, 0 ≤ v s := fun s => le_max_right _ _
  have hvd : ∀ s, -d s ≤ v s := fun s => le_max_left _ _
  have hle : ∀ s, v s ≤ tw D v s := by
    intro s
    have htw0 : 0 ≤ tw D v s :=
      Finset.sum_nonneg fun y _ => mul_nonneg (Kmat_nonneg D _ _) (hv0 y)
    rcases le_or_gt 0 (d s) with hs | hs
    · have : v s = 0 := max_eq_right (by linarith)
      rw [this]
      exact htw0
    · have hvs : v s = -d s := max_eq_left (by linarith)
      have hneg : -tw D d s ≤ tw D v s := by
        unfold tw
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_le_sum fun y _ => ?_
        have := mul_le_mul_of_nonneg_left (hvd y) (Kmat_nonneg D (D.J s) y)
        linarith
      rw [hvs, hd s]
      linarith [hb s]
  have hV0 : 0 ≤ ∑ s, v s ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h1 : ∑ s, v s ^ 2 ≤ ∑ s, v s * tw D v s := Finset.sum_le_sum fun s _ => by
    rw [sq]
    exact mul_le_mul_of_nonneg_left (hle s) (hv0 s)
  have h2 := tw_bilin D h v v
  have hq : a * √(∑ s, v s ^ 2) * √(∑ s, v s ^ 2) = a * ∑ s, v s ^ 2 := by
    rw [mul_assoc, Real.mul_self_sqrt hV0]
  have ha := h.ha
  have hV : ∑ s, v s ^ 2 = 0 := by nlinarith
  have hsq := (Finset.sum_eq_zero_iff_of_nonneg fun s _ => sq_nonneg (v s)).1 hV s₀
    (Finset.mem_univ s₀)
  have hvs : v s₀ = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 hsq
  linarith [hvd s₀]

/-- The linear map `v ↦ v − A v`. -/
noncomputable def resMap : (Name → ℝ) →ₗ[ℝ] (Name → ℝ) where
  toFun d s := d s - tw D d s
  map_add' d d' := by
    funext s
    simp only [tw, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    ring
  map_smul' c d := by
    funext s
    simp only [tw, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [mul_sub, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun y _ => by ring

/-- **Solutions exist**: for every `b`, some `d` solves `d = b + A d` (`a ≤ 1/2`). -/
theorem exists_sol {a E : ℝ} (h : D.M1Hyp a E) (b : Name → ℝ) :
    ∃ d : Name → ℝ, ∀ s, d s = b s + tw D d s := by
  have hinj : Function.Injective (resMap D) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro d hd
    have hfix : ∀ s, d s = (fun _ => (0 : ℝ)) s + tw D d s := by
      intro s
      have := congrFun hd s
      simp only [resMap, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at this
      simp only
      linarith
    have h1 := sol_norm_le D h (fun _ => 0) d hfix
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero,
      Real.sqrt_zero, mul_zero] at h1
    have h2 : ∑ s, d s ^ 2 = 0 := by
      have := Real.sqrt_eq_zero'.1 (le_antisymm h1 (Real.sqrt_nonneg _))
      exact le_antisymm this (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    funext s
    have hsq := (Finset.sum_eq_zero_iff_of_nonneg fun s _ => sq_nonneg (d s)).1 h2 s
      (Finset.mem_univ s)
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 hsq
  obtain ⟨d, hd⟩ := LinearMap.injective_iff_surjective.mp hinj b
  refine ⟨d, fun s => ?_⟩
  have := congrFun hd s
  simp only [resMap, LinearMap.coe_mk, AddHom.coe_mk] at this
  linarith

end N_m2_super

namespace TieData

variable {Name Comp : Type*} [Fintype Name] [DecidableEq Name] [Fintype Comp] [DecidableEq Comp]
variable (D : TieData Name Comp)

set_option linter.unusedSectionVars false in
open N_m2_super in
/-- **Node M2-SUPER** (template signature; `ties.md` §1: "Thus `‖u‖₂ ≤ a√ℰ/(1−a)`,
`‖D‖ ≤ (1−a)^{-1}`."): under (M1) there are nonnegative supersolutions `u ≥ Jg + JKu`,
`Dm ≥ JKJ + JK·Dm` with `‖u‖² ≤ 4a²ℰ`, `gᵀu ≤ 2a²ℰ`, `uᵀKu ≤ 4a³ℰ`, `Σ K∘Dm ≤ 2a²ℰ` and
`vᵀ Dm w ≤ 2a‖v‖‖w‖`. -/
theorem m2_super_node (a E : ℝ) (h : D.M1Hyp a E) :
    ∃ (u : Name → ℝ) (Dm : Name → Name → ℝ), (∀ x, 0 ≤ u x) ∧ (∀ x y, 0 ≤ Dm x y) ∧
      (∀ s, D.gVec (D.J s) + ∑ y, D.Kmat (D.J s) y * u y ≤ u s) ∧
      (∀ s t, D.Kmat (D.J s) (D.J t) + ∑ y, D.Kmat (D.J s) y * Dm y t ≤ Dm s t) ∧
      ∑ x, u x ^ 2 ≤ 4 * a ^ 2 * E ∧
      ∑ x, D.gVec x * u x ≤ 2 * a ^ 2 * E ∧
      ∑ x, ∑ y, D.Kmat x y * (u x * u y) ≤ 4 * a ^ 3 * E ∧
      ∑ x, ∑ y, D.Kmat x y * Dm x y ≤ 2 * a ^ 2 * E ∧
      ∀ v w : Name → ℝ, ∑ s, ∑ t, v s * Dm s t * w t ≤
        2 * a * Real.sqrt (∑ s, v s ^ 2) * Real.sqrt (∑ t, w t ^ 2) := by
  have ha0 := h.ha0
  have ha := h.ha
  have hE : 0 ≤ E := le_trans zero_le_one h.hE
  -- `u = Jg + A u`
  obtain ⟨u, hu⟩ := exists_sol D h (fun s => D.gVec (D.J s))
  -- the columns `d_t = (JKJ)_{·t} + A d_t`
  have hcol : ∀ t, ∃ d : Name → ℝ, ∀ s, d s = D.Kmat (D.J s) (D.J t) + tw D d s :=
    fun t => exists_sol D h (fun s => D.Kmat (D.J s) (D.J t))
  choose dc hdc using hcol
  -- norms of `g` and `u`
  have hG0 : 0 ≤ ∑ x, D.gVec x ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hU0 : 0 ≤ ∑ x, u x ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hgJ : ∑ s, D.gVec (D.J s) ^ 2 = ∑ x, D.gVec x ^ 2 := sum_J D (fun x => D.gVec x ^ 2)
  have hun : √(∑ x, u x ^ 2) ≤ 2 * √(∑ x, D.gVec x ^ 2) := by
    have := sol_norm_le D h _ u hu
    rwa [hgJ] at this
  have hu2 : ∑ x, u x ^ 2 ≤ 4 * ∑ x, D.gVec x ^ 2 := by
    have := sol_sq_le D h _ u hu
    rwa [hgJ] at this
  refine ⟨u, fun s t => dc t s, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- `u ≥ 0`
    exact fun x => sol_nonneg D h _ u (fun s => gVec_nonneg D _) hu x
  · -- `Dm ≥ 0`
    exact fun x y => sol_nonneg D h _ (dc y) (fun s => Kmat_nonneg D _ _) (hdc y) x
  · -- the supersolution inequality for `u` (an equality)
    intro s
    exact le_of_eq (hu s).symm
  · -- the supersolution inequality for `Dm` (an equality, column by column)
    intro s t
    exact le_of_eq (hdc t s).symm
  · -- `‖u‖² ≤ 4a²ℰ`
    linarith [h.class2]
  · -- `gᵀu ≤ ‖g‖‖u‖ ≤ 2‖g‖² ≤ 2a²ℰ`
    have hCS := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ D.gVec u
    have hg0 : 0 ≤ √(∑ x, D.gVec x ^ 2) := Real.sqrt_nonneg _
    have hgg : √(∑ x, D.gVec x ^ 2) * √(∑ x, D.gVec x ^ 2) = ∑ x, D.gVec x ^ 2 :=
      Real.mul_self_sqrt hG0
    calc ∑ x, D.gVec x * u x ≤ √(∑ x, D.gVec x ^ 2) * √(∑ x, u x ^ 2) := hCS
      _ ≤ √(∑ x, D.gVec x ^ 2) * (2 * √(∑ x, D.gVec x ^ 2)) :=
          mul_le_mul_of_nonneg_left hun hg0
      _ = 2 * (√(∑ x, D.gVec x ^ 2) * √(∑ x, D.gVec x ^ 2)) := by ring
      _ = 2 * ∑ x, D.gVec x ^ 2 := by rw [hgg]
      _ ≤ 2 * a ^ 2 * E := by linarith [h.class2]
  · -- `uᵀKu ≤ a‖u‖² ≤ 4a³ℰ`
    have h1 := h.opnorm u u
    have e : ∑ x, ∑ y, D.Kmat x y * (u x * u y) = ∑ i, ∑ j, u i * D.Kmat i j * u j :=
      Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
    have hq : a * √(∑ x, u x ^ 2) * √(∑ x, u x ^ 2) = a * ∑ x, u x ^ 2 := by
      rw [mul_assoc, Real.mul_self_sqrt hU0]
    rw [e]
    have h2 : a * ∑ x, u x ^ 2 ≤ a * (4 * (a ^ 2 * E)) :=
      mul_le_mul_of_nonneg_left (by linarith [h.class2]) ha0.le
    nlinarith
  · -- `Σ K∘Dm ≤ 2‖K‖²_HS ≤ 2a²ℰ`
    show ∑ x, ∑ y, D.Kmat x y * dc y x ≤ 2 * a ^ 2 * E
    have hcolb : ∀ y, ∑ x, D.Kmat x y * dc y x ≤
        ∑ x, D.Kmat x y ^ 2 + ∑ x, D.Kmat x (D.J y) ^ 2 := by
      intro y
      have hCS := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun x => D.Kmat x y) (dc y)
      have hs := sol_norm_le D h _ (dc y) (hdc y)
      have e : ∑ s, D.Kmat (D.J s) (D.J y) ^ 2 = ∑ x, D.Kmat x (D.J y) ^ 2 :=
        sum_J D (fun x => D.Kmat x (D.J y) ^ 2)
      rw [e] at hs
      have hp2 : √(∑ x, D.Kmat x y ^ 2) ^ 2 = ∑ x, D.Kmat x y ^ 2 :=
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      have hq2 : √(∑ x, D.Kmat x (D.J y) ^ 2) ^ 2 = ∑ x, D.Kmat x (D.J y) ^ 2 :=
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      have hp0 : 0 ≤ √(∑ x, D.Kmat x y ^ 2) := Real.sqrt_nonneg _
      calc ∑ x, D.Kmat x y * dc y x
          ≤ √(∑ x, D.Kmat x y ^ 2) * √(∑ x, dc y x ^ 2) := hCS
        _ ≤ √(∑ x, D.Kmat x y ^ 2) * (2 * √(∑ x, D.Kmat x (D.J y) ^ 2)) :=
            mul_le_mul_of_nonneg_left hs hp0
        _ ≤ √(∑ x, D.Kmat x y ^ 2) ^ 2 + √(∑ x, D.Kmat x (D.J y) ^ 2) ^ 2 := by
            nlinarith [sq_nonneg (√(∑ x, D.Kmat x y ^ 2) - √(∑ x, D.Kmat x (D.J y) ^ 2))]
        _ = ∑ x, D.Kmat x y ^ 2 + ∑ x, D.Kmat x (D.J y) ^ 2 := by rw [hp2, hq2]
    have e1 : ∑ y, ∑ x, D.Kmat x (D.J y) ^ 2 = ∑ y, ∑ x, D.Kmat x y ^ 2 :=
      sum_J D (fun y => ∑ x, D.Kmat x y ^ 2)
    have e2 : ∑ y, ∑ x, D.Kmat x y ^ 2 = ∑ x, ∑ y, D.Kmat x y ^ 2 := Finset.sum_comm
    calc ∑ x, ∑ y, D.Kmat x y * dc y x = ∑ y, ∑ x, D.Kmat x y * dc y x := Finset.sum_comm
      _ ≤ ∑ y, (∑ x, D.Kmat x y ^ 2 + ∑ x, D.Kmat x (D.J y) ^ 2) :=
          Finset.sum_le_sum fun y _ => hcolb y
      _ = 2 * ∑ x, ∑ y, D.Kmat x y ^ 2 := by
          rw [Finset.sum_add_distrib, e1, e2]
          ring
      _ ≤ 2 * a ^ 2 * E := by linarith [h.hs]
  · -- `vᵀ Dm w ≤ 2a‖v‖‖w‖`: `z = Dm w` solves `z = A(w∘J) + A z`
    intro v w
    show ∑ s, ∑ t, v s * dc t s * w t ≤ 2 * a * √(∑ s, v s ^ 2) * √(∑ t, w t ^ 2)
    set z : Name → ℝ := fun s => ∑ t, dc t s * w t with hz
    set bw : Name → ℝ := fun s => tw D (fun t => w (D.J t)) s with hbw
    have hzeq : ∀ s, z s = bw s + tw D z s := by
      intro s
      have eb : bw s = ∑ t, D.Kmat (D.J s) (D.J t) * w t := by
        simp only [hbw, tw]
        calc ∑ y, D.Kmat (D.J s) y * w (D.J y)
            = ∑ t, D.Kmat (D.J s) (D.J t) * w (D.J (D.J t)) :=
              (sum_J D (fun y => D.Kmat (D.J s) y * w (D.J y))).symm
          _ = ∑ t, D.Kmat (D.J s) (D.J t) * w t := by simp only [D.J_invol]
      rw [eb]
      simp only [hz, tw]
      calc ∑ t, dc t s * w t
          = ∑ t, (D.Kmat (D.J s) (D.J t) + tw D (dc t) s) * w t :=
            Finset.sum_congr rfl fun t _ => by rw [← hdc t s]
        _ = ∑ t, D.Kmat (D.J s) (D.J t) * w t +
              ∑ y, D.Kmat (D.J s) y * ∑ t, dc t y * w t := by
            simp only [tw, add_mul, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
            congr 1
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun t _ => by ring
    have hzn : √(∑ s, z s ^ 2) ≤ 2 * √(∑ s, bw s ^ 2) := sol_norm_le D h bw z hzeq
    have hbn : √(∑ s, bw s ^ 2) ≤ a * √(∑ t, w t ^ 2) := by
      have := tw_norm_le D h (fun t => w (D.J t))
      have ew : ∑ t, w (D.J t) ^ 2 = ∑ t, w t ^ 2 := sum_J D (fun t => w t ^ 2)
      rw [ew] at this
      exact this
    have hCS := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ v z
    have e : ∑ s, ∑ t, v s * dc t s * w t = ∑ s, v s * z s := by
      refine Finset.sum_congr rfl fun s _ => ?_
      simp only [hz, Finset.mul_sum]
      exact Finset.sum_congr rfl fun t _ => by ring
    have hv0 : 0 ≤ √(∑ s, v s ^ 2) := Real.sqrt_nonneg _
    rw [e]
    calc ∑ s, v s * z s ≤ √(∑ s, v s ^ 2) * √(∑ s, z s ^ 2) := hCS
      _ ≤ √(∑ s, v s ^ 2) * (2 * (a * √(∑ t, w t ^ 2))) :=
          mul_le_mul_of_nonneg_left (hzn.trans (by linarith)) hv0
      _ = 2 * a * √(∑ s, v s ^ 2) * √(∑ t, w t ^ 2) := by ring

/-- **Node M2-SUPER**, frozen statement (`SCCubeTies.lean:104`, verbatim). -/
theorem m2_super_proof (a E : ℝ) (h : D.M1Hyp a E) :
    ∃ (u : Name → ℝ) (Dm : Name → Name → ℝ), (∀ x, 0 ≤ u x) ∧ (∀ x y, 0 ≤ Dm x y) ∧
      (∀ s, D.gVec (D.J s) + ∑ y, D.Kmat (D.J s) y * u y ≤ u s) ∧
      (∀ s t, D.Kmat (D.J s) (D.J t) + ∑ y, D.Kmat (D.J s) y * Dm y t ≤ Dm s t) ∧
      ∑ x, u x ^ 2 ≤ 4 * a ^ 2 * E ∧
      ∑ x, D.gVec x * u x ≤ 2 * a ^ 2 * E ∧
      ∑ x, ∑ y, D.Kmat x y * (u x * u y) ≤ 4 * a ^ 3 * E ∧
      ∑ x, ∑ y, D.Kmat x y * Dm x y ≤ 2 * a ^ 2 * E ∧
      ∀ v w : Name → ℝ, ∑ s, ∑ t, v s * Dm s t * w t ≤
        2 * a * Real.sqrt (∑ s, v s ^ 2) * Real.sqrt (∑ t, w t ^ 2) :=
  D.m2_super_node a E h

end TieData

end CritFPTAS.SCCube
