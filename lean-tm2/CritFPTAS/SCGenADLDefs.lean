import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Order.Chebyshev

/-!
# SCGEN: ADL definitions and proved nodes (sorry-free; v1 split)

Obligation `sngen`, generic shared node **ADL** = merge M-16. Design log: `reports/SCGEN-design.md`
(§11 statement review, §12 parallel plan).

This module holds the definitions of ADL (`Diagram`, `Diagram.Pos`, `Closed`, `Periodic`,
`labelsOn`, `massOn`, `FwdBd`, `cycMass`) and its proved nodes and targets (`mem_labelsOn`,
`massOn_leaf`, `exists_leaf`, `adl_schur`, `adl_tree`, `adl_l2_le`, `adl_group`, `adl_count`), all
moved **verbatim** from the round-0 module `SCGenADL.lean` (pre-v1 copy
`frozen/sngen-v0/pre-v1/SCGenADL.lean`), plus one **new** definition of the v1 statement review:
`Diagram.pin` (the label of one vertex held fixed, geometry §3 "`F_v(λ_v)` … the sum with that label
held fixed").  The open nodes and the remaining targets are in the template `SCGenADL.lean`.
Sources and the generic form: see the docstring of `SCGenADL.lean`.

Reused: Mathlib `Fintype.piFinset`, `finRotate`, `Real.sqrt`, `Real.pow_div_factorial_le_exp`,
`Finset.sum_mul_sq_le_sq_mul_sq`; the proof pattern of `CritFPTAS.schur_bound`
(`IntegT14A2.lean:323`) for `adl_schur`.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace CritFPTAS.SCGen

open Finset

/-- A positive diagram: one outgoing arrow `π v` per vertex, label measures `μ v`, arrow kernels
`A v ℓ ℓ′` between the label `ℓ` of `v` and the label `ℓ′` of `π v`. -/
structure Diagram (ι Λ : Type*) where
  π : ι → ι
  μ : ι → Λ → ℝ
  A : ι → Λ → Λ → ℝ

variable {ι Λ : Type*} [Fintype ι] [DecidableEq ι] [Fintype Λ] [DecidableEq Λ]

namespace Diagram

variable (D : Diagram ι Λ)

/-- Nonnegativity of measures and kernels. -/
def Pos : Prop := (∀ v ℓ, 0 ≤ D.μ v ℓ) ∧ ∀ v ℓ ℓ', 0 ≤ D.A v ℓ ℓ'

/-- `T` is closed under the arrows. -/
def Closed (T : Finset ι) : Prop := ∀ v ∈ T, D.π v ∈ T

/-- `v` lies on a cycle of the functional digraph. -/
def Periodic (v : ι) : Prop := ∃ n, 0 < n ∧ D.π^[n] v = v

/-- Labelings supported on `T` (frozen at `ℓ₀` off `T`). -/
def labelsOn (ℓ₀ : Λ) (T : Finset ι) : Finset (ι → Λ) :=
  Fintype.piFinset fun v => if v ∈ T then univ else {ℓ₀}

/-- Positive mass of the subdiagram on `T`: `Σ_ℓ ∏_{v ∈ T} μ_v(ℓ_v) A_v(ℓ_v, ℓ_{π v})`. -/
def massOn (ℓ₀ : Λ) (T : Finset ι) : ℝ :=
  ∑ ℓ ∈ labelsOn ℓ₀ T, ∏ v ∈ T, D.μ v (ℓ v) * D.A v (ℓ v) (ℓ (D.π v))

/-- (G4) first bound at `v`: `sup_{ℓ′} Σ_ℓ μ_v(ℓ) A_v(ℓ, ℓ′) ≤ a`. -/
def FwdBd (v : ι) (a : ℝ) : Prop := ∀ ℓ', ∑ ℓ, D.μ v ℓ * D.A v ℓ ℓ' ≤ a

/-- **v1 (statement review)**: the diagram with the label of `v` held fixed at `ℓR` (point mass
`μ_v = δ_{ℓR}`).  `(D.pin v ℓR).massOn ℓ₀ T` is the source's `F_v(ℓR)`: geometry §3 "Distinguish
`v`, and let `F_v(λ_v)` be the sum with that label held fixed, integrating every other label and
including all edge tests". -/
def pin (v : ι) (ℓR : Λ) : Diagram ι Λ := { D with μ := Function.update D.μ v (Pi.single ℓR 1) }

end Diagram

/-- Cyclic total of a cycle of `m+2` vertices (arrow `k → k+1`, the last back to `0`). -/
def cycMass {m : ℕ} (μ : Fin (m + 2) → Λ → ℝ) (A : Fin (m + 2) → Λ → Λ → ℝ) : ℝ :=
  ∑ ℓ : Fin (m + 2) → Λ, ∏ k, μ k (ℓ k) * A k (ℓ k) (ℓ (finRotate (m + 2) k))

/-! ## Nodes -/

theorem mem_labelsOn {ℓ₀ : Λ} {T : Finset ι} {ℓ : ι → Λ} :
    ℓ ∈ Diagram.labelsOn ℓ₀ T ↔ ∀ u, u ∉ T → ℓ u = ℓ₀ := by
  unfold Diagram.labelsOn
  rw [Fintype.mem_piFinset]
  refine forall_congr' fun u => ?_
  by_cases hu : u ∈ T <;> simp [hu]

/-- **ADL-LEAF** "Remove every tree … from its leaves upward using the first bound of (G4)":
eliminating a leaf `v` of a closed `T` costs its forward bound. -/
theorem massOn_leaf (D : Diagram ι Λ) (hD : D.Pos) (ℓ₀ : Λ) {T : Finset ι} (hT : D.Closed T)
    {v : ι} (hv : v ∈ T) (hleaf : ∀ u ∈ T, D.π u ≠ v) {a : ℝ} (ha : D.FwdBd v a) :
    D.massOn ℓ₀ T ≤ a * D.massOn ℓ₀ (T.erase v) := by
  classical
  have hπv : D.π v ≠ v := fun h => hleaf v hv h
  set Gr : (ι → Λ) → ℝ := fun ℓ => ∏ u ∈ T.erase v, D.μ u (ℓ u) * D.A u (ℓ u) (ℓ (D.π u))
    with hGr
  have hG : ∀ (ℓ : ι → Λ) (l : Λ), Gr (Function.update ℓ v l) = Gr ℓ := by
    intro ℓ l
    refine prod_congr rfl fun u hu => ?_
    have hu1 : u ≠ v := ne_of_mem_erase hu
    have hu2 : D.π u ≠ v := hleaf u (mem_of_mem_erase hu)
    rw [Function.update_of_ne hu1, Function.update_of_ne hu2]
  have hG0 : ∀ ℓ, 0 ≤ Gr ℓ := fun ℓ => prod_nonneg fun u _ => mul_nonneg (hD.1 _ _) (hD.2 _ _ _)
  have hsplit : D.massOn ℓ₀ T =
      ∑ ℓ ∈ Diagram.labelsOn ℓ₀ T, (D.μ v (ℓ v) * D.A v (ℓ v) (ℓ (D.π v))) * Gr ℓ := by
    unfold Diagram.massOn
    exact sum_congr rfl fun ℓ _ => (mul_prod_erase T _ hv).symm
  have hbij : ∑ ℓ ∈ Diagram.labelsOn ℓ₀ T, (D.μ v (ℓ v) * D.A v (ℓ v) (ℓ (D.π v))) * Gr ℓ =
      ∑ p ∈ Diagram.labelsOn ℓ₀ (T.erase v) ×ˢ (univ : Finset Λ),
        (D.μ v p.2 * D.A v p.2 (p.1 (D.π v))) * Gr p.1 := by
    refine sum_bij' (fun ℓ _ => (Function.update ℓ v ℓ₀, ℓ v))
      (fun p _ => Function.update p.1 v p.2) ?_ ?_ ?_ ?_ ?_
    · intro ℓ hℓ
      rw [mem_product, mem_labelsOn]
      refine ⟨fun u hu => ?_, mem_univ _⟩
      show Function.update ℓ v ℓ₀ u = ℓ₀
      by_cases huv : u = v
      · subst huv; simp
      · rw [Function.update_of_ne huv]
        exact (mem_labelsOn.1 hℓ) u (fun h => hu (mem_erase.2 ⟨huv, h⟩))
    · intro p hp
      rw [mem_product, mem_labelsOn] at hp
      rw [mem_labelsOn]
      intro u hu
      have huv : u ≠ v := fun h => hu (h ▸ hv)
      rw [Function.update_of_ne huv]
      exact hp.1 u (fun h => hu (mem_of_mem_erase h))
    · intro ℓ _
      simp
    · intro p hp
      rw [mem_product, mem_labelsOn] at hp
      have hpv : p.1 v = ℓ₀ := hp.1 v (notMem_erase v T)
      ext1
      · simp only [Function.update_idem]
        rw [← hpv, Function.update_eq_self]
      · simp
    · intro ℓ _
      simp only [Function.update_of_ne hπv]
      rw [hG]
  rw [hsplit, hbij, sum_product]
  unfold Diagram.massOn
  rw [mul_sum]
  refine sum_le_sum fun ℓ' _ => ?_
  have e : ∑ l : Λ, D.μ v l * D.A v l (ℓ' (D.π v)) * Gr ℓ' =
      (∑ l : Λ, D.μ v l * D.A v l (ℓ' (D.π v))) * Gr ℓ' := by rw [sum_mul]
  rw [e]
  exact mul_le_mul_of_nonneg_right (ha _) (hG0 ℓ')

/-- **ADL-ACYCLIC** off the periodic points a closed set has a leaf. -/
theorem exists_leaf (D : Diagram ι Λ) {T C : Finset ι} (hT : D.Closed T) (hC : D.Closed C)
    (hCT : C ⊆ T) (hper : ∀ v ∈ T, D.Periodic v → v ∈ C) (hne : (T \ C).Nonempty) :
    ∃ v ∈ T \ C, ∀ u ∈ T, D.π u ≠ v := by
  by_contra hcon
  push_neg at hcon
  -- every vertex off `C` has a preimage off `C`
  have hpre : ∀ v ∈ T \ C, ∃ u, u ∈ T \ C ∧ D.π u = v := by
    intro v hv
    obtain ⟨u, huT, hu⟩ := hcon v hv
    refine ⟨u, mem_sdiff.2 ⟨huT, fun huC => ?_⟩, hu⟩
    exact (mem_sdiff.1 hv).2 (hu ▸ hC u huC)
  classical
  let pre : ι → ι := fun v => if h : v ∈ T \ C then Classical.choose (hpre v h) else v
  have hpre_mem : ∀ v ∈ T \ C, pre v ∈ T \ C ∧ D.π (pre v) = v := by
    intro v hv
    simp only [pre, dif_pos hv]
    exact Classical.choose_spec (hpre v hv)
  obtain ⟨v₀, hv₀⟩ := hne
  let seq : ℕ → ι := fun k => pre^[k] v₀
  have hseq : ∀ k, seq k ∈ T \ C := by
    intro k
    induction k with
    | zero => exact hv₀
    | succ k ih =>
      show pre^[k + 1] v₀ ∈ T \ C
      rw [Function.iterate_succ_apply']
      exact (hpre_mem _ ih).1
  have hback : ∀ n k, D.π^[n] (seq (k + n)) = seq k := by
    intro n
    induction n with
    | zero => intro k; rfl
    | succ n ih =>
      intro k
      rw [Function.iterate_succ_apply]
      have : D.π (seq (k + (n + 1))) = seq (k + n) := by
        show D.π (pre^[k + n + 1] v₀) = pre^[k + n] v₀
        rw [Function.iterate_succ_apply']
        exact (hpre_mem _ (hseq (k + n))).2
      rw [this, ih]
  obtain ⟨i, j, hij, heq⟩ := Finite.exists_ne_map_eq_of_infinite seq
  rcases Nat.lt_or_gt_of_ne hij with h | h
  · have hp : D.Periodic (seq j) := by
      refine ⟨j - i, by omega, ?_⟩
      have := hback (j - i) i
      rw [show i + (j - i) = j by omega] at this
      rw [this, heq]
    exact (mem_sdiff.1 (hseq j)).2 (hper _ (mem_sdiff.1 (hseq j)).1 hp)
  · have hp : D.Periodic (seq i) := by
      refine ⟨i - j, by omega, ?_⟩
      have := hback (i - j) j
      rw [show j + (i - j) = i by omega] at this
      rw [this, heq]
    exact (mem_sdiff.1 (hseq i)).2 (hper _ (mem_sdiff.1 (hseq i)).1 hp)

/-- **ADL-SCHUR** (G4) ⇒ propagation in `L²` by Schur's test with two constants:
`Σ x(ℓ)μ(ℓ)A(ℓ,ℓ′)μ′(ℓ′)y(ℓ′) ≤ √(ab) ‖x‖_{L²(μ)} ‖y‖_{L²(μ′)}`. -/
theorem adl_schur {Λ' : Type*} [Fintype Λ'] (μ : Λ → ℝ) (μ' : Λ' → ℝ) (A : Λ → Λ' → ℝ)
    (hμ : ∀ ℓ, 0 ≤ μ ℓ) (hμ' : ∀ ℓ, 0 ≤ μ' ℓ) (hA : ∀ ℓ ℓ', 0 ≤ A ℓ ℓ') {a b : ℝ}
    (ha : ∀ ℓ', ∑ ℓ, μ ℓ * A ℓ ℓ' ≤ a) (hb : ∀ ℓ, ∑ ℓ', A ℓ ℓ' * μ' ℓ' ≤ b)
    (x : Λ → ℝ) (y : Λ' → ℝ) (hx : ∀ ℓ, 0 ≤ x ℓ) (hy : ∀ ℓ, 0 ≤ y ℓ) :
    ∑ ℓ, ∑ ℓ', x ℓ * μ ℓ * A ℓ ℓ' * μ' ℓ' * y ℓ' ≤
      Real.sqrt (a * b) * Real.sqrt (∑ ℓ, μ ℓ * x ℓ ^ 2) * Real.sqrt (∑ ℓ', μ' ℓ' * y ℓ' ^ 2) := by
  set w : Λ × Λ' → ℝ := fun p => μ p.1 * A p.1 p.2 * μ' p.2 with hw
  have hw0 : ∀ p, 0 ≤ w p := fun p => mul_nonneg (mul_nonneg (hμ _) (hA _ _)) (hμ' _)
  set X := ∑ ℓ, μ ℓ * x ℓ ^ 2 with hXdef
  set Y := ∑ ℓ', μ' ℓ' * y ℓ' ^ 2 with hYdef
  have hX0 : 0 ≤ X := sum_nonneg fun ℓ _ => mul_nonneg (hμ ℓ) (sq_nonneg _)
  have hY0 : 0 ≤ Y := sum_nonneg fun ℓ _ => mul_nonneg (hμ' ℓ) (sq_nonneg _)
  have hL : ∑ ℓ, ∑ ℓ', x ℓ * μ ℓ * A ℓ ℓ' * μ' ℓ' * y ℓ' =
      ∑ p ∈ (univ : Finset Λ) ×ˢ (univ : Finset Λ'),
        (x p.1 * Real.sqrt (w p)) * (y p.2 * Real.sqrt (w p)) := by
    rw [sum_product]
    refine sum_congr rfl fun ℓ _ => sum_congr rfl fun ℓ' _ => ?_
    have := Real.mul_self_sqrt (hw0 (ℓ, ℓ'))
    calc x ℓ * μ ℓ * A ℓ ℓ' * μ' ℓ' * y ℓ' = x ℓ * w (ℓ, ℓ') * y ℓ' := by simp only [hw]; ring
      _ = x ℓ * (Real.sqrt (w (ℓ, ℓ')) * Real.sqrt (w (ℓ, ℓ'))) * y ℓ' := by rw [this]
      _ = _ := by ring
  have h1 : ∑ p ∈ (univ : Finset Λ) ×ˢ (univ : Finset Λ'), (x p.1 * Real.sqrt (w p)) ^ 2 ≤ b * X := by
    rw [sum_product, hXdef, mul_sum]
    refine sum_le_sum fun ℓ _ => ?_
    have e : ∑ ℓ', (x ℓ * Real.sqrt (w (ℓ, ℓ'))) ^ 2 =
        μ ℓ * x ℓ ^ 2 * ∑ ℓ', A ℓ ℓ' * μ' ℓ' := by
      rw [mul_sum]; refine sum_congr rfl fun ℓ' _ => ?_
      rw [mul_pow, Real.sq_sqrt (hw0 _)]; simp only [hw]; ring
    rw [e]
    have := mul_le_mul_of_nonneg_left (hb ℓ) (mul_nonneg (hμ ℓ) (sq_nonneg (x ℓ)))
    linarith
  have h2 : ∑ p ∈ (univ : Finset Λ) ×ˢ (univ : Finset Λ'), (y p.2 * Real.sqrt (w p)) ^ 2 ≤ a * Y := by
    rw [sum_product, sum_comm, hYdef, mul_sum]
    refine sum_le_sum fun ℓ' _ => ?_
    have e : ∑ ℓ, (y ℓ' * Real.sqrt (w (ℓ, ℓ'))) ^ 2 =
        μ' ℓ' * y ℓ' ^ 2 * ∑ ℓ, μ ℓ * A ℓ ℓ' := by
      rw [mul_sum]; refine sum_congr rfl fun ℓ _ => ?_
      rw [mul_pow, Real.sq_sqrt (hw0 _)]; simp only [hw]; ring
    rw [e]
    have := mul_le_mul_of_nonneg_left (ha ℓ') (mul_nonneg (hμ' ℓ') (sq_nonneg (y ℓ')))
    linarith
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq ((univ : Finset Λ) ×ˢ (univ : Finset Λ'))
    (fun p => x p.1 * Real.sqrt (w p)) (fun p => y p.2 * Real.sqrt (w p))
  have hS0 : 0 ≤ ∑ ℓ, ∑ ℓ', x ℓ * μ ℓ * A ℓ ℓ' * μ' ℓ' * y ℓ' :=
    sum_nonneg fun ℓ _ => sum_nonneg fun ℓ' _ =>
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (hx ℓ) (hμ ℓ)) (hA ℓ ℓ')) (hμ' ℓ')) (hy ℓ')
  have hP1 : 0 ≤ ∑ p ∈ (univ : Finset Λ) ×ˢ (univ : Finset Λ'), (x p.1 * Real.sqrt (w p)) ^ 2 :=
    sum_nonneg fun _ _ => sq_nonneg _
  have hP2 : 0 ≤ ∑ p ∈ (univ : Finset Λ) ×ˢ (univ : Finset Λ'), (y p.2 * Real.sqrt (w p)) ^ 2 :=
    sum_nonneg fun _ _ => sq_nonneg _
  rw [← hL] at hcs
  have hsq : (∑ ℓ, ∑ ℓ', x ℓ * μ ℓ * A ℓ ℓ' * μ' ℓ' * y ℓ') ^ 2 ≤ (a * b) * (X * Y) := by
    calc _ ≤ _ := hcs
      _ ≤ (b * X) * (a * Y) := mul_le_mul h1 h2 hP2 (le_trans hP1 h1)
      _ = (a * b) * (X * Y) := by ring
  rw [mul_assoc, ← Real.sqrt_mul hX0, ← Real.sqrt_mul' _ (mul_nonneg hX0 hY0)]
  exact Real.le_sqrt_of_sq_le hsq

/-! ## Targets (proved) -/

/-- **ADL-TREE** (geometry §3, "Remove every tree … from its leaves upward using the first bound of
(G4)"; (G10) `d^{−γ M_off}`): for closed `C ⊆ T` containing every periodic point of `T`, with forward
bounds `a_v` off `C`, `mass(T) ≤ (∏_{v ∈ T∖C} a_v) · mass(C)`. -/
theorem adl_tree (D : Diagram ι Λ) (hD : D.Pos) (ℓ₀ : Λ) {T C : Finset ι} (hT : D.Closed T)
    (hC : D.Closed C) (hCT : C ⊆ T) (hper : ∀ v ∈ T, D.Periodic v → v ∈ C) (a : ι → ℝ)
    (ha : ∀ v ∈ T \ C, D.FwdBd v (a v)) :
    D.massOn ℓ₀ T ≤ (∏ v ∈ T \ C, a v) * D.massOn ℓ₀ C := by
  induction h : (T \ C).card generalizing T with
  | zero =>
    have hTC : T = C := by
      have : T \ C = ∅ := card_eq_zero.1 h
      exact le_antisymm (sdiff_eq_empty_iff_subset.1 this) hCT
    subst hTC
    simp
  | succ n ih =>
    obtain ⟨v, hvTC, hleaf⟩ := exists_leaf D hT hC hCT hper (card_pos.1 (by omega))
    have hvT : v ∈ T := (mem_sdiff.1 hvTC).1
    have hvC : v ∉ C := (mem_sdiff.1 hvTC).2
    have hT' : D.Closed (T.erase v) := by
      intro u hu
      have huT := mem_of_mem_erase hu
      exact mem_erase.2 ⟨hleaf u huT, hT u huT⟩
    have hCT' : C ⊆ T.erase v := fun u hu => mem_erase.2 ⟨fun h => hvC (h ▸ hu), hCT hu⟩
    have hper' : ∀ u ∈ T.erase v, D.Periodic u → u ∈ C := fun u hu => hper u (mem_of_mem_erase hu)
    have hsd : T.erase v \ C = (T \ C).erase v := by
      ext u; simp only [mem_sdiff, mem_erase]; tauto
    have hcard : (T.erase v \ C).card = n := by
      rw [hsd, card_erase_of_mem hvTC, h]; rfl
    have ha' : ∀ u ∈ T.erase v \ C, D.FwdBd u (a u) := fun u hu => ha u (by
      rw [hsd] at hu; exact mem_of_mem_erase hu)
    have ih' := ih hT' hCT' hper' ha' hcard
    have hleafb := massOn_leaf D hD ℓ₀ hT hvT hleaf (ha v hvTC)
    have hav : 0 ≤ a v := by
      obtain ⟨ℓ'⟩ : Nonempty Λ := ⟨ℓ₀⟩
      exact le_trans (sum_nonneg fun ℓ _ => mul_nonneg (hD.1 v ℓ) (hD.2 v ℓ ℓ')) (ha v hvTC ℓ')
    calc D.massOn ℓ₀ T ≤ a v * D.massOn ℓ₀ (T.erase v) := hleafb
      _ ≤ a v * ((∏ u ∈ T.erase v \ C, a u) * D.massOn ℓ₀ C) :=
          mul_le_mul_of_nonneg_left ih' hav
      _ = (∏ u ∈ T \ C, a u) * D.massOn ℓ₀ C := by
          rw [hsd, ← mul_assoc, mul_prod_erase _ _ hvTC]

/-- **ADL-L2** (G6) "Multiplication by the supremum": `‖F‖²_{L²(μ)} ≤ ‖F‖_∞ ‖F‖_{L¹(μ)}`. -/
theorem adl_l2_le (μ F : Λ → ℝ) (hμ : ∀ ℓ, 0 ≤ μ ℓ) (hF : ∀ ℓ, 0 ≤ F ℓ) {S : ℝ}
    (hS : ∀ ℓ, F ℓ ≤ S) : ∑ ℓ, μ ℓ * F ℓ ^ 2 ≤ S * ∑ ℓ, μ ℓ * F ℓ := by
  rw [mul_sum]
  refine sum_le_sum fun ℓ _ => ?_
  have := mul_le_mul_of_nonneg_left (hS ℓ) (mul_nonneg (hμ ℓ) (hF ℓ))
  nlinarith

/-- **ADL-GROUP** (G8) "the nonnegative group integrals at a pivot sum to f(i)": for nonnegative
group masses `g` and a pivot map `piv`, `Σ_g g² ≤ Σ_i (Σ_{piv g = i} g)²`; hence with reference mass
`d^{−t}` per group and density `d^t g`, `‖F̂‖² ≤ d^t Σ_i f(i)²`. -/
theorem adl_group {γ κ : Type*} [Fintype γ] [Fintype κ] [DecidableEq κ] (g : γ → ℝ)
    (hg : ∀ x, 0 ≤ g x) (piv : γ → κ) (t : ℝ) (ht : 0 ≤ t) :
    ∑ x, t⁻¹ * (t * g x) ^ 2 ≤ t * ∑ i, (∑ x ∈ univ.filter (fun x => piv x = i), g x) ^ 2 := by
  have hfib : ∑ x, g x ^ 2 ≤ ∑ i, (∑ x ∈ univ.filter (fun x => piv x = i), g x) ^ 2 := by
    rw [← sum_fiberwise univ piv (fun x => g x ^ 2)]
    refine sum_le_sum fun i _ => ?_
    exact sum_sq_le_sq_sum_of_nonneg fun x _ => hg x
  rcases ht.eq_or_lt with h0 | hpos
  · subst h0; simp
  · have e : ∑ x, t⁻¹ * (t * g x) ^ 2 = t * ∑ x, g x ^ 2 := by
      rw [mul_sum]; exact sum_congr rfl fun x _ => by field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_left hfib hpos.le

/-- **ADL-COUNT** (geometry §5): `[C(1+m+h)]^q/q! ≤ (C/ε)^q e^{ε(1+m+h)}` for `C, ε > 0`,
`1+m+h ≥ 0`. -/
theorem adl_count {C ε x : ℝ} (hC : 0 < C) (hε : 0 < ε) (hx : 0 ≤ x) (q : ℕ) :
    (C * x) ^ q / (q.factorial : ℝ) ≤ (C / ε) ^ q * Real.exp (ε * x) := by
  have h := Real.pow_div_factorial_le_exp (ε * x) (mul_nonneg hε.le hx) q
  have e : (C * x) ^ q / (q.factorial : ℝ) = (C / ε) ^ q * ((ε * x) ^ q / (q.factorial : ℝ)) := by
    rw [mul_div_assoc', ← mul_pow]
    congr 2
    field_simp
  rw [e]
  exact mul_le_mul_of_nonneg_left h (by positivity)

end CritFPTAS.SCGen
