import CritFPTAS.SCCubeDefsDet
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# SNCUBE node K10-PHASE (`k10_phase`), round 1

Workstream `sncube`; design log `reports/SCCUBE-design.md` §10.2 row 7 and §10.3 hint 7.
Frozen statement: `SCCubeDet.lean:211` (`CritFPTAS.SCCube.k10_phase`). Proved here as
`k10_phase_node` with the template signature of `frozen-snapshots/sncube/plan/SCCubeNodeTemplates.lean`
(the frozen binders of `k10_phase`, plus the `may_assume` nodes `det_diag_add` at `n = ↥J'`,
`R = ℂ` and `rho_moment` at the same law as explicit hypotheses `h_det`, `h_rho`), and restated
with the same type as `k10_phase_proof`.

Source (`proof/projection.md:163`): "Split off fixed points of its permutation as diagonal terms. In
the expectation one may multiply every used output by its `ρ_q`, allowing diagonal terms to choose
coordinates freely, since any repetition has expectation zero. Summing the fixed points into their
individual `Y_i`'s gives `Y'_i`, and the remaining permutation has no fixed points."

## Proof outline

1. `k10Sum_eq` (pointwise in `ρ`): expand `∏_{I∖J} (Y_i + Z_i)` (`Finset.prod_add`) and reindex
   `(J, K ⊆ I∖J) ↦ (J' = J ∪ K, J)` (`sum_powerset_sdiff`), giving
   `k10Sum = Σ_{J'⊆I} ∏_{I∖J'} Y · P_{J'}(ρ)`, `P_{J'} = Σ_{J⊆J'} ∏_{J'∖J} Z · Σ_σ phasedDet`.
2. `P_transfer`: `P_{J'}` is the generic expression `gLHS` over the finite type `n = ↥J'`
   (subsets `J ⊆ J'` ↔ `s : Finset ↥J'`, `Finset.sum_nbij'`; functions on `↥J` ↔ functions on
   `↥s` through `mapEquiv`; determinants by `Matrix.det_submatrix_equiv_self`).
3. `generic` (over any finite type `n`): `E_ρ gLHS = Σ_{σ' : n → Q injective} det[C_i(σ'i,σ'j)]`.
   Pointwise, `gLHS = Σ_s Σ_{σ'} gCoef s σ' · ∏_i ρ(σ' i)` (`gLHS_eq`: `Finset.prod_univ_sum`,
   `Matrix.det_mul_column`, the split `splitEquiv : (n → Q) ≃ (↥s → Q) × (↥sᶜ → Q)`); the
   expectation of the monomial is `[σ' injective]` (`rhoAvg_monomial`, from `h_rho`); on the right,
   `det[C_i(σ'i,σ'j)] = det(diagonal d + B°)` is expanded by `h_det`.
-/

namespace CritFPTAS.SCCube

open Finset

namespace N_k10_phase

/-! ## Linearity of `rhoAvg` and the monomial moments -/

section Avg

variable {Q : Type*} [Fintype Q] [DecidableEq Q]

theorem rhoAvg_sum {K : ℕ} (p : Fin K → ℝ) (W : Fin K → ℂ) {α : Type*} (t : Finset α)
    (G : α → (Q → ℂ) → ℂ) :
    rhoAvg p W (fun ρ => ∑ a ∈ t, G a ρ) = ∑ a ∈ t, rhoAvg p W (G a) := by
  unfold rhoAvg
  simp_rw [Finset.mul_sum]
  exact Finset.sum_comm

theorem rhoAvg_const_mul {K : ℕ} (p : Fin K → ℝ) (W : Fin K → ℂ) (c : ℂ) (G : (Q → ℂ) → ℂ) :
    rhoAvg p W (fun ρ => c * G ρ) = c * rhoAvg p W G := by
  unfold rhoAvg
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by ring

/-- The moment of a monomial `∏_a ρ(f a)` of degree `|α| ≤ N` is `[f injective]` (from the
`rho_moment` instance `h_rho`, with `m_q = #f⁻¹(q)`). -/
theorem rhoAvg_monomial {K N : ℕ} (p : Fin K → ℝ) (W : Fin K → ℂ)
    (h_rho : ∀ m : Q → ℕ, ∑ q, m q ≤ N →
      rhoAvg p W (fun ρ => ∏ q, ρ q ^ m q) = if ∀ q, m q ≤ 1 then 1 else 0)
    {α : Type*} [Fintype α] (f : α → Q) (hα : Fintype.card α ≤ N) :
    rhoAvg p W (fun ρ => ∏ a, ρ (f a)) = if Function.Injective f then 1 else 0 := by
  classical
  set m : Q → ℕ := fun q => (univ.filter (fun a => f a = q)).card with hm
  have hprod : ∀ ρ : Q → ℂ, ∏ a, ρ (f a) = ∏ q, ρ q ^ m q := by
    intro ρ
    rw [← Finset.prod_fiberwise univ f (fun a => ρ (f a))]
    refine Finset.prod_congr rfl fun q _ => ?_
    rw [Finset.prod_congr rfl (fun a ha => by rw [(Finset.mem_filter.1 ha).2]), Finset.prod_const]
  have hsum : ∑ q, m q = Fintype.card α := by
    rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := f) (t := univ)
      (fun a _ => Finset.mem_coe.2 (Finset.mem_univ _))]
  have hiff : (∀ q, m q ≤ 1) ↔ Function.Injective f := by
    constructor
    · intro h a b hab
      exact Finset.card_le_one.1 (h (f a)) a (by simp) b (by simp [hab])
    · intro hf q
      exact Finset.card_le_one.2 fun a ha b hb =>
        hf ((Finset.mem_filter.1 ha).2.trans (Finset.mem_filter.1 hb).2.symm)
  simp_rw [hprod]
  rw [h_rho m (hsum ▸ hα)]
  by_cases h : Function.Injective f
  · rw [if_pos h, if_pos (hiff.2 h)]
  · rw [if_neg h, if_neg (mt hiff.1 h)]

end Avg

/-! ## The generic identity over a finite index type `n` -/

section Generic

variable {Q : Type*} [Fintype Q] [DecidableEq Q]
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The phased (K10) summand at fixed `J'`, written over the finite type `n` (`n = ↥J'`):
`Σ_{s ⊆ n} ∏_{i ∉ s} (Σ_q ρ_q C_i(q,q)) · Σ_{σ : s → Q injective} det[ρ_{σ a} C°_a(σ a, σ b)]`. -/
noncomputable def gLHS (C : n → Q → Q → ℂ) (ρ : Q → ℂ) : ℂ :=
  ∑ s : Finset n, (∏ i ∈ sᶜ, ∑ q, ρ q * C i q q) *
    ∑ σ : s → Q, if Function.Injective σ then
      (Matrix.of fun a b : s => ρ (σ a) * (if σ a = σ b then 0 else C a (σ a) (σ b))).det else 0

/-- The coefficient of the monomial `∏_i ρ(σ' i)` in the `s`-term of `gLHS`. -/
noncomputable def gCoef (C : n → Q → Q → ℂ) (s : Finset n) (σ' : n → Q) : ℂ :=
  (if Function.Injective (fun a : s => σ' a) then 1 else 0) * (∏ i ∈ sᶜ, C i (σ' i) (σ' i)) *
    (Matrix.of fun a b : s => if σ' a = σ' b then 0 else C a (σ' a) (σ' b)).det

/-- Split a function on `n` into its restrictions to `s` and to `sᶜ`. -/
def splitEquiv (s : Finset n) : (n → Q) ≃ ((s → Q) × (↥sᶜ → Q)) where
  toFun f := (fun a => f a, fun a => f a)
  invFun g := fun i => if h : i ∈ s then g.1 ⟨i, h⟩ else g.2 ⟨i, Finset.mem_compl.2 h⟩
  left_inv f := by
    funext i
    by_cases h : i ∈ s <;> simp [h]
  right_inv g := by
    refine Prod.ext (funext fun a => ?_) (funext fun a => ?_)
    · simp [a.2]
    · simp [Finset.mem_compl.1 a.2]

theorem gLHS_eq (C : n → Q → Q → ℂ) (ρ : Q → ℂ) :
    gLHS C ρ = ∑ s : Finset n, ∑ σ' : n → Q, gCoef C s σ' * ∏ i, ρ (σ' i) := by
  unfold gLHS
  refine Finset.sum_congr rfl fun s _ => ?_
  -- expand the diagonal product over `sᶜ` into a sum over `τ : ↥sᶜ → Q`
  have hZ : (∏ i ∈ sᶜ, ∑ q, ρ q * C i q q) =
      ∑ τ : ↥sᶜ → Q, ∏ a : ↥sᶜ, (ρ (τ a) * C a (τ a) (τ a)) := by
    rw [← Finset.prod_coe_sort sᶜ (fun i => ∑ q, ρ q * C i q q), Finset.prod_univ_sum,
      Fintype.piFinset_univ]
  -- pull the phases out of the phased determinant
  have hD : ∀ σ : s → Q,
      (Matrix.of fun a b : s => ρ (σ a) * (if σ a = σ b then 0 else C a (σ a) (σ b))).det =
        (∏ a, ρ (σ a)) *
          (Matrix.of fun a b : s => if σ a = σ b then 0 else C a (σ a) (σ b)).det := by
    intro σ
    have := Matrix.det_mul_column (fun a => ρ (σ a))
      (Matrix.of fun a b : s => if σ a = σ b then 0 else C a (σ a) (σ b))
    simpa only [Matrix.of_apply] using this
  rw [hZ, Finset.sum_mul_sum, Finset.sum_comm, ← Fintype.sum_prod_type']
  symm
  refine Fintype.sum_equiv (splitEquiv s) _ _ fun σ' => ?_
  show _ = (∏ a : ↥sᶜ, (ρ (σ' a) * C a (σ' a) (σ' a))) *
    (if Function.Injective (fun a : s => σ' a) then
      (Matrix.of fun a b : s => ρ (σ' a) * (if σ' a = σ' b then 0 else C a (σ' a) (σ' b))).det
      else 0)
  rw [hD (fun a : s => σ' a)]
  simp only [gCoef]
  have hρ : (∏ a : s, ρ (σ' a)) * (∏ a : ↥sᶜ, ρ (σ' a)) = ∏ i, ρ (σ' i) := by
    rw [Finset.prod_coe_sort s (fun i => ρ (σ' i)), Finset.prod_coe_sort sᶜ (fun i => ρ (σ' i)),
      Finset.prod_mul_prod_compl]
  have hC : ∏ a : ↥sᶜ, (ρ (σ' a) * C a (σ' a) (σ' a)) =
      (∏ a : ↥sᶜ, ρ (σ' a)) * ∏ i ∈ sᶜ, C i (σ' i) (σ' i) := by
    rw [Finset.prod_mul_distrib, Finset.prod_coe_sort sᶜ (fun i => C i (σ' i) (σ' i))]
  rw [hC, ← hρ]
  split_ifs <;> ring

/-- **The generic identity.** Over a finite index type `n`, with the principal-minor expansion
`h_det` (the `det_diag_add` instance at `n`) and the monomial moments `h_mono`,
`E_ρ gLHS = Σ_{σ' injective} det[C_i(σ' i, σ' j)]`. -/
theorem generic (C : n → Q → Q → ℂ) {K : ℕ} (p : Fin K → ℝ) (W : Fin K → ℂ)
    (h_det : ∀ (d : n → ℂ) (A : Matrix n n ℂ),
      (Matrix.diagonal d + A).det =
        ∑ s : Finset n, (∏ i ∈ sᶜ, d i) * (A.submatrix (Subtype.val : s → n) Subtype.val).det)
    (h_mono : ∀ f : n → Q,
      rhoAvg p W (fun ρ => ∏ i, ρ (f i)) = if Function.Injective f then 1 else 0) :
    rhoAvg p W (gLHS C) =
      ∑ σ' : n → Q, if Function.Injective σ' then
        (Matrix.of fun i j => C i (σ' i) (σ' j)).det else 0 := by
  have h1 : rhoAvg p W (gLHS C) = ∑ s : Finset n, ∑ σ' : n → Q,
      gCoef C s σ' * (if Function.Injective σ' then 1 else 0) := by
    rw [show gLHS C = fun ρ => ∑ s : Finset n, ∑ σ' : n → Q, gCoef C s σ' * ∏ i, ρ (σ' i) from
      funext (gLHS_eq C)]
    rw [rhoAvg_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [rhoAvg_sum]
    refine Finset.sum_congr rfl fun σ' _ => ?_
    rw [rhoAvg_const_mul, h_mono]
  rw [h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ' _ => ?_
  by_cases hσ : Function.Injective σ'
  · simp only [if_pos hσ, mul_one]
    have hmat : (Matrix.of fun i j => C i (σ' i) (σ' j)) =
        Matrix.diagonal (fun i => C i (σ' i) (σ' i)) +
          Matrix.of fun i j => if σ' i = σ' j then 0 else C i (σ' i) (σ' j) := by
      ext i j
      by_cases hij : i = j
      · subst hij
        simp
      · have hne : σ' i ≠ σ' j := fun h => hij (hσ h)
        simp [Matrix.diagonal_apply_ne _ hij, hne]
    rw [hmat, h_det]
    refine Finset.sum_congr rfl fun s _ => ?_
    have hinj : Function.Injective (fun a : s => σ' a) := hσ.comp Subtype.val_injective
    simp only [gCoef, if_pos hinj, one_mul]
    rfl
  · simp only [if_neg hσ, mul_zero, Finset.sum_const_zero]

end Generic

/-! ## Reindexing over `ι` -/

section Outer

variable {Q ι : Type*} [Fintype Q] [DecidableEq Q] [DecidableEq ι]

/-- Pairs `(J ⊆ I, K ⊆ I ∖ J)` are pairs `(J' ⊆ I, J ⊆ J')` via `J' = J ∪ K`, `K = J' ∖ J`. -/
theorem sum_powerset_sdiff {M : Type*} [AddCommMonoid M] (I : Finset ι)
    (F : Finset ι → Finset ι → M) :
    ∑ J ∈ I.powerset, ∑ K ∈ (I \ J).powerset, F J K =
      ∑ J' ∈ I.powerset, ∑ J ∈ J'.powerset, F J (J' \ J) := by
  have step : ∀ J ∈ I.powerset, ∑ K ∈ (I \ J).powerset, F J K =
      ∑ J' ∈ I.powerset.filter (J ⊆ ·), F J (J' \ J) := by
    intro J hJ
    rw [Finset.mem_powerset] at hJ
    refine Finset.sum_nbij' (fun K => J ∪ K) (fun J' => J' \ J) ?_ ?_ ?_ ?_ ?_
    · intro K hK
      rw [Finset.mem_powerset] at hK
      simp only [Finset.mem_filter, Finset.mem_powerset]
      exact ⟨Finset.union_subset hJ (hK.trans Finset.sdiff_subset), Finset.subset_union_left⟩
    · intro J' hJ'
      simp only [Finset.mem_filter, Finset.mem_powerset] at hJ'
      simp only [Finset.mem_powerset]
      exact Finset.sdiff_subset_sdiff hJ'.1 le_rfl
    · intro K hK
      rw [Finset.mem_powerset] at hK
      exact Finset.union_sdiff_cancel_left (Finset.disjoint_of_subset_right hK Finset.disjoint_sdiff)
    · intro J' hJ'
      simp only [Finset.mem_filter, Finset.mem_powerset] at hJ'
      exact Finset.union_sdiff_of_subset hJ'.2
    · intro K hK
      rw [Finset.mem_powerset] at hK
      rw [Finset.union_sdiff_cancel_left (Finset.disjoint_of_subset_right hK Finset.disjoint_sdiff)]
  rw [Finset.sum_congr rfl step]
  refine Finset.sum_comm' fun J J' => ?_
  simp only [Finset.mem_filter, Finset.mem_powerset]
  exact ⟨fun ⟨_, h1, h2⟩ => ⟨h2, h1⟩, fun ⟨h2, h1⟩ => ⟨h2.trans h1, h1, h2⟩⟩

/-- Step 1 (pointwise in `ρ`): `k10Sum = Σ_{J'⊆I} ∏_{I∖J'} Y · P_{J'}(ρ)`. -/
theorem k10Sum_eq (I : Finset ι) (Y : ι → ℂ) (B : ι → Q → Q → ℂ) (ρ : Q → ℂ) :
    k10Sum I Y B ρ = ∑ J' ∈ I.powerset, (∏ i ∈ I \ J', Y i) *
      ∑ J ∈ J'.powerset, (∏ i ∈ J' \ J, ∑ q, ρ q * B i q q) *
        ∑ σ ∈ (injOut J : Finset (J → Q)), phasedDet B ρ J σ := by
  unfold k10Sum
  have h1 : ∀ J ∈ I.powerset,
      (∏ i ∈ I \ J, (Y i + ∑ q, ρ q * B i q q)) *
          ∑ σ ∈ (injOut J : Finset (J → Q)), phasedDet B ρ J σ =
        ∑ K ∈ (I \ J).powerset, (∏ i ∈ (I \ J) \ K, Y i) *
          ((∏ i ∈ K, ∑ q, ρ q * B i q q) *
            ∑ σ ∈ (injOut J : Finset (J → Q)), phasedDet B ρ J σ) := by
    intro J _
    rw [Finset.prod_congr rfl (fun i _ => add_comm (Y i) _), Finset.prod_add, Finset.sum_mul]
    exact Finset.sum_congr rfl fun K _ => by ring
  rw [Finset.sum_congr rfl h1, sum_powerset_sdiff]
  refine Finset.sum_congr rfl fun J' hJ' => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun J hJ => ?_
  rw [Finset.mem_powerset] at hJ' hJ
  have hset : (I \ J) \ (J' \ J) = I \ J' := by
    ext x
    simp only [Finset.mem_sdiff]
    constructor
    · rintro ⟨⟨hxI, hxJ⟩, hx⟩
      exact ⟨hxI, fun h => hx ⟨h, hxJ⟩⟩
    · rintro ⟨hxI, hxJ'⟩
      exact ⟨⟨hxI, fun h => hxJ' (hJ h)⟩, fun h => hxJ' h.1⟩
  rw [hset]

/-- `↥s ≃ ↥(s.map val)` for `s : Finset ↥J'`. -/
noncomputable def mapEquiv (J' : Finset ι) (s : Finset J') :
    s ≃ (s.map (Function.Embedding.subtype (· ∈ J'))) :=
  Equiv.ofBijective (fun a => ⟨a.1.1, Finset.mem_map_of_mem _ a.2⟩)
    ⟨fun a b h => by
      have h' := congrArg Subtype.val h
      exact Subtype.ext (Subtype.ext h'), fun x => by
      obtain ⟨a, ha, hax⟩ := Finset.mem_map.1 x.2
      exact ⟨⟨a, ha⟩, Subtype.ext hax⟩⟩

omit [DecidableEq ι] in
theorem mapEquiv_val (J' : Finset ι) (s : Finset J') (a : s) :
    ((mapEquiv J' s a : s.map (Function.Embedding.subtype (· ∈ J'))) : ι) = a.1.1 :=
  rfl

/-- Step 2 (pointwise in `ρ`): `P_{J'}` is the generic expression over `n = ↥J'`. -/
theorem P_transfer (J' : Finset ι) (B : ι → Q → Q → ℂ) (ρ : Q → ℂ) :
    ∑ J ∈ J'.powerset, (∏ i ∈ J' \ J, ∑ q, ρ q * B i q q) *
        ∑ σ ∈ (injOut J : Finset (J → Q)), phasedDet B ρ J σ =
      gLHS (fun i : J' => B i.1) ρ := by
  unfold gLHS
  symm
  refine Finset.sum_nbij' (fun s => s.map (Function.Embedding.subtype (· ∈ J')))
    (fun J => J.subtype (· ∈ J')) ?_ ?_ ?_ ?_ ?_
  · intro s _
    simp only [Finset.mem_powerset]
    intro x hx
    obtain ⟨a, _, rfl⟩ := Finset.mem_map.1 hx
    exact a.2
  · intro J _
    exact Finset.mem_univ _
  · intro s _
    ext a
    simp [Finset.mem_subtype, Finset.mem_map]
  · intro J hJ
    exact Finset.subtype_map_of_mem fun x hx => Finset.mem_powerset.1 hJ hx
  · intro s _
    have hset : J' \ s.map (Function.Embedding.subtype (· ∈ J')) =
        sᶜ.map (Function.Embedding.subtype (· ∈ J')) := by
      rw [Finset.compl_eq_univ_sdiff, Finset.map_sdiff, Finset.univ_eq_attach,
        Finset.attach_map_val]
    rw [hset, Finset.prod_map]
    congr 1
    rw [injOut, Finset.sum_filter]
    rw [← (Equiv.arrowCongr (mapEquiv J' s) (Equiv.refl Q)).sum_comp]
    refine Finset.sum_congr rfl fun σ _ => ?_
    have hfun : (Equiv.arrowCongr (mapEquiv J' s) (Equiv.refl Q)) σ = σ ∘ (mapEquiv J' s).symm :=
      rfl
    rw [hfun]
    by_cases h : Function.Injective σ
    · rw [if_pos h, if_pos ((Equiv.injective_comp _ _).2 h)]
      unfold phasedDet
      rw [← Matrix.det_submatrix_equiv_self (mapEquiv J' s)]
      congr 1
      ext a b
      simp [Matrix.submatrix, mapEquiv_val]
    · rw [if_neg h, if_neg (mt (Equiv.injective_comp _ _).1 h)]

end Outer

end N_k10_phase

section Det

variable {Q ι : Type*} [Fintype Q] [DecidableEq Q] [DecidableEq ι]

set_option linter.unusedVariables false in
/-- **Node K10-PHASE** (`projection.md:163`: "Split off fixed points of its permutation as diagonal
terms. In the expectation one may multiply every used output by its `ρ_q`, allowing diagonal terms
to choose coordinates freely, since any repetition has expectation zero. Summing the fixed points
into their individual `Y_i`'s gives `Y'_i`, and the remaining permutation has no fixed points."):
template signature (frozen binders of `k10_phase`; `may_assume` `det_diag_add`, `rho_moment` as the
instances `h_det`, `h_rho`). `hlaw` is part of the frozen signature; it enters only through `h_rho`. -/
theorem k10_phase_node (I : Finset ι) (Y : ι → ℂ) (B : ι → Q → Q → ℂ) {K : ℕ} (p : Fin K → ℝ)
    (W : Fin K → ℂ) (hlaw : PhaseLaw K I.card p W)
    -- may_assume: det_diag_add (at `n = ↥J'`, `J' : Finset ι`, `R = ℂ`), rho_moment (same law)
    (h_det : ∀ (J' : Finset ι) (d : J' → ℂ) (A : Matrix J' J' ℂ),
      (Matrix.diagonal d + A).det =
        ∑ s : Finset J', (∏ i ∈ sᶜ, d i) * (A.submatrix (Subtype.val : s → J') Subtype.val).det)
    (h_rho : ∀ m : Q → ℕ, ∑ q, m q ≤ I.card →
      rhoAvg p W (fun ρ => ∏ q, ρ q ^ m q) = if ∀ q, m q ≤ 1 then 1 else 0) :
    rhoAvg p W (fun ρ => k10Sum I Y B ρ) = k10Plain I Y B := by
  simp_rw [N_k10_phase.k10Sum_eq]
  rw [N_k10_phase.rhoAvg_sum]
  unfold k10Plain
  refine Finset.sum_congr rfl fun J' hJ' => ?_
  rw [N_k10_phase.rhoAvg_const_mul]
  congr 1
  simp_rw [N_k10_phase.P_transfer]
  have hcard : Fintype.card J' ≤ I.card := by
    rw [Fintype.card_coe]
    exact Finset.card_le_card (Finset.mem_powerset.1 hJ')
  rw [N_k10_phase.generic (fun i : J' => B i.1) p W (h_det J')
    (fun f => N_k10_phase.rhoAvg_monomial p W h_rho f hcard)]
  rw [injOut, Finset.sum_filter]
  rfl

set_option linter.unusedVariables false in
/-- `k10_phase` from its `may_assume` nodes (same type as `k10_phase_node`). -/
theorem k10_phase_proof (I : Finset ι) (Y : ι → ℂ) (B : ι → Q → Q → ℂ) {K : ℕ} (p : Fin K → ℝ)
    (W : Fin K → ℂ) (hlaw : PhaseLaw K I.card p W)
    (h_det : ∀ (J' : Finset ι) (d : J' → ℂ) (A : Matrix J' J' ℂ),
      (Matrix.diagonal d + A).det =
        ∑ s : Finset J', (∏ i ∈ sᶜ, d i) * (A.submatrix (Subtype.val : s → J') Subtype.val).det)
    (h_rho : ∀ m : Q → ℕ, ∑ q, m q ≤ I.card →
      rhoAvg p W (fun ρ => ∏ q, ρ q ^ m q) = if ∀ q, m q ≤ 1 then 1 else 0) :
    rhoAvg p W (fun ρ => k10Sum I Y B ρ) = k10Plain I Y B :=
  k10_phase_node I Y B p W hlaw h_det h_rho

end Det

end CritFPTAS.SCCube
