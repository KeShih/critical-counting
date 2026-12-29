import CritFPTAS.SCSparseEmitDefs

/-!
# SPARSE-EMIT node [EMIT-LIN-QUAD-MOM] `emit_lin_quad_mom` (PROVED)

Proves `EmitLinQuadMomStmt` (`SCSparseEmitDefs.lean`, `proof/sparse.md:253–260`).
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace CritFPTAS
namespace SCSparseEmit
namespace N

open Finset AH

private lemma prodChainExp_sub {d t R : ℕ} {β : Type*} [Fintype β]
    (ν : Fin (t + R) → β → ℝ) (f g : (Fin t → Bool) × (Fin (t + R) → β) → ℝ) :
    prodChainExp d t R ν (fun p => f p - g p) =
      prodChainExp d t R ν f - prodChainExp d t R ν g := by
  simp_rw [prodChainExp_eq_sum_prodWeight, mul_sub, Finset.sum_sub_distrib]

private lemma prodChainExp_sum {d t R : ℕ} {β ι : Type*} [Fintype β]
    (ν : Fin (t + R) → β → ℝ) (s : Finset ι)
    (f : ι → (Fin t → Bool) × (Fin (t + R) → β) → ℝ) :
    prodChainExp d t R ν (fun p => ∑ i ∈ s, f i p) =
      ∑ i ∈ s, prodChainExp d t R ν (f i) := by
  simp_rw [prodChainExp_eq_sum_prodWeight, Finset.mul_sum]
  exact Finset.sum_comm

private def diffFn {V β : Type*} {R b : ℕ} (u : V → ℝ)
    (Y0 : V → Bool → (Fin R → β) → ℝ) (Rvec : Fin b → V → Bool → (Fin R → β) → ℝ)
    (α : Option (Fin b)) (i : V) (x : Bool) (w : Fin R → β) : ℝ :=
  match α with
  | none => Y0 i x w - u i
  | some a => Rvec a i x w

private lemma emitDiff_eq_diffFn {V β : Type*} {t R b : ℕ} {own : V → ℕ} {u : V → ℝ}
    {Y0 : V → Bool → (Fin R → β) → ℝ} {Rvec : Fin b → V → Bool → (Fin R → β) → ℝ}
    (α : Option (Fin b)) (p : (Fin t → Bool) × (Fin (t + R) → β)) {i : V} (hi : own i < t) :
    emitDiff own u Y0 Rvec α p i = diffFn u Y0 Rvec α i (p.1 ⟨own i, hi⟩) (winSlice p.2 ⟨own i, hi⟩) := by
  cases α <;> simp [emitDiff, diffFn, evalEmit, hi]

private lemma abs_diffFn_le {V β : Type*} {R b : ℕ} {Y' : Finset V} {M : ℝ}
    {u : V → ℝ} (hu : ∀ i ∈ Y', 0 ≤ u i ∧ u i ≤ 1)
    {Y0 : V → Bool → (Fin R → β) → ℝ} (hY0 : ∀ i ∈ Y', ∀ x w, 0 ≤ Y0 i x w ∧ Y0 i x w ≤ 1)
    {Rvec : Fin b → V → Bool → (Fin R → β) → ℝ}
    (hRvec : ∀ a, ∀ i ∈ Y', ∀ x w, |Rvec a i x w| ≤ M)
    (α : Option (Fin b)) {i : V} (hi : i ∈ Y') (x : Bool) (w : Fin R → β) :
    |diffFn u Y0 Rvec α i x w| ≤ max 1 M := by
  cases α with
  | none =>
    dsimp only [diffFn]
    have h1 := hu i hi
    have h2 := hY0 i hi x w
    have habs : |Y0 i x w - u i| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
    exact habs.trans (le_max_left 1 M)
  | some a =>
    exact (hRvec a i hi x w).trans (le_max_right 1 M)

private lemma abs_emitDiff_le {V β : Type*} {t R b : ℕ} {Y' : Finset V} {own : V → ℕ} {M : ℝ}
    (hOwnLt : ∀ i ∈ Y', own i < t)
    {u : V → ℝ} (hu : ∀ i ∈ Y', 0 ≤ u i ∧ u i ≤ 1)
    {Y0 : V → Bool → (Fin R → β) → ℝ} (hY0 : ∀ i ∈ Y', ∀ x w, 0 ≤ Y0 i x w ∧ Y0 i x w ≤ 1)
    {Rvec : Fin b → V → Bool → (Fin R → β) → ℝ}
    (hRvec : ∀ a, ∀ i ∈ Y', ∀ x w, |Rvec a i x w| ≤ M)
    (α : Option (Fin b)) (p : (Fin t → Bool) × (Fin (t + R) → β)) {i : V} (hi : i ∈ Y') :
    |emitDiff own u Y0 Rvec α p i| ≤ max 1 M := by
  rw [emitDiff_eq_diffFn α p (hOwnLt i hi)]
  exact abs_diffFn_le hu hY0 hRvec α hi _ _

private lemma emitDiff_update_I_of_ne {V β : Type*} {t R b : ℕ} {own : V → ℕ} {u : V → ℝ}
    {Y0 : V → Bool → (Fin R → β) → ℝ} {Rvec : Fin b → V → Bool → (Fin R → β) → ℝ}
    (α : Option (Fin b)) (I : Fin t → Bool) (ξ : Fin (t + R) → β) (l : Fin t) (x : Bool)
    {i : V} (hi : own i < t) (hne : own i ≠ l.1) :
    emitDiff own u Y0 Rvec α (Function.update I l x, ξ) i = emitDiff own u Y0 Rvec α (I, ξ) i := by
  rw [emitDiff_eq_diffFn α _ hi, emitDiff_eq_diffFn α _ hi]
  have hne' : (⟨own i, hi⟩ : Fin t) ≠ l := fun h => hne (congrArg Fin.val h)
  simp [Function.update_of_ne hne']

private lemma emitDiff_update_xi_of_not_mem {V β : Type*} {t R b : ℕ} {own : V → ℕ} {u : V → ℝ}
    {Y0 : V → Bool → (Fin R → β) → ℝ} {Rvec : Fin b → V → Bool → (Fin R → β) → ℝ}
    (α : Option (Fin b)) (I : Fin t → Bool) (ξ : Fin (t + R) → β) (q : Fin (t + R)) (x : β)
    {i : V} (hi : own i < t) (hnot : ¬ (own i ≤ q.1 ∧ q.1 < own i + R)) :
    emitDiff own u Y0 Rvec α (I, Function.update ξ q x) i = emitDiff own u Y0 Rvec α (I, ξ) i := by
  rw [emitDiff_eq_diffFn α _ hi, emitDiff_eq_diffFn α _ hi]
  have hwin : winSlice (Function.update ξ q x) ⟨own i, hi⟩ = winSlice ξ ⟨own i, hi⟩ := by
    funext r
    unfold winSlice
    refine Function.update_of_ne ?_ _ _
    intro h
    have hv := congrArg Fin.val h
    dsimp only at hv
    omega
  simp [hwin]

private lemma blockLipschitz_of_local_bound {V β : Type*} [DecidableEq V] {t R : ℕ}
    (Y' : Finset V) (own : V → ℕ) (hOwnLt : ∀ i ∈ Y', own i < t)
    (w : V → ℝ) (f : (Fin t → Bool) × (Fin (t + R) → β) → ℝ)
    (hI : ∀ (I : Fin t → Bool) (ξ : Fin (t + R) → β) (l : Fin t) (x : Bool),
      |f (Function.update I l x, ξ) - f (I, ξ)| ≤
        ∑ i ∈ Y'.filter (fun i => own i = l.1), w i)
    (hXi : ∀ (I : Fin t → Bool) (ξ : Fin (t + R) → β) (q : Fin (t + R)) (x : β),
      |f (I, Function.update ξ q x) - f (I, ξ)| ≤
        ∑ i ∈ Y'.filter (fun i => own i ≤ q.1 ∧ q.1 < own i + R), w i) :
    BlockLipschitz (fun l : Fin t => ∑ i ∈ Y'.filter (fun i => own i = l.1), w i) f := by
  refine ⟨hI, fun I ξ q x => (hXi I ξ q x).trans_eq ?_⟩
  have hmaps : ∀ i ∈ Y'.filter (fun i => own i ≤ q.1 ∧ q.1 < own i + R),
      own i ∈ (Finset.range t).filter (fun k => k ≤ q.1 ∧ q.1 < k + R) := by
    intro i hi
    simp only [mem_filter, mem_range] at hi ⊢
    exact ⟨hOwnLt i hi.1, hi.2⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hcongr :
      ∑ k ∈ (Finset.range t).filter (fun k => k ≤ q.1 ∧ q.1 < k + R),
        ∑ i ∈ (Y'.filter (fun i => own i ≤ q.1 ∧ q.1 < own i + R)).filter (fun i => own i = k), w i =
      ∑ k ∈ (Finset.range t).filter (fun k => k ≤ q.1 ∧ q.1 < k + R),
        ∑ i ∈ Y'.filter (fun i => own i = k), w i := by
    refine Finset.sum_congr rfl fun k hk => Finset.sum_congr ?_ fun _ _ => rfl
    ext i
    simp only [mem_filter, mem_range] at hk ⊢
    constructor
    · rintro ⟨⟨hiY, _⟩, hik⟩; exact ⟨hiY, hik⟩
    · rintro ⟨hiY, hik⟩; exact ⟨⟨hiY, hik ▸ hk.2⟩, hik⟩
  rw [hcongr, Finset.sum_filter, ← Fin.sum_univ_eq_sum_range, ← Finset.sum_filter]

private lemma sum_fiber_sq_le {V : Type*} [DecidableEq V] {t m_cap : ℕ}
    (Y' : Finset V) (own : V → ℕ)
    (hOwnLt : ∀ i ∈ Y', own i < t)
    (hOwnCap : ∀ l : Fin t, (Y'.filter (fun i => own i = l.1)).card ≤ m_cap)
    (w : V → ℝ) :
    ∑ l : Fin t, (∑ i ∈ Y'.filter (fun i => own i = l.1), w i) ^ 2 ≤
      (m_cap : ℝ) * ∑ i ∈ Y', w i ^ 2 := by
  calc ∑ l : Fin t, (∑ i ∈ Y'.filter (fun i => own i = l.1), w i) ^ 2
      ≤ ∑ l : Fin t,
          (m_cap : ℝ) * ∑ i ∈ Y'.filter (fun i => own i = l.1), w i ^ 2 := by
        refine Finset.sum_le_sum fun l _ => ?_
        refine sq_sum_le_card_mul_sum_sq.trans ?_
        refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        exact_mod_cast hOwnCap l
    _ = (m_cap : ℝ) * ∑ l : Fin t, ∑ i ∈ Y'.filter (fun i => own i = l.1), w i ^ 2 := by
        rw [← Finset.mul_sum]
    _ = (m_cap : ℝ) * ∑ k ∈ Finset.range t, ∑ i ∈ Y'.filter (fun i => own i = k), w i ^ 2 := by
        rw [Fin.sum_univ_eq_sum_range (fun k => ∑ i ∈ Y'.filter (fun i => own i = k), w i ^ 2)]
    _ = (m_cap : ℝ) * ∑ i ∈ Y', w i ^ 2 := by
        congr 1
        exact Finset.sum_fiberwise_of_maps_to (fun i hi => Finset.mem_range.2 (hOwnLt i hi)) _

private lemma lin_diff_le {V : Type*} [DecidableEq V] {Y' S : Finset V} (hSY' : S ⊆ Y')
    {c w_c d1 d2 : V → ℝ} {M' : ℝ}
    (hc : ∀ i ∈ Y', |c i| ≤ w_c i)
    (hd1 : ∀ i ∈ Y', |d1 i| ≤ M') (hd2 : ∀ i ∈ Y', |d2 i| ≤ M')
    (hagree : ∀ i ∈ Y', i ∉ S → d2 i = d1 i) :
    |(∑ i ∈ Y', c i * d2 i) - (∑ i ∈ Y', c i * d1 i)| ≤ ∑ i ∈ S, 2 * M' * w_c i := by
  have hsub : (∑ i ∈ Y', c i * d2 i) - (∑ i ∈ Y', c i * d1 i) =
      ∑ i ∈ S, c i * (d2 i - d1 i) := by
    rw [← Finset.sum_sub_distrib]
    simp_rw [← mul_sub]
    exact (Finset.sum_subset hSY' fun i hiY hiS => by
      rw [hagree i hiY hiS, sub_self, mul_zero]).symm
  rw [hsub]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hiS => ?_)
  have hiY : i ∈ Y' := hSY' hiS
  rw [abs_mul]
  have hdiff : |d2 i - d1 i| ≤ 2 * M' := by
    linarith [abs_sub (d2 i) (d1 i), hd2 i hiY, hd1 i hiY]
  have hwc : 0 ≤ w_c i := le_trans (abs_nonneg _) (hc i hiY)
  calc |c i| * |d2 i - d1 i|
      ≤ w_c i * (2 * M') := mul_le_mul (hc i hiY) hdiff (abs_nonneg _) hwc
    _ = 2 * M' * w_c i := by ring

private lemma quad_diff_le {V : Type*} [DecidableEq V] {Y' S : Finset V} (hSY' : S ⊆ Y')
    {N K : V → V → ℝ} {kS d1 d1' d2 d2' : V → ℝ} {M' : ℝ}
    (hNsymm : ∀ i j, N i j = N j i) (hNK : ∀ i j, |N i j| ≤ K i j) (hK0 : ∀ i j, 0 ≤ K i j)
    (hkS : ∀ i ∈ Y', ∑ j ∈ Y', K i j ≤ kS i) (hM' : 0 ≤ M')
    (hd1 : ∀ i ∈ Y', |d1 i| ≤ M') (hd1' : ∀ i ∈ Y', |d1' i| ≤ M')
    (hd2 : ∀ i ∈ Y', |d2 i| ≤ M') (hd2' : ∀ i ∈ Y', |d2' i| ≤ M')
    (hagree1 : ∀ i ∈ Y', i ∉ S → d1' i = d1 i)
    (hagree2 : ∀ i ∈ Y', i ∉ S → d2' i = d2 i) :
    |(∑ i ∈ Y', ∑ j ∈ Y', d1' i * N i j * d2' j) - (∑ i ∈ Y', ∑ j ∈ Y', d1 i * N i j * d2 j)| ≤
      ∑ i ∈ S, 4 * M' ^ 2 * kS i := by
  have hsplit :
      (∑ i ∈ Y', ∑ j ∈ Y', d1' i * N i j * d2' j) - (∑ i ∈ Y', ∑ j ∈ Y', d1 i * N i j * d2 j) =
      (∑ i ∈ S, ∑ j ∈ Y', (d1' i - d1 i) * N i j * d2' j) +
      (∑ j ∈ S, ∑ i ∈ Y', d1 i * N i j * (d2' j - d2 j)) := by
    have h1 : (∑ i ∈ Y', ∑ j ∈ Y', d1' i * N i j * d2' j) -
          (∑ i ∈ Y', ∑ j ∈ Y', d1 i * N i j * d2 j) =
        (∑ i ∈ Y', ∑ j ∈ Y', (d1' i - d1 i) * N i j * d2' j) +
        (∑ i ∈ Y', ∑ j ∈ Y', d1 i * N i j * (d2' j - d2 j)) := by
      simp_rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [h1]
    congr 1
    · exact (Finset.sum_subset hSY' fun i hiY hiS => by
        simp [hagree1 i hiY hiS]).symm
    · rw [Finset.sum_comm]
      exact (Finset.sum_subset hSY' fun j hjY hjS => by
        simp [hagree2 j hjY hjS]).symm
  rw [hsplit]
  have hT1 : |∑ i ∈ S, ∑ j ∈ Y', (d1' i - d1 i) * N i j * d2' j| ≤
      ∑ i ∈ S, 2 * M' ^ 2 * kS i := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hiS => ?_)
    have hiY : i ∈ Y' := hSY' hiS
    have hdiff : |d1' i - d1 i| ≤ 2 * M' := by
      linarith [abs_sub (d1' i) (d1 i), hd1' i hiY, hd1 i hiY]
    calc |∑ j ∈ Y', (d1' i - d1 i) * N i j * d2' j|
        ≤ ∑ j ∈ Y', |(d1' i - d1 i) * N i j * d2' j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Y', (2 * M') * K i j * M' := by
          refine Finset.sum_le_sum fun j hjY => ?_
          rw [abs_mul, abs_mul]
          have h12 : |d1' i - d1 i| * |N i j| ≤ (2 * M') * K i j :=
            mul_le_mul hdiff (hNK i j) (abs_nonneg _) (by linarith)
          exact mul_le_mul h12 (hd2' j hjY) (abs_nonneg _)
            (mul_nonneg (by linarith) (hK0 i j))
      _ = 2 * M' ^ 2 * ∑ j ∈ Y', K i j := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by ring
      _ ≤ 2 * M' ^ 2 * kS i :=
          mul_le_mul_of_nonneg_left (hkS i hiY) (by positivity)
  have hT2 : |∑ j ∈ S, ∑ i ∈ Y', d1 i * N i j * (d2' j - d2 j)| ≤
      ∑ j ∈ S, 2 * M' ^ 2 * kS j := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hjS => ?_)
    have hjY : j ∈ Y' := hSY' hjS
    have hdiff : |d2' j - d2 j| ≤ 2 * M' := by
      linarith [abs_sub (d2' j) (d2 j), hd2' j hjY, hd2 j hjY]
    calc |∑ i ∈ Y', d1 i * N i j * (d2' j - d2 j)|
        ≤ ∑ i ∈ Y', |d1 i * N i j * (d2' j - d2 j)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Y', M' * K j i * (2 * M') := by
          refine Finset.sum_le_sum fun i hiY => ?_
          rw [abs_mul, abs_mul, hNsymm i j]
          have h12 : |d1 i| * |N j i| ≤ M' * K j i :=
            mul_le_mul (hd1 i hiY) (hNK j i) (abs_nonneg _) hM'
          exact mul_le_mul h12 hdiff (abs_nonneg _) (mul_nonneg hM' (hK0 j i))
      _ = 2 * M' ^ 2 * ∑ i ∈ Y', K j i := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring
      _ ≤ 2 * M' ^ 2 * kS j :=
          mul_le_mul_of_nonneg_left (hkS j hjY) (by positivity)
  calc |(∑ i ∈ S, ∑ j ∈ Y', (d1' i - d1 i) * N i j * d2' j) +
        (∑ j ∈ S, ∑ i ∈ Y', d1 i * N i j * (d2' j - d2 j))|
      ≤ |∑ i ∈ S, ∑ j ∈ Y', (d1' i - d1 i) * N i j * d2' j| +
        |∑ j ∈ S, ∑ i ∈ Y', d1 i * N i j * (d2' j - d2 j)| := abs_add_le _ _
    _ ≤ (∑ i ∈ S, 2 * M' ^ 2 * kS i) + (∑ i ∈ S, 2 * M' ^ 2 * kS i) := add_le_add hT1 hT2
    _ = ∑ i ∈ S, 4 * M' ^ 2 * kS i := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring

section Degree

variable {d : ℕ} (hd : 2 ≤ d)
include hd

/-- Mean and sub-Gaussian moments for all linear and quadratic emission forms (`proof/sparse.md:253–260`). -/
theorem emit_lin_quad_mom_proof (hProd : ProdAzumaStmt d) (hCov : ProdCovBoundStmt d) :
    EmitLinQuadMomStmt d := by
  intro t R b m_cap M C6 C15 Aω hM hC6 hC15 hAω V β _ _ _ ν hν Y' own hOwnLt hOwnCap
    μ N K kS hNsymm hNK hK0 hkS hμSq hkSSq hLag u hu Y0 hY0 hY0Mean Rvec hRvec hS15 α β'
  dsimp only
  set M' : ℝ := max 1 M
  have hM'0 : 0 ≤ M' := le_trans zero_le_one (le_max_left 1 M)
  have hA0 : 0 ≤ Aω := le_trans zero_le_one hAω
  have hD_bd : ∀ γ p, ∀ i ∈ Y', |emitDiff own u Y0 Rvec γ p i| ≤ M' :=
    fun γ p i hi => abs_emitDiff_le hOwnLt hu hY0 hRvec γ p hi
  have hD_mean_none : ∀ i ∈ Y',
      prodChainExp d t R ν (fun p => emitDiff own u Y0 Rvec none p i) = 0 := by
    intro i hi
    show prodChainExp d t R ν (fun p => evalEmit own Y0 p i - u i) = 0
    rw [prodChainExp_sub, prodChainExp_const hd t R hν]
    exact sub_eq_zero.2 (hY0Mean i hi)
  have hD_mean_some : ∀ (a : Fin b) (i : V),
      prodChainExp d t R ν (fun p => emitDiff own u Y0 Rvec (some a) p i) =
        emitMean d t R ν own (Rvec a) i := fun _ _ => rfl
  have hLin_subG : ∀ (c : V → ℝ), (∀ i ∈ Y', |c i| ≤ ‖μ i‖) →
      ∀ s : ℝ,
        prodChainExp d t R ν (fun p =>
          Real.exp (s * ((∑ i ∈ Y', c i * emitDiff own u Y0 Rvec α p i) -
            prodChainExp d t R ν (fun p' => ∑ i ∈ Y', c i * emitDiff own u Y0 Rvec α p' i)))) ≤
          Real.exp (s ^ 2 * emitK1Lin d R m_cap M * Aω) := by
    intro c hc s
    let f : (Fin t → Bool) × (Fin (t + R) → β) → ℝ :=
      fun p => ∑ i ∈ Y', c i * emitDiff own u Y0 Rvec α p i
    let C : Fin t → ℝ := fun l =>
      ∑ i ∈ Y'.filter (fun i => own i = l.1), 2 * M' * ‖μ i‖
    have hC0 : ∀ l, 0 ≤ C l := fun l =>
      Finset.sum_nonneg fun i _ => by positivity
    have hLip : BlockLipschitz C f := by
      refine blockLipschitz_of_local_bound Y' own hOwnLt (fun i => 2 * M' * ‖μ i‖) f ?_ ?_
      · intro I ξ l x
        exact lin_diff_le (Finset.filter_subset _ Y') hc (hD_bd α (I, ξ))
          (hD_bd α (Function.update I l x, ξ)) fun i hiY hiS => by
            have hne : own i ≠ l.1 := fun heq => hiS (Finset.mem_filter.2 ⟨hiY, heq⟩)
            exact emitDiff_update_I_of_ne α I ξ l x (hOwnLt i hiY) hne
      · intro I ξ q x
        exact lin_diff_le (Finset.filter_subset _ Y') hc (hD_bd α (I, ξ))
          (hD_bd α (I, Function.update ξ q x)) fun i hiY hiS => by
            have hnot : ¬ (own i ≤ q.1 ∧ q.1 < own i + R) :=
              fun h => hiS (Finset.mem_filter.2 ⟨hiY, h⟩)
            exact emitDiff_update_xi_of_not_mem α I ξ q x (hOwnLt i hiY) hnot
    have hCsq : ∑ l : Fin t, C l ^ 2 ≤ 4 * M' ^ 2 * (m_cap : ℝ) * Aω := by
      calc ∑ l : Fin t, C l ^ 2
          ≤ (m_cap : ℝ) * ∑ i ∈ Y', (2 * M' * ‖μ i‖) ^ 2 :=
            sum_fiber_sq_le Y' own hOwnLt hOwnCap (fun i => 2 * M' * ‖μ i‖)
        _ = 4 * M' ^ 2 * (m_cap : ℝ) * ∑ i ∈ Y', ‖μ i‖ ^ 2 := by
            rw [Finset.mul_sum, Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ => by ring
        _ ≤ 4 * M' ^ 2 * (m_cap : ℝ) * Aω :=
            mul_le_mul_of_nonneg_left hμSq (by positivity)
    refine (hProd t R β ν hν f C hC0 hLip s).trans (Real.exp_le_exp.2 ?_)
    have hfac : 0 ≤ (R : ℝ) ^ 2 + (qd d)⁻¹ ^ 2 := by positivity
    have hstep := mul_le_mul_of_nonneg_left hCsq hfac
    have hs2 : 0 ≤ s ^ 2 := sq_nonneg s
    have hstep2 := mul_le_mul_of_nonneg_left hstep hs2
    unfold emitK1Lin
    linarith
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · -- Mean of `Lre`
    rw [prodChainExp_sum]
    simp_rw [prodChainExp_mul_const]
    cases α with
    | none =>
      have h0 : ∑ i ∈ Y', (μ i).re *
          prodChainExp d t R ν (fun p => emitDiff own u Y0 Rvec none p i) = 0 :=
        Finset.sum_eq_zero fun i hi => by rw [hD_mean_none i hi, mul_zero]
      rw [h0, abs_zero]
      exact mul_nonneg hC15 hA0
    | some a =>
      have hre : ∑ i ∈ Y', (μ i).re *
          prodChainExp d t R ν (fun p => emitDiff own u Y0 Rvec (some a) p i) =
          (∑ i ∈ Y', μ i * (emitMean d t R ν own (Rvec a) i : ℂ)).re := by
        rw [Complex.re_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hD_mean_some, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
        ring
      rw [hre]
      exact (Complex.abs_re_le_norm _).trans (hS15.1 a)
  · -- Sub-Gaussian of `Lre`
    exact hLin_subG (fun i => (μ i).re) (fun i _ => Complex.abs_re_le_norm (μ i))
  · -- Mean of `Lim`
    rw [prodChainExp_sum]
    simp_rw [prodChainExp_mul_const]
    cases α with
    | none =>
      have h0 : ∑ i ∈ Y', (μ i).im *
          prodChainExp d t R ν (fun p => emitDiff own u Y0 Rvec none p i) = 0 :=
        Finset.sum_eq_zero fun i hi => by rw [hD_mean_none i hi, mul_zero]
      rw [h0, abs_zero]
      exact mul_nonneg hC15 hA0
    | some a =>
      have him : ∑ i ∈ Y', (μ i).im *
          prodChainExp d t R ν (fun p => emitDiff own u Y0 Rvec (some a) p i) =
          (∑ i ∈ Y', μ i * (emitMean d t R ν own (Rvec a) i : ℂ)).im := by
        rw [Complex.im_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hD_mean_some, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
        ring
      rw [him]
      exact (Complex.abs_im_le_norm _).trans (hS15.1 a)
  · -- Sub-Gaussian of `Lim`
    exact hLin_subG (fun i => (μ i).im) (fun i _ => Complex.abs_im_le_norm (μ i))
  · -- Mean of `Q`
    let m₁ : V → ℝ := fun i => prodChainExp d t R ν (fun p => emitDiff own u Y0 Rvec α p i)
    let m₂ : V → ℝ := fun j => prodChainExp d t R ν (fun p => emitDiff own u Y0 Rvec β' p j)
    let cov : V → V → ℝ := fun i j =>
      prodChainExp d t R ν (fun p => emitDiff own u Y0 Rvec α p i * emitDiff own u Y0 Rvec β' p j) -
        m₁ i * m₂ j
    have hQexp : prodChainExp d t R ν (fun p => ∑ i ∈ Y', ∑ j ∈ Y',
          emitDiff own u Y0 Rvec α p i * N i j * emitDiff own u Y0 Rvec β' p j) =
        (∑ i ∈ Y', ∑ j ∈ Y', m₁ i * N i j * m₂ j) +
        (∑ i ∈ Y', ∑ j ∈ Y', N i j * cov i j) := by
      rw [prodChainExp_sum]
      simp_rw [prodChainExp_sum]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hreord : (fun p : (Fin t → Bool) × (Fin (t + R) → β) =>
          emitDiff own u Y0 Rvec α p i * N i j * emitDiff own u Y0 Rvec β' p j) =
          fun p => N i j * (emitDiff own u Y0 Rvec α p i * emitDiff own u Y0 Rvec β' p j) := by
        funext p; ring
      rw [hreord, prodChainExp_mul_const]
      dsimp only [cov]
      ring
    have hMean_le : |∑ i ∈ Y', ∑ j ∈ Y', m₁ i * N i j * m₂ j| ≤ C15 * Aω := by
      cases α with
      | none =>
        have h0 : ∑ i ∈ Y', ∑ j ∈ Y', m₁ i * N i j * m₂ j = 0 :=
          Finset.sum_eq_zero fun i hi =>
            Finset.sum_eq_zero fun j _ => by simp [m₁, hD_mean_none i hi]
        rw [h0, abs_zero]
        exact mul_nonneg hC15 hA0
      | some a =>
        cases β' with
        | none =>
          have h0 : ∑ i ∈ Y', ∑ j ∈ Y', m₁ i * N i j * m₂ j = 0 :=
            Finset.sum_eq_zero fun i _ =>
              Finset.sum_eq_zero fun j hj => by simp [m₂, hD_mean_none j hj]
          rw [h0, abs_zero]
          exact mul_nonneg hC15 hA0
        | some b' =>
          exact hS15.2 a b'
    have hCov_pt : ∀ i ∈ Y', ∀ j ∈ Y',
        |cov i j| ≤ 8 * M' ^ 2 * (qMix R) ^ natDist (own i) (own j) := by
      intro i hi j hj
      have hiLt : own i < t := hOwnLt i hi
      have hjLt : own j < t := hOwnLt j hj
      have hc := hCov t R β ν hν ⟨own i, hiLt⟩ ⟨own j, hjLt⟩
        (diffFn u Y0 Rvec α i) (diffFn u Y0 Rvec β' j) M' M' hM'0 hM'0
        (abs_diffFn_le hu hY0 hRvec α hi) (abs_diffFn_le hu hY0 hRvec β' hj)
      dsimp only at hc
      have heq1 : (fun p : (Fin t → Bool) × (Fin (t + R) → β) =>
          emitDiff own u Y0 Rvec α p i) =
          fun p => diffFn u Y0 Rvec α i (p.1 ⟨own i, hiLt⟩) (winSlice p.2 ⟨own i, hiLt⟩) :=
        funext fun p => emitDiff_eq_diffFn α p hiLt
      have heq2 : (fun p : (Fin t → Bool) × (Fin (t + R) → β) =>
          emitDiff own u Y0 Rvec β' p j) =
          fun p => diffFn u Y0 Rvec β' j (p.1 ⟨own j, hjLt⟩) (winSlice p.2 ⟨own j, hjLt⟩) :=
        funext fun p => emitDiff_eq_diffFn β' p hjLt
      have heq12 : (fun p : (Fin t → Bool) × (Fin (t + R) → β) =>
          emitDiff own u Y0 Rvec α p i * emitDiff own u Y0 Rvec β' p j) =
          fun p => diffFn u Y0 Rvec α i (p.1 ⟨own i, hiLt⟩) (winSlice p.2 ⟨own i, hiLt⟩) *
            diffFn u Y0 Rvec β' j (p.1 ⟨own j, hjLt⟩) (winSlice p.2 ⟨own j, hjLt⟩) :=
        funext fun p => by rw [emitDiff_eq_diffFn α p hiLt, emitDiff_eq_diffFn β' p hjLt]
      dsimp only [cov, m₁, m₂]
      rw [heq12, heq1, heq2]
      calc |prodChainExp d t R ν (fun p =>
              diffFn u Y0 Rvec α i (p.1 ⟨own i, hiLt⟩) (winSlice p.2 ⟨own i, hiLt⟩) *
              diffFn u Y0 Rvec β' j (p.1 ⟨own j, hjLt⟩) (winSlice p.2 ⟨own j, hjLt⟩)) -
            prodChainExp d t R ν (fun p =>
              diffFn u Y0 Rvec α i (p.1 ⟨own i, hiLt⟩) (winSlice p.2 ⟨own i, hiLt⟩)) *
            prodChainExp d t R ν (fun p =>
              diffFn u Y0 Rvec β' j (p.1 ⟨own j, hjLt⟩) (winSlice p.2 ⟨own j, hjLt⟩))|
          ≤ 8 * M' * M' * (qMix R) ^ natDist (own i) (own j) := hc
        _ = 8 * M' ^ 2 * (qMix R) ^ natDist (own i) (own j) := by ring
    have hCov_le : |∑ i ∈ Y', ∑ j ∈ Y', N i j * cov i j| ≤
        16 * ((R : ℝ) + 1) * M' ^ 2 * C6 * Aω := by
      calc |∑ i ∈ Y', ∑ j ∈ Y', N i j * cov i j|
          ≤ ∑ i ∈ Y', |∑ j ∈ Y', N i j * cov i j| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i ∈ Y', ∑ j ∈ Y', |N i j * cov i j| :=
            Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i ∈ Y', ∑ j ∈ Y', K i j * (8 * M' ^ 2 * (qMix R) ^ natDist (own i) (own j)) := by
            refine Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => ?_
            rw [abs_mul]
            exact mul_le_mul (hNK i j) (hCov_pt i hi j hj) (abs_nonneg _) (hK0 i j)
        _ = (8 * M' ^ 2) * ∑ i ∈ Y', ∑ j ∈ Y', (qMix R) ^ natDist (own i) (own j) * K i j := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ => by ring
        _ ≤ (8 * M' ^ 2) * (C6 / (1 - qMix R) * Aω) :=
            mul_le_mul_of_nonneg_left (hLag (qMix R) (qMix_nonneg R) (qMix_lt_one R)) (by positivity)
        _ = 16 * ((R : ℝ) + 1) * M' ^ 2 * C6 * Aω := by
            rw [div_eq_mul_one_div, one_div_one_sub_qMix R]
            ring
    rw [hQexp]
    calc |(∑ i ∈ Y', ∑ j ∈ Y', m₁ i * N i j * m₂ j) + (∑ i ∈ Y', ∑ j ∈ Y', N i j * cov i j)|
        ≤ |∑ i ∈ Y', ∑ j ∈ Y', m₁ i * N i j * m₂ j| + |∑ i ∈ Y', ∑ j ∈ Y', N i j * cov i j| :=
          abs_add_le _ _
      _ ≤ C15 * Aω + 16 * ((R : ℝ) + 1) * M' ^ 2 * C6 * Aω := add_le_add hMean_le hCov_le
      _ = emitK0Quad R M C6 C15 * Aω := by unfold emitK0Quad; ring
  · -- Sub-Gaussian of `Q`
    intro s
    let Q : (Fin t → Bool) × (Fin (t + R) → β) → ℝ := fun p =>
      ∑ i ∈ Y', ∑ j ∈ Y', emitDiff own u Y0 Rvec α p i * N i j * emitDiff own u Y0 Rvec β' p j
    let CQ : Fin t → ℝ := fun l =>
      ∑ i ∈ Y'.filter (fun i => own i = l.1), 4 * M' ^ 2 * kS i
    have hkS0 : ∀ i ∈ Y', 0 ≤ kS i := fun i hi =>
      le_trans (Finset.sum_nonneg fun j _ => hK0 i j) (hkS i hi)
    have hCQ0 : ∀ l, 0 ≤ CQ l := fun l =>
      Finset.sum_nonneg fun i hi =>
        mul_nonneg (by positivity) (hkS0 i (Finset.mem_filter.1 hi).1)
    have hLipQ : BlockLipschitz CQ Q := by
      refine blockLipschitz_of_local_bound Y' own hOwnLt (fun i => 4 * M' ^ 2 * kS i) Q ?_ ?_
      · intro I ξ l x
        exact quad_diff_le (Finset.filter_subset _ Y') hNsymm hNK hK0 hkS hM'0
          (hD_bd α (I, ξ)) (hD_bd α (Function.update I l x, ξ))
          (hD_bd β' (I, ξ)) (hD_bd β' (Function.update I l x, ξ))
          (fun i hiY hiS => emitDiff_update_I_of_ne α I ξ l x (hOwnLt i hiY)
            (fun heq => hiS (Finset.mem_filter.2 ⟨hiY, heq⟩)))
          (fun i hiY hiS => emitDiff_update_I_of_ne β' I ξ l x (hOwnLt i hiY)
            (fun heq => hiS (Finset.mem_filter.2 ⟨hiY, heq⟩)))
      · intro I ξ q x
        exact quad_diff_le (Finset.filter_subset _ Y') hNsymm hNK hK0 hkS hM'0
          (hD_bd α (I, ξ)) (hD_bd α (I, Function.update ξ q x))
          (hD_bd β' (I, ξ)) (hD_bd β' (I, Function.update ξ q x))
          (fun i hiY hiS => emitDiff_update_xi_of_not_mem α I ξ q x (hOwnLt i hiY)
            (fun h => hiS (Finset.mem_filter.2 ⟨hiY, h⟩)))
          (fun i hiY hiS => emitDiff_update_xi_of_not_mem β' I ξ q x (hOwnLt i hiY)
            (fun h => hiS (Finset.mem_filter.2 ⟨hiY, h⟩)))
    have hCQsq : ∑ l : Fin t, CQ l ^ 2 ≤ 16 * M' ^ 4 * (m_cap : ℝ) * (C6 * Aω) := by
      calc ∑ l : Fin t, CQ l ^ 2
          ≤ (m_cap : ℝ) * ∑ i ∈ Y', (4 * M' ^ 2 * kS i) ^ 2 :=
            sum_fiber_sq_le Y' own hOwnLt hOwnCap (fun i => 4 * M' ^ 2 * kS i)
        _ = 16 * M' ^ 4 * (m_cap : ℝ) * ∑ i ∈ Y', kS i ^ 2 := by
            rw [Finset.mul_sum, Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ => by ring
        _ ≤ 16 * M' ^ 4 * (m_cap : ℝ) * (C6 * Aω) :=
            mul_le_mul_of_nonneg_left hkSSq (by positivity)
    refine (hProd t R β ν hν Q CQ hCQ0 hLipQ s).trans (Real.exp_le_exp.2 ?_)
    have hfac : 0 ≤ (R : ℝ) ^ 2 + (qd d)⁻¹ ^ 2 := by positivity
    have hstep := mul_le_mul_of_nonneg_left hCQsq hfac
    have hs2 : 0 ≤ s ^ 2 := sq_nonneg s
    have hstep2 := mul_le_mul_of_nonneg_left hstep hs2
    unfold emitK1Quad
    linarith

end Degree

end N
end SCSparseEmit
end CritFPTAS
