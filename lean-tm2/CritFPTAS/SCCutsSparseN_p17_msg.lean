import CritFPTAS.SCCutsSparseStmts
import CritFPTAS.SCPositiveN_ext_sup
import CritFPTAS.SCHeatN_h12_flip
import CritFPTAS.SCHeatDefs2
import CritFPTAS.SCClockHC
import CritFPTAS.snprobFinal
import Mathlib.Analysis.Convex.SpecificFunctions.Pow

/-!
# CUTS-SPARSE node `[P17-MSG]`: proof (`p17_msg_proof`, frozen type `P17MsgStmt`)

Source: `proof/cuts.md:195-205, 215` (and `monotone.md:3941-3973`).
Proves `CritFPTAS.SCCutsSparse.N.p17_msg_proof : P17MsgStmt d` from `h16 : P16Stmt d`.
Imports only sorry-free modules (`SCCutsSparseStmts` and root modules); never imports `*Nodes`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Finset

namespace CritFPTAS.SCCutsSparse.N

open CritFPTAS CritFPTAS.SCCutsSparse

namespace P17MsgAux

/-! ## Section 1: Analytic helpers (angles, `psiK`, Jensen, Hölder) -/

lemma angY_nonneg {p : ℝ} (hp : 0 ≤ p) : 0 ≤ SCHeat.angY p :=
  Real.artanh_nonneg (Real.sqrt_nonneg p)

lemma tanh_sq_angY {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) :
    Real.tanh (SCHeat.angY p) ^ 2 = p := by
  have hs0 : 0 ≤ Real.sqrt p := Real.sqrt_nonneg p
  have hs1 : Real.sqrt p < 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt hp0 hp1
  unfold SCHeat.angY
  rw [Real.tanh_artanh ⟨by linarith, hs1⟩, Real.sq_sqrt hp0]

lemma angY_eq_of_tanh_sq {x p : ℝ} (hx : 0 ≤ x) (h : Real.tanh x ^ 2 = p) :
    x = SCHeat.angY p := by
  unfold SCHeat.angY
  rw [← h, Real.sqrt_sq (cs_tanh_nonneg hx), Real.artanh_tanh]

lemma angY_zero : SCHeat.angY 0 = 0 := by
  unfold SCHeat.angY; simp

lemma abs_sub_le_two_angY {p p' : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1)
    (hp0' : 0 ≤ p') (hp1' : p' < 1) :
    |p - p'| ≤ 2 * |SCHeat.angY p - SCHeat.angY p'| := by
  have h := cs_tanh_sq_lip (SCHeat.angY p) (SCHeat.angY p')
  rw [tanh_sq_angY hp0 hp1, tanh_sq_angY hp0' hp1'] at h
  exact h

lemma psiK_nonneg {K u : ℝ} (hK : 0 ≤ K) (hu : 0 ≤ u) : 0 ≤ psiK K u := by
  unfold psiK
  linarith [Real.one_le_exp (mul_nonneg hK hu)]

lemma psiK_zero (K : ℝ) : psiK K 0 = 0 := by
  unfold psiK; simp

lemma psiK_mono {K u v : ℝ} (hK : 0 ≤ K) (huv : u ≤ v) : psiK K u ≤ psiK K v := by
  unfold psiK
  linarith [Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left huv hK)]

lemma mul_le_psiK {K u : ℝ} (hK : 0 ≤ K) (hu : 0 ≤ u) : K * u ≤ psiK K u := by
  unfold psiK
  linarith [Real.add_one_le_exp (K * u)]

lemma jensen_cube {Ω : Type*} [Fintype Ω] {π f : Ω → ℝ}
    (hπ0 : ∀ ω, 0 ≤ π ω) (hπ1 : ∑ ω, π ω = 1) (hf : ∀ ω, 0 ≤ f ω) :
    (∑ ω, π ω * f ω) ^ 3 ≤ ∑ ω, π ω * f ω ^ 3 := by
  have hconv : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun t : ℝ => t ^ 3) := convexOn_pow 3
  have h := hconv.map_sum_le (t := Finset.univ) (w := π) (p := f)
    (fun ω _ => hπ0 ω) hπ1 (fun ω _ => hf ω)
  simpa [smul_eq_mul] using h

lemma holder_step {d : ℕ} (hd : 2 ≤ d) {b : ℝ} (hb : 2 < b)
    {α v : Fin d → ℝ} (hα : ∀ i, 0 ≤ α i) (hv : ∀ i, 0 ≤ v i)
    (hnorm : (d : ℝ) ^ (b - 1) * ∑ i, α i ^ b ≤ 1) :
    let q := b / (b - 1)
    ∑ i, α i * v i ≤ ((d : ℝ)⁻¹ * ∑ i, v i ^ q) ^ (1 / q) := by
  intro q
  have hb1 : 1 < b := by linarith
  have hb0 : 0 < b := by linarith
  have hbm1 : 0 < b - 1 := by linarith
  have hq0 : 0 < q := div_pos hb0 hbm1
  have hconj : b.HolderConjugate q := by
    rw [Real.holderConjugate_iff]
    refine ⟨hb1, ?_⟩
    simp only [q, inv_div]
    field_simp
    ring
  have hH := Real.inner_le_Lp_mul_Lq_of_nonneg (s := Finset.univ) hconj
    (fun i _ => hα i) (fun i _ => hv i)
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hsumα0 : 0 ≤ ∑ i : Fin d, α i ^ b :=
    Finset.sum_nonneg fun i _ => Real.rpow_nonneg (hα i) b
  have hsumv0 : 0 ≤ ∑ i : Fin d, v i ^ q :=
    Finset.sum_nonneg fun i _ => Real.rpow_nonneg (hv i) q
  have hdb_pos : 0 < (d : ℝ) ^ (b - 1) := Real.rpow_pos_of_pos hd0 (b - 1)
  have hαle' : ∑ i : Fin d, α i ^ b ≤ (d : ℝ) ^ (-(b - 1)) := by
    rw [Real.rpow_neg hd0.le, inv_eq_one_div, le_div_iff₀ hdb_pos, mul_comm]
    exact hnorm
  have hLp : (∑ i : Fin d, α i ^ b) ^ (1 / b) ≤ ((d : ℝ)⁻¹) ^ (1 / q) := by
    calc (∑ i : Fin d, α i ^ b) ^ (1 / b)
        ≤ ((d : ℝ) ^ (-(b - 1))) ^ (1 / b) :=
          Real.rpow_le_rpow hsumα0 hαle' (by positivity)
      _ = (d : ℝ) ^ (-(b - 1) * (1 / b)) := (Real.rpow_mul hd0.le _ _).symm
      _ = (d : ℝ) ^ (-(1 / q)) := by
          congr 1; simp only [q]; field_simp
      _ = ((d : ℝ)⁻¹) ^ (1 / q) := by
          rw [Real.rpow_neg hd0.le, Real.inv_rpow hd0.le]
  calc ∑ i : Fin d, α i * v i
      ≤ (∑ i : Fin d, α i ^ b) ^ (1 / b) * (∑ i : Fin d, v i ^ q) ^ (1 / q) := hH
    _ ≤ ((d : ℝ)⁻¹) ^ (1 / q) * (∑ i : Fin d, v i ^ q) ^ (1 / q) :=
        mul_le_mul_of_nonneg_right hLp (Real.rpow_nonneg hsumv0 _)
    _ = ((d : ℝ)⁻¹ * ∑ i : Fin d, v i ^ q) ^ (1 / q) :=
        (Real.mul_rpow (inv_nonneg.2 hd0.le) hsumv0).symm

/-! ## Section 2: Partition function factorization and single-edge marginal identity -/

section GraphHC

variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

lemma isIndep_union_of_no_edges {A B I₁ I₂ : Finset V}
    (hno : ∀ u ∈ A, ∀ v ∈ B, ¬ G.Adj u v)
    (hI₁ : I₁ ⊆ A) (hI₂ : I₂ ⊆ B) :
    IsIndep G (I₁ ∪ I₂) ↔ IsIndep G I₁ ∧ IsIndep G I₂ := by
  constructor
  · intro h
    exact ⟨fun x hx y hy => h x (mem_union_left _ hx) y (mem_union_left _ hy),
      fun x hx y hy => h x (mem_union_right _ hx) y (mem_union_right _ hy)⟩
  · rintro ⟨h1, h2⟩ x hx y hy
    rcases mem_union.1 hx with hx | hx <;> rcases mem_union.1 hy with hy | hy
    · exact h1 x hx y hy
    · exact hno x (hI₁ hx) y (hI₂ hy)
    · exact fun hadj => hno y (hI₁ hy) x (hI₂ hx) hadj.symm
    · exact h2 x hx y hy

lemma Zw_union_of_no_edges (lam : V → ℝ) {A B : Finset V}
    (hdisj : Disjoint A B) (hno : ∀ u ∈ A, ∀ v ∈ B, ¬ G.Adj u v) :
    SCClock.Zw G lam (A ∪ B) = SCClock.Zw G lam A * SCClock.Zw G lam B := by
  unfold SCClock.Zw
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  symm
  refine Finset.sum_nbij' (fun p => p.1 ∪ p.2) (fun I => (I ∩ A, I ∩ B)) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨I₁, I₂⟩ hp
    obtain ⟨h1, h2⟩ := mem_product.1 hp
    obtain ⟨h1s, h1i⟩ := SCClock.mem_indepSets.1 h1
    obtain ⟨h2s, h2i⟩ := SCClock.mem_indepSets.1 h2
    refine SCClock.mem_indepSets.2 ⟨union_subset_union h1s h2s,
      (isIndep_union_of_no_edges G hno h1s h2s).2 ⟨h1i, h2i⟩⟩
  · intro I hI
    obtain ⟨hIs, hIi⟩ := SCClock.mem_indepSets.1 hI
    refine mem_product.2 ⟨SCClock.mem_indepSets.2 ⟨inter_subset_right,
      fun x hx y hy => hIi x (mem_inter.1 hx).1 y (mem_inter.1 hy).1⟩,
      SCClock.mem_indepSets.2 ⟨inter_subset_right,
      fun x hx y hy => hIi x (mem_inter.1 hx).1 y (mem_inter.1 hy).1⟩⟩
  · rintro ⟨I₁, I₂⟩ hp
    obtain ⟨h1, h2⟩ := mem_product.1 hp
    have h1s : I₁ ⊆ A := (SCClock.mem_indepSets.1 h1).1
    have h2s : I₂ ⊆ B := (SCClock.mem_indepSets.1 h2).1
    refine Prod.ext ?_ ?_
    · ext u
      simp only [mem_inter, mem_union]
      exact ⟨fun ⟨hu, huA⟩ => hu.elim id fun hu2 =>
        absurd (h2s hu2) (Finset.disjoint_left.1 hdisj huA),
        fun hu => ⟨Or.inl hu, h1s hu⟩⟩
    · ext u
      simp only [mem_inter, mem_union]
      exact ⟨fun ⟨hu, huB⟩ => hu.elim (fun hu1 =>
        absurd (h1s hu1) (Finset.disjoint_right.1 hdisj huB)) id,
        fun hu => ⟨Or.inr hu, h2s hu⟩⟩
  · intro I hI
    have hIs : I ⊆ A ∪ B := (SCClock.mem_indepSets.1 hI).1
    ext u
    simp only [mem_union, mem_inter]
    constructor
    · rintro (⟨hu, -⟩ | ⟨hu, -⟩) <;> exact hu
    · intro hu
      rcases mem_union.1 (hIs hu) with huA | huB
      · exact Or.inl ⟨hu, huA⟩
      · exact Or.inr ⟨hu, huB⟩
  · rintro ⟨I₁, I₂⟩ hp
    obtain ⟨h1, h2⟩ := mem_product.1 hp
    have h1s : I₁ ⊆ A := (SCClock.mem_indepSets.1 h1).1
    have h2s : I₂ ⊆ B := (SCClock.mem_indepSets.1 h2).1
    exact (Finset.prod_union (hdisj.mono h1s h2s)).symm

lemma Zw_empty (lam : V → ℝ) : SCClock.Zw G lam ∅ = 1 := by
  unfold SCClock.Zw
  have h : indepSets G (∅ : Finset V) = {∅} := by
    ext I
    rw [SCClock.mem_indepSets, mem_singleton]
    exact ⟨fun ⟨h, _⟩ => subset_empty.1 h,
      fun h => by subst h; exact ⟨empty_subset _, fun x hx => absurd hx (notMem_empty x)⟩⟩
  rw [h, sum_singleton, prod_empty]

lemma Zw_biUnion_of_no_edges {ι : Type*} [DecidableEq ι] (lam : V → ℝ)
    (S : Finset ι) (A : ι → Finset V)
    (hdisj : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (A i) (A j))
    (hno : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ∀ u ∈ A i, ∀ v ∈ A j, ¬ G.Adj u v) :
    SCClock.Zw G lam (S.biUnion A) = ∏ i ∈ S, SCClock.Zw G lam (A i) := by
  induction S using Finset.induction_on with
  | empty => simp [Zw_empty]
  | insert i s hi ih =>
    rw [Finset.biUnion_insert, Finset.prod_insert hi]
    have hdisj' : Disjoint (A i) (s.biUnion A) := by
      rw [Finset.disjoint_biUnion_right]
      exact fun j hj => hdisj i (mem_insert_self _ _) j (mem_insert_of_mem hj) (fun h => hi (h ▸ hj))
    have hno' : ∀ u ∈ A i, ∀ v ∈ s.biUnion A, ¬ G.Adj u v := by
      intro u hu v hv
      obtain ⟨j, hj, hvj⟩ := mem_biUnion.1 hv
      exact hno i (mem_insert_self _ _) j (mem_insert_of_mem hj) (fun h => hi (h ▸ hj)) u hu v hvj
    rw [Zw_union_of_no_edges G lam hdisj' hno', ih]
    · intro a ha b hb hab
      exact hdisj a (mem_insert_of_mem ha) b (mem_insert_of_mem hb) hab
    · intro a ha b hb hab
      exact hno a (mem_insert_of_mem ha) b (mem_insert_of_mem hb) hab

/-- Single-edge bridge marginal identity (`SCHeat.marg_nbr` on general graph subsets):
if `A` and `B` are disjoint, `x ∉ B`, `a ∉ A`, `G.Adj x a`, and `{x, a}` is the only possible
edge between `A` and `B`, then `hcOcc (A ∪ B) a = (1 - hcOcc (A ∪ B) x) * hcOcc B a`. -/
lemma hcOcc_child_cut {lam : V → ℝ} (hlam : ∀ v, 0 ≤ lam v) {A B : Finset V} {x a : V}
    (hdisj : Disjoint A B) (hxB : x ∉ B) (haA : a ∉ A) (hxa : G.Adj x a)
    (hcut : ∀ u ∈ A, ∀ v ∈ B, G.Adj u v → u = x ∧ v = a) :
    SCClock.hcOcc G lam (A ∪ B) a =
      (1 - SCClock.hcOcc G lam (A ∪ B) x) * SCClock.hcOcc G lam B a := by
  have hZAB : 0 < SCClock.Zw G lam (A ∪ B) := SCClock.Zw_pos hlam (A ∪ B)
  have hZB : 0 < SCClock.Zw G lam B := SCClock.Zw_pos hlam B
  set W₀ : ℝ := ∑ I₁ ∈ (indepSets G A).filter (fun I₁ => x ∉ I₁), ∏ u ∈ I₁, lam u with hW₀
  have hsplit : ∀ (f : Finset V → Finset V → ℝ),
      ∑ I ∈ indepSets G (A ∪ B), (∏ u ∈ I, lam u) * f (I ∩ A) (I ∩ B) =
        ∑ I₁ ∈ indepSets G A, (∏ u ∈ I₁, lam u) *
          ∑ I₂ ∈ (indepSets G B).filter (fun I₂ => ¬ (x ∈ I₁ ∧ a ∈ I₂)),
            (∏ u ∈ I₂, lam u) * f I₁ I₂ := by
    intro f
    have hinner : ∀ I₁ ∈ indepSets G A,
        (∏ u ∈ I₁, lam u) *
          ∑ I₂ ∈ (indepSets G B).filter (fun I₂ => ¬ (x ∈ I₁ ∧ a ∈ I₂)),
            (∏ u ∈ I₂, lam u) * f I₁ I₂ =
        ∑ I₂ ∈ (indepSets G B).filter (fun I₂ => ¬ (x ∈ I₁ ∧ a ∈ I₂)),
          (∏ u ∈ I₁ ∪ I₂, lam u) * f I₁ I₂ := by
      intro I₁ hI₁
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun I₂ hI₂ => ?_
      have h1s : I₁ ⊆ A := (SCClock.mem_indepSets.1 hI₁).1
      have h2s : I₂ ⊆ B := (SCClock.mem_indepSets.1 (mem_filter.1 hI₂).1).1
      rw [Finset.prod_union (hdisj.mono h1s h2s), mul_assoc]
    rw [Finset.sum_congr rfl hinner]
    rw [← Finset.sum_sigma (s := indepSets G A)
      (t := fun I₁ => (indepSets G B).filter (fun I₂ => ¬ (x ∈ I₁ ∧ a ∈ I₂)))
      (f := fun p => (∏ u ∈ p.1 ∪ p.2, lam u) * f p.1 p.2)]
    symm
    refine Finset.sum_nbij' (fun p => p.1 ∪ p.2) (fun I => ⟨I ∩ A, I ∩ B⟩) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨I₁, I₂⟩ hp
      simp only [mem_sigma, mem_filter] at hp
      obtain ⟨hI₁, hI₂, hno⟩ := hp
      obtain ⟨h1s, h1i⟩ := SCClock.mem_indepSets.1 hI₁
      obtain ⟨h2s, h2i⟩ := SCClock.mem_indepSets.1 hI₂
      refine SCClock.mem_indepSets.2 ⟨union_subset_union h1s h2s, ?_⟩
      intro u hu v hv hadj
      rcases mem_union.1 hu with hu | hu <;> rcases mem_union.1 hv with hv | hv
      · exact h1i u hu v hv hadj
      · obtain ⟨rfl, rfl⟩ := hcut u (h1s hu) v (h2s hv) hadj
        exact hno ⟨hu, hv⟩
      · obtain ⟨rfl, rfl⟩ := hcut v (h1s hv) u (h2s hu) hadj.symm
        exact hno ⟨hv, hu⟩
      · exact h2i u hu v hv hadj
    · intro I hI
      obtain ⟨hIs, hIi⟩ := SCClock.mem_indepSets.1 hI
      simp only [mem_sigma, mem_filter]
      refine ⟨SCClock.mem_indepSets.2 ⟨inter_subset_right,
          fun u hu v hv => hIi u (mem_inter.1 hu).1 v (mem_inter.1 hv).1⟩,
        SCClock.mem_indepSets.2 ⟨inter_subset_right,
          fun u hu v hv => hIi u (mem_inter.1 hu).1 v (mem_inter.1 hv).1⟩, ?_⟩
      rintro ⟨hxI, haI⟩
      exact hIi x (mem_inter.1 hxI).1 a (mem_inter.1 haI).1 hxa
    · rintro ⟨I₁, I₂⟩ hp
      simp only [mem_sigma, mem_filter] at hp
      have h1s : I₁ ⊆ A := (SCClock.mem_indepSets.1 hp.1).1
      have h2s : I₂ ⊆ B := (SCClock.mem_indepSets.1 hp.2.1).1
      refine Sigma.ext ?_ (heq_of_eq ?_)
      · ext u; simp only [mem_inter, mem_union]
        exact ⟨fun ⟨hu, huA⟩ => hu.elim id fun hu2 =>
          absurd (h2s hu2) (Finset.disjoint_left.1 hdisj huA),
          fun hu => ⟨Or.inl hu, h1s hu⟩⟩
      · ext u; simp only [mem_inter, mem_union]
        exact ⟨fun ⟨hu, huB⟩ => hu.elim (fun hu1 =>
          absurd (h1s hu1) (Finset.disjoint_right.1 hdisj huB)) id,
          fun hu => ⟨Or.inr hu, h2s hu⟩⟩
    · intro I hI
      have hIs : I ⊆ A ∪ B := (SCClock.mem_indepSets.1 hI).1
      ext u; simp only [mem_union, mem_inter]
      exact ⟨fun h => h.elim (fun h => h.1) (fun h => h.1),
        fun hu => (mem_union.1 (hIs hu)).elim (fun h => Or.inl ⟨hu, h⟩) (fun h => Or.inr ⟨hu, h⟩)⟩
    · rintro ⟨I₁, I₂⟩ hp
      simp only [mem_sigma, mem_filter] at hp
      have h1s : I₁ ⊆ A := (SCClock.mem_indepSets.1 hp.1).1
      have h2s : I₂ ⊆ B := (SCClock.mem_indepSets.1 hp.2.1).1
      have e1 : (I₁ ∪ I₂) ∩ A = I₁ := by
        ext u; simp only [mem_inter, mem_union]
        exact ⟨fun ⟨hu, huA⟩ => hu.elim id fun hu2 =>
          absurd (h2s hu2) (Finset.disjoint_left.1 hdisj huA),
          fun hu => ⟨Or.inl hu, h1s hu⟩⟩
      have e2 : (I₁ ∪ I₂) ∩ B = I₂ := by
        ext u; simp only [mem_inter, mem_union]
        exact ⟨fun ⟨hu, huB⟩ => hu.elim (fun hu1 =>
          absurd (h1s hu1) (Finset.disjoint_right.1 hdisj huB)) id,
          fun hu => ⟨Or.inr hu, h2s hu⟩⟩
      rw [e1, e2]
  -- Apply `hsplit` to `occ a`
  have hnum_a : ∑ I ∈ indepSets G (A ∪ B), (∏ u ∈ I, lam u) * SCClock.occ a I =
      W₀ * ∑ I₂ ∈ indepSets G B, (∏ u ∈ I₂, lam u) * SCClock.occ a I₂ := by
    have hocc : ∀ I ∈ indepSets G (A ∪ B), SCClock.occ a I = SCClock.occ a (I ∩ B) := by
      intro I hI
      have hIs : I ⊆ A ∪ B := (SCClock.mem_indepSets.1 hI).1
      unfold SCClock.occ
      by_cases haI : a ∈ I
      · have haB : a ∈ B := (mem_union.1 (hIs haI)).resolve_left haA
        simp [haI, haB]
      · simp [haI]
    rw [Finset.sum_congr rfl fun I hI => by rw [hocc I hI], hsplit (fun _ I₂ => SCClock.occ a I₂)]
    rw [hW₀, Finset.sum_filter, Finset.sum_mul]
    refine Finset.sum_congr rfl fun I₁ _ => ?_
    by_cases hx1 : x ∈ I₁
    · rw [if_neg (not_not.2 hx1), zero_mul]
      have hzero : ∑ I₂ ∈ (indepSets G B).filter (fun I₂ => ¬ (x ∈ I₁ ∧ a ∈ I₂)),
          (∏ u ∈ I₂, lam u) * SCClock.occ a I₂ = 0 := by
        refine Finset.sum_eq_zero fun I₂ hI₂ => ?_
        have ha2 : a ∉ I₂ := fun ha2 => (mem_filter.1 hI₂).2 ⟨hx1, ha2⟩
        simp [SCClock.occ, ha2]
      rw [hzero, mul_zero]
    · rw [if_pos hx1]
      have hfilt : (indepSets G B).filter (fun I₂ => ¬ (x ∈ I₁ ∧ a ∈ I₂)) = indepSets G B :=
        Finset.filter_true_of_mem fun _ _ h => hx1 h.1
      rw [hfilt]
  -- Apply `hsplit` to `1 - occ x`
  have hnum_x : SCClock.Zw G lam (A ∪ B) -
      ∑ I ∈ indepSets G (A ∪ B), (∏ u ∈ I, lam u) * SCClock.occ x I =
      W₀ * SCClock.Zw G lam B := by
    have hsub : SCClock.Zw G lam (A ∪ B) -
        ∑ I ∈ indepSets G (A ∪ B), (∏ u ∈ I, lam u) * SCClock.occ x I =
        ∑ I ∈ indepSets G (A ∪ B), (∏ u ∈ I, lam u) * (1 - SCClock.occ x (I ∩ A)) := by
      unfold SCClock.Zw
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun I hI => ?_
      have hIs : I ⊆ A ∪ B := (SCClock.mem_indepSets.1 hI).1
      have hox : SCClock.occ x I = SCClock.occ x (I ∩ A) := by
        unfold SCClock.occ
        by_cases hxI : x ∈ I
        · have hxA : x ∈ A := (mem_union.1 (hIs hxI)).resolve_right hxB
          simp [hxI, hxA]
        · simp [hxI]
      rw [hox]; ring
    rw [hsub, hsplit (fun I₁ _ => 1 - SCClock.occ x I₁), hW₀, Finset.sum_filter, Finset.sum_mul]
    refine Finset.sum_congr rfl fun I₁ _ => ?_
    by_cases hx1 : x ∈ I₁
    · rw [if_neg (not_not.2 hx1), zero_mul]
      have hzero : ∑ I₂ ∈ (indepSets G B).filter (fun I₂ => ¬ (x ∈ I₁ ∧ a ∈ I₂)),
          (∏ u ∈ I₂, lam u) * (1 - SCClock.occ x I₁) = 0 :=
        Finset.sum_eq_zero fun _ _ => by simp [SCClock.occ, hx1]
      rw [hzero, mul_zero]
    · rw [if_pos hx1]
      have hfilt : (indepSets G B).filter (fun I₂ => ¬ (x ∈ I₁ ∧ a ∈ I₂)) = indepSets G B :=
        Finset.filter_true_of_mem fun _ _ h => hx1 h.1
      rw [hfilt]
      unfold SCClock.Zw
      simp [SCClock.occ, hx1]
  unfold SCClock.hcOcc SCClock.hcE
  have e1 : 1 - (∑ I ∈ indepSets G (A ∪ B), (∏ u ∈ I, lam u) * SCClock.occ x I) /
      SCClock.Zw G lam (A ∪ B) =
      (SCClock.Zw G lam (A ∪ B) -
        ∑ I ∈ indepSets G (A ∪ B), (∏ u ∈ I, lam u) * SCClock.occ x I) /
      SCClock.Zw G lam (A ∪ B) := by
    field_simp
  rw [e1, hnum_x, hnum_a]
  field_simp

end GraphHC

/-! ## Section 3: Full ball tree geometry and spatial Markov reduction -/

section BallGeom

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Simple paths from `x` of length `< s` (at most `s` vertices). -/
def pInt (x : V) (s : ℕ) : Finset (List V) :=
  (Walks.pfrom G x).filter (fun p => p.length ≤ s)

/-- Strict interior vertices of the ball of radius `s` at `x`. -/
def ballU (x : V) (s : ℕ) : Finset V :=
  (pInt G x s).image (fun p => p.getLastD x)

/-- Descendant subtree of a simple path `p` inside the strict interior of the ball. -/
def ballSub (x : V) (s : ℕ) (p : List V) : Finset V :=
  ((pInt G x s).filter (fun q => p <+: q)).image (fun q => q.getLastD x)

/-- Forward children of a path `p` (neighbours of its endpoint not already on `p`). -/
def ballCh (x : V) (p : List V) : Finset V :=
  (G.neighborFinset (p.getLastD x)).filter (fun w => w ∉ p)

lemma pfrom_ne_nil {x : V} {p : List V} (hp : p ∈ Walks.pfrom G x) : p ≠ [] := by
  intro h; have := (Walks.mem_pfrom.1 hp).1; rw [h] at this; simp at this

lemma getLastD_eq_getLast {x : V} {p : List V} (hp : p ≠ []) : p.getLastD x = p.getLast hp := by
  rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hp]; rfl

lemma pfrom_prefix {x : V} {p q : List V} (hq : q ∈ Walks.pfrom G x)
    (hpq : p <+: q) (hpne : p ≠ []) : p ∈ Walks.pfrom G x := by
  obtain ⟨hhd, hnd, hch⟩ := Walks.mem_pfrom.1 hq
  obtain ⟨t, rfl⟩ := hpq
  refine Walks.mem_pfrom.2 ⟨?_, (List.nodup_append.1 hnd).1, hch.prefix ⟨t, rfl⟩⟩
  rwa [List.head?_append_of_ne_nil _ hpne] at hhd

lemma pInt_prefix {x : V} {s : ℕ} {p q : List V} (hq : q ∈ pInt G x s)
    (hpq : p <+: q) (hpne : p ≠ []) : p ∈ pInt G x s := by
  obtain ⟨hqf, hqlen⟩ := mem_filter.1 hq
  exact mem_filter.2 ⟨pfrom_prefix G hqf hpq hpne, hpq.length_le.trans hqlen⟩

lemma pfrom_concat {x : V} {p : List V} (hp : p ∈ Walks.pfrom G x)
    {w : V} (hw : w ∉ p) (hadj : G.Adj (p.getLastD x) w) :
    p ++ [w] ∈ Walks.pfrom G x := by
  obtain ⟨hhd, hnd, hch⟩ := Walks.mem_pfrom.1 hp
  have hpne : p ≠ [] := pfrom_ne_nil G hp
  rw [getLastD_eq_getLast hpne] at hadj
  refine Walks.mem_pfrom.2 ⟨by rwa [List.head?_append_of_ne_nil _ hpne],
    List.nodup_append.2 ⟨hnd, List.nodup_singleton w, fun a ha b hb => by
      rw [List.mem_singleton.1 hb]; exact fun h => hw (h ▸ ha)⟩,
    List.isChain_append.2 ⟨hch, List.isChain_singleton w, fun a ha b hb => by
      rw [List.getLast?_eq_some_getLast hpne] at ha
      simp only [Option.mem_def, Option.some.injEq] at ha
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hb
      subst ha; subst hb; exact hadj⟩⟩

lemma pfrom_nil_mem (x : V) : [x] ∈ Walks.pfrom G x :=
  Walks.mem_pfrom.2 ⟨rfl, List.nodup_singleton x, List.isChain_singleton x⟩

/-- In a full ball, if `w ∈ p` is adjacent to `p.getLast`, then `p` ends with `[w, p.getLast]`. -/
lemma fullBall_mem_adj_parent {d : ℕ} {x : V} {s : ℕ} (hball : SCCutsPre.FullBall G d x s)
    {p : List V} (hp : p ∈ pInt G x s) {w : V} (hwp : w ∈ p)
    (hadj : G.Adj (p.getLastD x) w) :
    ∃ A : List V, p = A ++ [w, p.getLastD x] := by
  obtain ⟨hpf, hplen⟩ := mem_filter.1 hp
  obtain ⟨hhd, hnd, hch⟩ := Walks.mem_pfrom.1 hpf
  have hpne : p ≠ [] := pfrom_ne_nil G hpf
  set u := p.getLastD x with hu_def
  have hu : p.getLast hpne = u := (getLastD_eq_getLast hpne).symm
  obtain ⟨A, B, hpAB⟩ := List.append_of_mem hwp
  have hBne : B ≠ [] := by
    rintro rfl
    have hwu : w = u := by
      have h1 := congrArg List.getLast? hpAB
      rw [List.getLast?_eq_some_getLast hpne, hu, List.getLast?_concat] at h1
      exact (Option.some.inj h1).symm
    exact hadj.ne hwu.symm
  have hAw_pre : A ++ [w] <+: p := ⟨B, by rw [hpAB]; simp⟩
  have hAw_ne : A ++ [w] ≠ [] := by simp
  have hAw_f : A ++ [w] ∈ Walks.pfrom G x := pfrom_prefix G hpf hAw_pre hAw_ne
  have huB : u ∈ B := by
    have hlast : u = B.getLast hBne := by
      have h1 := congrArg List.getLast? hpAB
      rw [List.getLast?_eq_some_getLast hpne, hu,
        List.getLast?_append_of_ne_nil _ (List.cons_ne_nil w B),
        List.getLast?_cons_of_ne_nil hBne, List.getLast?_eq_some_getLast hBne] at h1
      exact Option.some.inj h1
    rw [hlast]; exact List.getLast_mem hBne
  have hu_not : u ∉ A ++ [w] := by
    have h1 : ((A ++ [w]) ++ B).Nodup := by simpa [hpAB] using hnd
    intro hmem
    exact (List.nodup_append.1 h1).2.2 u hmem u huB rfl
  have hqf : (A ++ [w]) ++ [u] ∈ Walks.pfrom G x :=
    pfrom_concat G hAw_f hu_not (by rw [List.getLastD_concat]; exact hadj.symm)
  have hqlen : ((A ++ [w]) ++ [u]).length ≤ s + 1 := by
    have h1 : p.length = A.length + 1 + B.length := by rw [hpAB]; simp; omega
    have h2 : 1 ≤ B.length := List.length_pos_iff.2 hBne
    simp only [List.length_append, List.length_singleton]; omega
  have hqlast : ((A ++ [w]) ++ [u]).getLastD x = p.getLastD x := by
    rw [List.getLastD_concat, ← hu_def]
  have hqp : (A ++ [w]) ++ [u] = p := hball.2 _ hqf p hpf hqlen (by omega) hqlast
  exact ⟨A, by simpa [List.append_assoc] using hqp.symm⟩

/-- In a full ball, two interior vertices are adjacent iff one path extends the other by one step. -/
lemma fullBall_adj_iff {d : ℕ} {x : V} {s : ℕ} (hball : SCCutsPre.FullBall G d x s)
    {q₁ q₂ : List V} (hq₁ : q₁ ∈ pInt G x s) (hq₂ : q₂ ∈ pInt G x s) :
    G.Adj (q₁.getLastD x) (q₂.getLastD x) ↔
      q₂ = q₁ ++ [q₂.getLastD x] ∨ q₁ = q₂ ++ [q₁.getLastD x] := by
  constructor
  · intro hadj
    obtain ⟨hf₁, hl₁⟩ := mem_filter.1 hq₁
    obtain ⟨hf₂, hl₂⟩ := mem_filter.1 hq₂
    have hdir : ∀ {p₁ p₂ : List V}, p₁ ∈ pInt G x s → p₂ ∈ pInt G x s →
        p₁.length ≤ p₂.length → G.Adj (p₁.getLastD x) (p₂.getLastD x) →
        p₂ = p₁ ++ [p₂.getLastD x] := by
      intro p₁ p₂ hp₁ hp₂ hle ha
      obtain ⟨hpf₁, hpl₁⟩ := mem_filter.1 hp₁
      obtain ⟨hpf₂, hpl₂⟩ := mem_filter.1 hp₂
      by_cases hmem : p₁.getLastD x ∈ p₂
      · obtain ⟨A, hA⟩ := fullBall_mem_adj_parent G hball hp₂ hmem ha.symm
        have hAp : A ++ [p₁.getLastD x] ∈ Walks.pfrom G x :=
          pfrom_prefix G hpf₂ ⟨[p₂.getLastD x], by simpa [List.append_assoc] using hA.symm⟩ (by simp)
        have hAlen : (A ++ [p₁.getLastD x]).length ≤ s + 1 := by
          have := congrArg List.length hA
          simp only [List.length_append, List.length_cons, List.length_nil] at this ⊢
          omega
        have hAeq : A ++ [p₁.getLastD x] = p₁ :=
          hball.2 _ hAp p₁ hpf₁ hAlen (by omega) (by rw [List.getLastD_concat])
        rw [hA, show A ++ [p₁.getLastD x, p₂.getLastD x] = (A ++ [p₁.getLastD x]) ++ [p₂.getLastD x] by
          simp, hAeq, List.getLastD_concat]
      · have hqf := pfrom_concat G hpf₂ hmem ha.symm
        have hqlen : (p₂ ++ [p₁.getLastD x]).length ≤ s + 1 := by simp; omega
        have heq := hball.2 _ hqf p₁ hpf₁ hqlen (by omega) (by rw [List.getLastD_concat])
        have := congrArg List.length heq
        simp only [List.length_append, List.length_singleton] at this
        omega
    rcases le_total q₁.length q₂.length with hle | hle
    · exact Or.inl (hdir hq₁ hq₂ hle hadj)
    · exact Or.inr (hdir hq₂ hq₁ hle hadj.symm)
  · rintro (heq | heq)
    · have hf₂ := (mem_filter.1 hq₂).1
      have hch := (Walks.mem_pfrom.1 hf₂).2.2
      rw [heq] at hch
      have hne := pfrom_ne_nil G (mem_filter.1 hq₁).1
      have hrel := (List.isChain_append.1 hch).2.2
      rw [getLastD_eq_getLast hne]
      exact hrel _ (by rw [List.getLast?_eq_some_getLast hne]; rfl) _ (by simp)
    · have hf₁ := (mem_filter.1 hq₁).1
      have hch := (Walks.mem_pfrom.1 hf₁).2.2
      rw [heq] at hch
      have hne := pfrom_ne_nil G (mem_filter.1 hq₂).1
      have hrel := (List.isChain_append.1 hch).2.2
      rw [getLastD_eq_getLast hne]
      exact (hrel _ (by rw [List.getLast?_eq_some_getLast hne]; rfl) _ (by simp)).symm

lemma ballU_disj_sphere {d : ℕ} {x : V} {s : ℕ} (hball : SCCutsPre.FullBall G d x s) :
    Disjoint (ballU G x s) (SCLarge.sphere G x s) := by
  rw [Finset.disjoint_left]
  intro u huU huS
  obtain ⟨p, hp, rfl⟩ := mem_image.1 huU
  obtain ⟨q, hq, hqu⟩ := mem_image.1 huS
  obtain ⟨hpf, hplen⟩ := mem_filter.1 hp
  obtain ⟨hqf, hqlen⟩ := mem_filter.1 hq
  have heq := hball.2 p hpf q hqf (by omega) (by omega) hqu.symm
  rw [heq] at hplen; omega

lemma ballU_adj_mem {d : ℕ} {x : V} {s : ℕ} (hball : SCCutsPre.FullBall G d x s)
    {u w : V} (hu : u ∈ ballU G x s) (hadj : G.Adj u w) :
    w ∈ ballU G x s ∪ SCLarge.sphere G x s := by
  obtain ⟨p, hp, rfl⟩ := mem_image.1 hu
  obtain ⟨hpf, hplen⟩ := mem_filter.1 hp
  by_cases hwp : w ∈ p
  · obtain ⟨A, hA⟩ := fullBall_mem_adj_parent G hball hp hwp hadj
    have hAw : A ++ [w] ∈ pInt G x s :=
      pInt_prefix G hp ⟨[p.getLastD x], by simpa [List.append_assoc] using hA.symm⟩ (by simp)
    exact mem_union_left _ (mem_image.2 ⟨A ++ [w], hAw, List.getLastD_concat⟩)
  · have hqf := pfrom_concat G hpf hwp hadj
    rcases lt_or_eq_of_le hplen with hlt | heq
    · refine mem_union_left _ (mem_image.2 ⟨p ++ [w], mem_filter.2 ⟨hqf, by simp; omega⟩,
        List.getLastD_concat⟩)
    · refine mem_union_right _ (mem_image.2 ⟨p ++ [w], mem_filter.2 ⟨hqf, by simp [heq]⟩,
        List.getLastD_concat⟩)

lemma ballSub_subset_ballU (x : V) (s : ℕ) (p : List V) :
    ballSub G x s p ⊆ ballU G x s :=
  image_subset_image (filter_subset _ _)

lemma ballSub_nil {x : V} {s : ℕ} (hs : 1 ≤ s) :
    ballSub G x s [x] = ballU G x s := by
  unfold ballSub ballU
  congr 1
  refine Finset.filter_true_of_mem fun q hq => ?_
  have hhd := (Walks.mem_pfrom.1 (mem_filter.1 hq).1).1
  cases q with
  | nil => simp at hhd
  | cons y rest =>
    simp only [List.head?_cons, Option.some.injEq] at hhd
    subst hhd; exact ⟨rest, rfl⟩

lemma ballSub_eq_empty_of_len_gt {x : V} {s : ℕ} {p : List V} (hlen : s < p.length) :
    ballSub G x s p = ∅ := by
  unfold ballSub
  rw [Finset.image_eq_empty, Finset.filter_eq_empty_iff]
  intro q hq hpq
  have hql := (mem_filter.1 hq).2
  have := hpq.length_le
  omega

lemma getLastD_mem_ballSub {x : V} {s : ℕ} {p : List V} (hp : p ∈ pInt G x s) :
    p.getLastD x ∈ ballSub G x s p :=
  mem_image.2 ⟨p, mem_filter.2 ⟨hp, List.prefix_refl p⟩, rfl⟩

lemma ballSub_erase {d : ℕ} {x : V} {s : ℕ} (hball : SCCutsPre.FullBall G d x s)
    {p : List V} (hp : p ∈ pInt G x s) :
    (ballSub G x s p).erase (p.getLastD x) =
      (ballCh G x p).biUnion (fun w => ballSub G x s (p ++ [w])) := by
  obtain ⟨hpf, hplen⟩ := mem_filter.1 hp
  have hpne : p ≠ [] := pfrom_ne_nil G hpf
  ext u
  simp only [mem_erase, mem_biUnion, ballSub, ballCh, mem_image, mem_filter,
    SimpleGraph.mem_neighborFinset]
  constructor
  · rintro ⟨hne, q, ⟨hq, hpq⟩, rfl⟩
    obtain ⟨t, rfl⟩ := hpq
    cases t with
    | nil =>
      rw [List.append_nil] at hne
      exact absurd rfl hne
    | cons w rest =>
      have hqf := (mem_filter.1 hq).1
      obtain ⟨-, hnd, hch⟩ := Walks.mem_pfrom.1 hqf
      have hrel := (List.isChain_append.1 hch).2.2
      have hadj : G.Adj (p.getLastD x) w := by
        rw [getLastD_eq_getLast hpne]
        exact hrel _ (by rw [List.getLast?_eq_some_getLast hpne]; rfl) _ (by simp)
      have hwnot : w ∉ p := fun h =>
        (List.nodup_append.1 hnd).2.2 w h w List.mem_cons_self rfl
      refine ⟨w, ⟨hadj, hwnot⟩, p ++ w :: rest, ⟨hq, ⟨rest, by simp⟩⟩, rfl⟩
  · rintro ⟨w, ⟨-, -⟩, q, ⟨hq, hpq⟩, rfl⟩
    refine ⟨fun heq => ?_, q, ⟨hq, (List.prefix_append p [w]).trans hpq⟩, rfl⟩
    have hqf := (mem_filter.1 hq).1
    have hql := (mem_filter.1 hq).2
    have hqp : q = p := hball.2 q hqf p hpf (by omega) (by omega) heq
    have := hpq.length_le
    rw [hqp] at this
    simp at this

lemma ballSub_disj_nonadj {d : ℕ} {x : V} {s : ℕ} (hball : SCCutsPre.FullBall G d x s)
    {p : List V} {w₁ w₂ : V} (hne : w₁ ≠ w₂) :
    Disjoint (ballSub G x s (p ++ [w₁])) (ballSub G x s (p ++ [w₂])) ∧
      ∀ u ∈ ballSub G x s (p ++ [w₁]), ∀ v ∈ ballSub G x s (p ++ [w₂]), ¬ G.Adj u v := by
  have hprefix_ne : ∀ {u₁ u₂ : V}, u₁ ≠ u₂ → ∀ {q₁ q₂ : List V}, p ++ [u₁] <+: q₁ → p ++ [u₂] <+: q₂ →
      ¬ (q₁ <+: q₂) := by
    intro u₁ u₂ hu q₁ q₂ h1 h2 h12
    have h3 : p ++ [u₁] <+: q₂ := h1.trans h12
    have h4 := List.prefix_of_prefix_length_le h3 h2 (by simp)
    have h5 := h4.eq_of_length (by simp)
    exact hu (List.singleton_injective (List.append_cancel_left h5))
  constructor
  · rw [Finset.disjoint_left]
    intro u hu1 hu2
    obtain ⟨q₁, hq₁, rfl⟩ := mem_image.1 hu1
    obtain ⟨q₂, hq₂, heq⟩ := mem_image.1 hu2
    obtain ⟨hq₁i, h1⟩ := mem_filter.1 hq₁
    obtain ⟨hq₂i, h2⟩ := mem_filter.1 hq₂
    have hqeq : q₁ = q₂ := hball.2 q₁ (mem_filter.1 hq₁i).1 q₂ (mem_filter.1 hq₂i).1
      (by have := (mem_filter.1 hq₁i).2; omega) (by have := (mem_filter.1 hq₂i).2; omega) heq.symm
    exact hprefix_ne hne h1 h2 (hqeq ▸ List.prefix_refl _)
  · intro u hu1 v hu2 hadj
    obtain ⟨q₁, hq₁, rfl⟩ := mem_image.1 hu1
    obtain ⟨q₂, hq₂, rfl⟩ := mem_image.1 hu2
    obtain ⟨hq₁i, h1⟩ := mem_filter.1 hq₁
    obtain ⟨hq₂i, h2⟩ := mem_filter.1 hq₂
    rcases (fullBall_adj_iff G hball hq₁i hq₂i).1 hadj with h | h
    · exact hprefix_ne hne h1 h2 ⟨[q₂.getLastD x], h.symm⟩
    · exact hprefix_ne hne.symm h2 h1 ⟨[q₁.getLastD x], h.symm⟩

lemma ballSub_delN {d : ℕ} {x : V} {s : ℕ} (hball : SCCutsPre.FullBall G d x s)
    {p : List V} (hp : p ∈ pInt G x s) (T : Finset V) :
    delN G (T ∩ ballSub G x s p) (p.getLastD x) =
      (ballCh G x p).biUnion (fun w => (T ∩ ballSub G x s (p ++ [w])).erase w) := by
  ext u
  unfold delN
  simp only [mem_filter, mem_erase, mem_inter, mem_biUnion]
  constructor
  · rintro ⟨⟨hne, huT, huS⟩, hnadj⟩
    have huE : u ∈ (ballSub G x s p).erase (p.getLastD x) := mem_erase.2 ⟨hne, huS⟩
    rw [ballSub_erase G hball hp] at huE
    obtain ⟨w, hw, huW⟩ := mem_biUnion.1 huE
    refine ⟨w, hw, ?_, huT, huW⟩
    rintro rfl
    exact hnadj ((SimpleGraph.mem_neighborFinset _ _ _).1 (mem_filter.1 hw).1)
  · rintro ⟨w, hw, huw, huT, huW⟩
    have huE : u ∈ (ballSub G x s p).erase (p.getLastD x) := by
      rw [ballSub_erase G hball hp]; exact mem_biUnion.2 ⟨w, hw, huW⟩
    obtain ⟨hne, huS⟩ := mem_erase.1 huE
    refine ⟨⟨hne, huT, huS⟩, fun hadj => ?_⟩
    obtain ⟨q, hq, hqu⟩ := mem_image.1 huW
    obtain ⟨hqi, hpq⟩ := mem_filter.1 hq
    rw [← hqu] at hadj huw
    rcases (fullBall_adj_iff G hball hp hqi).1 hadj with h | h
    · have hlen := hpq.length_le
      have hlen' := congrArg List.length h
      simp only [List.length_append, List.length_singleton] at hlen hlen'
      have heq : p ++ [w] = q :=
        hpq.eq_of_length (by simp only [List.length_append, List.length_singleton]; omega)
      rw [← heq, List.getLastD_concat] at huw
      exact huw rfl
    · have hlen1 := hpq.length_le
      have hlen2 := congrArg List.length h
      simp only [List.length_append, List.length_singleton] at hlen1 hlen2
      omega

lemma ballSub_child_cut {d : ℕ} {x a : V} {s : ℕ} (hs : 2 ≤ s) (hax : G.Adj a x)
    (hball : SCCutsPre.FullBall G d x s) (T : Finset V) (hTU : T ⊆ ballU G x s) :
    let A := T \ ballSub G x s [x, a]
    let B := T ∩ ballSub G x s [x, a]
    A ∪ B = T ∧ Disjoint A B ∧ x ∉ B ∧ a ∉ A ∧
      ∀ u ∈ A, ∀ v ∈ B, G.Adj u v → u = x ∧ v = a := by
  intro A B
  have hAB : A ∪ B = T := Finset.sdiff_union_inter T _
  have hdisj : Disjoint A B := Finset.disjoint_sdiff_inter T _
  have hxa_in : [x, a] ∈ pInt G x s :=
    mem_filter.2 ⟨pfrom_concat G (pfrom_nil_mem G x) (by simp [hax.ne])
      (by simpa using hax.symm), by simp [hs]⟩
  have hxB : x ∉ B := by
    intro hxB
    obtain ⟨-, hxS⟩ := mem_inter.1 hxB
    obtain ⟨q, hq, hqx⟩ := mem_image.1 hxS
    obtain ⟨hqi, hpq⟩ := mem_filter.1 hq
    have hqeq : q = [x] := hball.2 q (mem_filter.1 hqi).1 [x] (pfrom_nil_mem G x)
      (by have := (mem_filter.1 hqi).2; omega) (by simp) (by simpa using hqx)
    have := hpq.length_le
    rw [hqeq] at this; simp at this
  have haA : a ∉ A := by
    intro haA
    obtain ⟨-, haNot⟩ := mem_sdiff.1 haA
    exact haNot (mem_image.2 ⟨[x, a], mem_filter.2 ⟨hxa_in, List.prefix_refl _⟩, by simp⟩)
  refine ⟨hAB, hdisj, hxB, haA, fun u huA v hvB hadj => ?_⟩
  obtain ⟨huT, huNot⟩ := mem_sdiff.1 huA
  obtain ⟨hvT, hvS⟩ := mem_inter.1 hvB
  obtain ⟨q₁, hq₁, rfl⟩ := mem_image.1 (hTU huT)
  obtain ⟨q₂, hq₂, rfl⟩ := mem_image.1 hvS
  obtain ⟨hq₂i, hpq₂⟩ := mem_filter.1 hq₂
  rcases (fullBall_adj_iff G hball hq₁ hq₂i).1 hadj with h | h
  · -- `q₂ = q₁ ++ [v]`
    cases hq₁len : q₁.length with
    | zero => exact absurd (List.eq_nil_of_length_eq_zero hq₁len) (pfrom_ne_nil G (mem_filter.1 hq₁).1)
    | succ k =>
      cases k with
      | zero =>
        -- `q₁ = [x]`, so `q₂ = [x, v]` with `[x, a] <+: [x, v]`
        have hq₁eq : q₁ = [x] := by
          have hhd := (Walks.mem_pfrom.1 (mem_filter.1 hq₁).1).1
          cases q₁ with
          | nil => simp at hq₁len
          | cons y t =>
            simp only [List.length_cons, Nat.succ.injEq, List.length_eq_zero_iff] at hq₁len
            subst hq₁len
            simp only [List.head?_cons, Option.some.injEq] at hhd
            rw [hhd]
        have h2len : q₂.length = 2 := by rw [h, hq₁eq]; simp
        have hq₂eq : [x, a] = q₂ := hpq₂.eq_of_length (by simp [h2len])
        rw [hq₁eq, ← hq₂eq]; simp
      | succ m =>
        -- `2 ≤ q₁.length` and `[x, a] <+: q₁ ++ [v]`, so `[x, a] <+: q₁`, contradicting `u ∉ ballSub [x, a]`
        have hpre : [x, a] <+: q₁ := by
          have h1 : q₁ <+: q₂ := ⟨[q₂.getLastD x], h.symm⟩
          exact List.prefix_of_prefix_length_le hpq₂ h1 (by simp [hq₁len])
        exact absurd (mem_image.2 ⟨q₁, mem_filter.2 ⟨hq₁, hpre⟩, rfl⟩) huNot
  · -- `q₁ = q₂ ++ [u]`, so `[x, a] <+: q₁`, contradicting `u ∉ ballSub [x, a]`
    have hpre : [x, a] <+: q₁ := hpq₂.trans ⟨[q₁.getLastD x], h.symm⟩
    exact absurd (mem_image.2 ⟨q₁, mem_filter.2 ⟨hq₁, hpre⟩, rfl⟩) huNot

lemma card_ballCh_eq_d {d : ℕ} {x : V} {s : ℕ} (hball : SCCutsPre.FullBall G d x s)
    {p : List V} (hp : p ∈ pInt G x s) (hlen : 2 ≤ p.length) :
    (ballCh G x p).card = d := by
  obtain ⟨hpf, hplen⟩ := mem_filter.1 hp
  have hdeg : G.degree (p.getLastD x) = d + 1 := hball.1 p hpf hplen
  have hpne : p ≠ [] := pfrom_ne_nil G hpf
  have hdl_ne : p.dropLast ≠ [] := by
    intro h; have := List.length_dropLast (xs := p); rw [h] at this; simp at this; omega
  set par := p.dropLast.getLast hdl_ne with hpar_def
  have hsplit : p.dropLast ++ [p.getLast hpne] = p := List.dropLast_append_getLast hpne
  have hpar_adj : G.Adj (p.getLastD x) par := by
    have hch := (Walks.mem_pfrom.1 hpf).2.2
    rw [← hsplit] at hch
    have hrel := (List.isChain_append.1 hch).2.2
    rw [getLastD_eq_getLast hpne]
    exact (hrel par (by rw [List.getLast?_eq_some_getLast hdl_ne]; rfl) _ (by simp)).symm
  have hpar_mem : par ∈ p := by
    rw [← hsplit]; exact List.mem_append_left _ (List.getLast_mem hdl_ne)
  have heq : ballCh G x p = (G.neighborFinset (p.getLastD x)).erase par := by
    ext w
    simp only [ballCh, mem_filter, mem_erase, SimpleGraph.mem_neighborFinset]
    constructor
    · rintro ⟨hadj, hwnot⟩
      exact ⟨fun h => hwnot (h ▸ hpar_mem), hadj⟩
    · rintro ⟨hwne, hadj⟩
      refine ⟨hadj, fun hwp => hwne ?_⟩
      obtain ⟨A, hA⟩ := fullBall_mem_adj_parent G hball hp hwp hadj
      have hdl : p.dropLast = A ++ [w] := by
        rw [hA, show A ++ [w, p.getLastD x] = (A ++ [w]) ++ [p.getLastD x] by simp,
          List.dropLast_concat]
      have : par = (A ++ [w]).getLast (by simp) := by
        simp only [hpar_def]; congr 1
      rw [this, List.getLast_concat]
  rw [heq, Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset _ _ _).2 hpar_adj),
    SimpleGraph.card_neighborFinset_eq_degree, hdeg]
  omega

lemma fullBall_card_V {d : ℕ} (hd : 2 ≤ d) {x : V} {s : ℕ}
    (hball : SCCutsPre.FullBall G d x s) :
    s + 1 ≤ Fintype.card V := by
  have hex : ∀ m ≤ s, ∃ p ∈ Walks.pfrom G x, p.length = m + 1 := by
    intro m
    induction m with
    | zero => intro _; exact ⟨[x], pfrom_nil_mem G x, rfl⟩
    | succ m ih =>
      intro hm
      obtain ⟨p, hpf, hplen⟩ := ih (by omega)
      have hp : p ∈ pInt G x s := mem_filter.2 ⟨hpf, by omega⟩
      have hdeg : G.degree (p.getLastD x) = d + 1 := hball.1 p hpf (by omega)
      have hcard_pos : 0 < (ballCh G x p).card := by
        by_cases h2 : 2 ≤ p.length
        · rw [card_ballCh_eq_d G hball hp h2]; omega
        · have hp1 : p = [x] := by
            have hhd := (Walks.mem_pfrom.1 hpf).1
            cases p with
            | nil => simp at hhd
            | cons y t =>
              cases t with
              | nil => simp only [List.head?_cons, Option.some.injEq] at hhd; rw [hhd]
              | cons _ _ => simp at h2
          rw [hp1]
          have hlast : ([x] : List V).getLastD x = x := rfl
          have hch : ballCh G x [x] = G.neighborFinset x := by
            ext w
            simp only [ballCh, hlast, mem_filter, SimpleGraph.mem_neighborFinset,
              List.mem_singleton]
            exact ⟨fun h => h.1, fun h => ⟨h, h.ne'⟩⟩
          rw [hch, SimpleGraph.card_neighborFinset_eq_degree]
          have hdx : G.degree x = d + 1 := hball.1 [x] (pfrom_nil_mem G x) (by simp; omega)
          omega
      obtain ⟨w, hw⟩ := Finset.card_pos.1 hcard_pos
      obtain ⟨hadj, hwnot⟩ := mem_filter.1 hw
      exact ⟨p ++ [w], pfrom_concat G hpf hwnot ((SimpleGraph.mem_neighborFinset _ _ _).1 hadj),
        by simp [hplen]⟩
  obtain ⟨p, hpf, hplen⟩ := hex s le_rfl
  have hnd : p.Nodup := (Walks.mem_pfrom.1 hpf).2.1
  calc s + 1 = p.length := hplen.symm
    _ = p.toFinset.card := (List.toFinset_card_of_nodup hnd).symm
    _ ≤ Fintype.card V := Finset.card_le_univ _

/-! ### Spatial Markov reduction on a pinned full ball -/

/-- Free interior sites under sphere+pin conditioning `σ|_{B ∪ S}`. -/
def freeSet (x : V) (s : ℕ) (σ : V → Bool) (S : Finset V) : Finset V :=
  (ballU G x s).filter (fun u => u ∉ S ∧ ∀ z ∈ SCLarge.sphere G x s ∪ S, G.Adj u z → σ z = false)

lemma freeSet_subset_ballU (x : V) (s : ℕ) (σ : V → Bool) (S : Finset V) :
    freeSet G x s σ S ⊆ ballU G x s :=
  filter_subset _ _

lemma freeSet_mono_empty (x : V) (s : ℕ) (σ : V → Bool) (S : Finset V) :
    freeSet G x s σ S ⊆ freeSet G x s σ ∅ := by
  intro u hu
  simp only [freeSet, mem_filter, union_empty, mem_union] at hu ⊢
  exact ⟨hu.1, notMem_empty u, fun z hz hadj => hu.2.2 z (Or.inl hz) hadj⟩

lemma freeSet_disj_pins {d : ℕ} {x : V} {s : ℕ} (hball : SCCutsPre.FullBall G d x s)
    (σ : V → Bool) (S : Finset V) :
    Disjoint (freeSet G x s σ S) (SCLarge.sphere G x s ∪ S) := by
  rw [Finset.disjoint_left]
  intro u hu hz
  obtain ⟨huU, huS, -⟩ := mem_filter.1 hu
  rcases mem_union.1 hz with hB | hS
  · exact Finset.disjoint_left.1 (ballU_disj_sphere G hball) huU hB
  · exact huS hS

/-- Spatial Markov property: for any `v ∈ ballU G x s` with `v ∉ S`, conditioning the critical
law on `sphere(x, s) ∪ S` yields the hard-core occupancy of `v` on `freeSet G x s σ S`. -/
lemma condE_pin_eq_hcOcc {d : ℕ} (hd : 2 ≤ d) {x : V} {s : ℕ}
    (hball : SCCutsPre.FullBall G d x s) {σ : V → Bool} (hσ : 0 < SCCutsPre.muC G d σ)
    (S : Finset V) {v : V} (hvU : v ∈ ballU G x s) (hvS : v ∉ S) :
    SCCutsPre.condE (SCCutsPre.muC G d) (SCLarge.sphere G x s ∪ S) (SCCutsPre.occB v) σ =
      SCClock.hcOcc G (fun _ => lamc d) (freeSet G x s σ S) v := by
  set lam : V → ℝ := fun _ => lamc d with hlam_def
  have hlam_pos : ∀ z, 0 < lam z := fun _ => lamc_pos hd
  have hlam_nonneg : ∀ z, 0 ≤ lam z := fun z => (hlam_pos z).le
  set B := SCLarge.sphere G x s ∪ S with hB_def
  set F := freeSet G x s σ S with hF_def
  set Ext := (univ : Finset (V → Bool)).filter (fun ρ => ∀ u ∈ F, ρ u = false) with hExt_def
  have hdisjFB : Disjoint F B := freeSet_disj_pins G hball σ S
  -- Global normalization `Z_tot > 0`
  have hZtot : 0 < ∑ τ : V → Bool, SCProb.hcWeight G lam τ := by
    have h0 : 0 < SCProb.hcWeight G lam (fun _ => false) := by
      unfold SCProb.hcWeight SCProb.occSet
      have hemp : univ.filter (fun _ : V => false = true) = ∅ := by ext u; simp
      rw [hemp, if_pos (show IsIndep G ∅ from fun a ha => absurd ha (notMem_empty a)), prod_empty]
      exact zero_lt_one
    refine lt_of_lt_of_le h0 (single_le_sum (fun τ _ => ?_) (mem_univ _))
    unfold SCProb.hcWeight; split_ifs
    · exact prod_nonneg fun z _ => hlam_nonneg z
    · exact le_rfl
  -- Combine interior `I ⊆ F` and exterior `ρ ∈ Ext`
  let comb : Finset V → (V → Bool) → (V → Bool) :=
    fun I ρ u => if u ∈ F then decide (u ∈ I) else ρ u
  have hsum_split : ∀ g : (V → Bool) → ℝ,
      ∑ τ : V → Bool, g τ = ∑ I ∈ F.powerset, ∑ ρ ∈ Ext, g (comb I ρ) := by
    intro g
    rw [← Finset.sum_product']
    symm
    refine Finset.sum_nbij' (fun p => comb p.1 p.2)
      (fun τ => (F.filter (fun u => τ u = true), fun u => if u ∈ F then false else τ u))
      ?_ ?_ ?_ ?_ ?_
    · intro _ _; exact mem_univ _
    · intro τ _
      simp only [Ext, mem_product, mem_powerset, mem_filter, mem_univ, true_and]
      exact ⟨filter_subset _ _, fun u hu => if_pos hu⟩
    · rintro ⟨I, ρ⟩ hp
      simp only [Ext, mem_product, mem_powerset, mem_filter, mem_univ, true_and] at hp
      obtain ⟨hIF, hρ⟩ := hp
      refine Prod.ext ?_ ?_
      · ext u; simp only [comb, mem_filter]
        exact ⟨fun ⟨huF, ht⟩ => by simpa [huF] using ht,
          fun huI => ⟨hIF huI, by simp [hIF huI, huI]⟩⟩
      · funext u
        by_cases huF : u ∈ F
        · simp [huF, hρ u huF]
        · simp [comb, huF]
    · intro τ _
      funext u
      by_cases huF : u ∈ F
      · simp [comb, huF]
      · simp [comb, huF]
    · intro _ _; rfl
  -- Key weight + observable factorization for `ρ ∈ Ext` agreeing with `σ` on `B`
  have hagree : ∀ (I : Finset V) (ρ : V → Bool),
      (∀ z ∈ B, comb I ρ z = σ z) ↔ (∀ z ∈ B, ρ z = σ z) := by
    intro I ρ
    refine forall₂_congr fun z hz => ?_
    have hzF : z ∉ F := Finset.disjoint_right.1 hdisjFB hz
    simp [comb, hzF]
  have hocc_comb : ∀ {I : Finset V} {ρ : V → Bool}, I ⊆ F → ρ ∈ Ext →
      SCProb.occSet (comb I ρ) = I ∪ SCProb.occSet ρ := by
    intro I ρ hIF hρ
    have hρF : ∀ u ∈ F, ρ u = false := (mem_filter.1 hρ).2
    ext u
    simp only [SCProb.occSet, mem_filter, mem_univ, true_and, mem_union]
    by_cases huF : u ∈ F
    · simp [comb, huF, hρF u huF]
    · have huI : u ∉ I := fun h => huF (hIF h)
      simp [comb, huF, huI]
  have hwt_split : ∀ {I : Finset V} {ρ : V → Bool}, I ⊆ F → ρ ∈ Ext →
      (∀ z ∈ B, ρ z = σ z) →
      SCProb.hcWeight G lam (comb I ρ) =
        (if I ∈ indepSets G F then ∏ u ∈ I, lam u else 0) * SCProb.hcWeight G lam ρ := by
    intro I ρ hIF hρ hρB
    have hρF : ∀ u ∈ F, ρ u = false := (mem_filter.1 hρ).2
    have hdisjIρ : Disjoint I (SCProb.occSet ρ) := by
      rw [Finset.disjoint_left]
      intro u huI huρ
      have := (mem_filter.1 huρ).2
      rw [hρF u (hIF huI)] at this; exact Bool.false_ne_true this
    by_cases hbad : ∃ u ∈ ballU G x s, u ∉ S ∧ u ∉ F ∧ ρ u = true
    · obtain ⟨u, huU, huS, huF, hρu⟩ := hbad
      have hex : ∃ z ∈ B, G.Adj u z ∧ σ z = true := by
        by_contra hnone
        push Not at hnone
        exact huF (mem_filter.2 ⟨huU, huS, fun z hz hadj => by
          cases h : σ z
          · rfl
          · exact absurd h (hnone z hz hadj)⟩)
      obtain ⟨z, hzB, hadj, hσz⟩ := hex
      have hρz : ρ z = true := by rw [hρB z hzB, hσz]
      have hnρ : ¬ IsIndep G (SCProb.occSet ρ) := fun hi =>
        hi u (mem_filter.2 ⟨mem_univ _, hρu⟩) z (mem_filter.2 ⟨mem_univ _, hρz⟩) hadj
      have hnc : ¬ IsIndep G (SCProb.occSet (comb I ρ)) := fun hi => by
        rw [hocc_comb hIF hρ] at hi
        exact hnρ (fun a ha b hb => hi a (mem_union_right _ ha) b (mem_union_right _ hb))
      unfold SCProb.hcWeight
      rw [if_neg hnc, if_neg hnρ, mul_zero]
    · push Not at hbad
      have hno_cross : ∀ u ∈ I, ∀ w ∈ SCProb.occSet ρ, ¬ G.Adj u w := by
        intro u huI w hwρ hadj
        have huF : u ∈ F := hIF huI
        have huU : u ∈ ballU G x s := (mem_filter.1 huF).1
        have hρw : ρ w = true := (mem_filter.1 hwρ).2
        have hwUB := ballU_adj_mem G hball huU hadj
        by_cases hwB : w ∈ B
        · have hσw := (mem_filter.1 huF).2.2 w hwB hadj
          rw [hρB w hwB, hσw] at hρw; exact Bool.false_ne_true hρw
        · have hwU : w ∈ ballU G x s :=
            (mem_union.1 hwUB).resolve_right (fun h => hwB (mem_union_left _ h))
          have hwS : w ∉ S := fun h => hwB (mem_union_right _ h)
          by_cases hwF : w ∈ F
          · rw [hρF w hwF] at hρw; exact Bool.false_ne_true hρw
          · exact hbad w hwU hwS hwF hρw
      have hind_iff : IsIndep G (SCProb.occSet (comb I ρ)) ↔
          I ∈ indepSets G F ∧ IsIndep G (SCProb.occSet ρ) := by
        rw [hocc_comb hIF hρ, SCClock.mem_indepSets]
        constructor
        · intro h
          exact ⟨⟨hIF, fun a ha b hb => h a (mem_union_left _ ha) b (mem_union_left _ hb)⟩,
            fun a ha b hb => h a (mem_union_right _ ha) b (mem_union_right _ hb)⟩
        · rintro ⟨⟨-, hIi⟩, hρi⟩ a ha b hb
          rcases mem_union.1 ha with ha | ha <;> rcases mem_union.1 hb with hb | hb
          · exact hIi a ha b hb
          · exact hno_cross a ha b hb
          · exact fun hadj => hno_cross b hb a ha hadj.symm
          · exact hρi a ha b hb
      unfold SCProb.hcWeight
      by_cases hI : I ∈ indepSets G F <;> by_cases hρi : IsIndep G (SCProb.occSet ρ)
      · rw [if_pos (hind_iff.2 ⟨hI, hρi⟩), if_pos hI, if_pos hρi, hocc_comb hIF hρ,
          Finset.prod_union hdisjIρ]
      · rw [if_neg (fun h => hρi (hind_iff.1 h).2), if_neg hρi, mul_zero]
      · rw [if_neg (fun h => hI (hind_iff.1 h).1), if_neg hI, zero_mul]
      · rw [if_neg (fun h => hI (hind_iff.1 h).1), if_neg hI, zero_mul]
  have hwt_occ : ∀ {I : Finset V} {ρ : V → Bool}, I ⊆ F → ρ ∈ Ext →
      (∀ z ∈ B, ρ z = σ z) →
      SCProb.hcWeight G lam (comb I ρ) * SCCutsPre.occB v (comb I ρ) =
        (if I ∈ indepSets G F then (∏ u ∈ I, lam u) * SCClock.occ v I else 0) *
          SCProb.hcWeight G lam ρ := by
    intro I ρ hIF hρ hρB
    rw [hwt_split hIF hρ hρB]
    by_cases hvF : v ∈ F
    · have hocc_eq : SCCutsPre.occB v (comb I ρ) = SCClock.occ v I := by
        unfold SCCutsPre.occB SCClock.occ
        simp [comb, hvF]
      rw [hocc_eq]
      split_ifs <;> ring
    · have hvI : v ∉ I := fun h => hvF (hIF h)
      have hoccI : SCClock.occ v I = 0 := by simp [SCClock.occ, hvI]
      rw [hoccI, mul_zero, ite_self, zero_mul]
      by_cases hρv : ρ v = true
      · have hex : ∃ z ∈ B, G.Adj v z ∧ σ z = true := by
          by_contra hnone; push Not at hnone
          exact hvF (mem_filter.2 ⟨hvU, hvS, fun z hz hadj => by
            cases h : σ z
            · rfl
            · exact absurd h (hnone z hz hadj)⟩)
        obtain ⟨z, hzB, hadj, hσz⟩ := hex
        have hρz : ρ z = true := by rw [hρB z hzB, hσz]
        have hnρ : ¬ IsIndep G (SCProb.occSet ρ) := fun hi =>
          hi v (mem_filter.2 ⟨mem_univ _, hρv⟩) z (mem_filter.2 ⟨mem_univ _, hρz⟩) hadj
        have hw0 : SCProb.hcWeight G lam ρ = 0 := by unfold SCProb.hcWeight; rw [if_neg hnρ]
        rw [hw0, mul_zero, zero_mul]
      · have hρf : ρ v = false := by cases h : ρ v <;> simp_all
        have h0 : SCCutsPre.occB v (comb I ρ) = 0 := by
          unfold SCCutsPre.occB; simp [comb, hvF, hρf]
        rw [h0, mul_zero]
  -- Exterior sum `W_ext > 0`
  set Wext : ℝ := ∑ ρ ∈ Ext, if (∀ z ∈ B, ρ z = σ z) then SCProb.hcWeight G lam ρ else 0
    with hWext_def
  have hWext_pos : 0 < Wext := by
    let ρ₀ : V → Bool := fun u => if u ∈ F then false else σ u
    have hρ₀Ext : ρ₀ ∈ Ext := mem_filter.2 ⟨mem_univ _, fun u hu => if_pos hu⟩
    have hρ₀B : ∀ z ∈ B, ρ₀ z = σ z := fun z hz => if_neg (Finset.disjoint_right.1 hdisjFB hz)
    have hσI : IsIndep G (SCProb.occSet σ) :=
      (SCProb.hcMu_pos_iff G lam hlam_pos σ).1 hσ
    have hρ₀I : IsIndep G (SCProb.occSet ρ₀) := by
      have hsub : SCProb.occSet ρ₀ ⊆ SCProb.occSet σ := by
        intro u hu
        have h := (mem_filter.1 hu).2
        simp only [ρ₀] at h
        by_cases huF : u ∈ F
        · rw [if_pos huF] at h; exact absurd h Bool.false_ne_true
        · rw [if_neg huF] at h; exact mem_filter.2 ⟨mem_univ _, h⟩
      exact fun a ha b hb => hσI a (hsub ha) b (hsub hb)
    have hρ₀pos : 0 < SCProb.hcWeight G lam ρ₀ := by
      unfold SCProb.hcWeight; rw [if_pos hρ₀I]
      exact prod_pos fun z _ => hlam_pos z
    refine lt_of_lt_of_le (by rwa [if_pos hρ₀B] :
      0 < if (∀ z ∈ B, ρ₀ z = σ z) then SCProb.hcWeight G lam ρ₀ else 0) ?_
    exact single_le_sum
      (f := fun ρ => if (∀ z ∈ B, ρ z = σ z) then SCProb.hcWeight G lam ρ else 0)
      (fun ρ _ => by
        split_ifs
        · unfold SCProb.hcWeight; split_ifs
          · exact prod_nonneg fun z _ => hlam_nonneg z
          · exact le_rfl
        · exact le_rfl) hρ₀Ext
  -- Factor numerator and denominator
  have hfilt : F.powerset.filter (fun I => I ∈ indepSets G F) = indepSets G F := by
    ext I; simp only [mem_filter, mem_powerset, SCClock.mem_indepSets]; tauto
  have hnum_eq :
      (∑ τ : V → Bool, if (∀ z ∈ B, τ z = σ z) then
          SCProb.hcWeight G lam τ * SCCutsPre.occB v τ else 0) =
      (∑ I ∈ indepSets G F, (∏ u ∈ I, lam u) * SCClock.occ v I) * Wext := by
    rw [hsum_split]
    have hinner : ∀ I ∈ F.powerset,
        (∑ ρ ∈ Ext, if (∀ z ∈ B, comb I ρ z = σ z) then
            SCProb.hcWeight G lam (comb I ρ) * SCCutsPre.occB v (comb I ρ) else 0) =
        (if I ∈ indepSets G F then (∏ u ∈ I, lam u) * SCClock.occ v I else 0) * Wext := by
      intro I hI
      rw [hWext_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ρ hρ => ?_
      by_cases hρB : ∀ z ∈ B, ρ z = σ z
      · rw [if_pos ((hagree I ρ).2 hρB), if_pos hρB, hwt_occ (mem_powerset.1 hI) hρ hρB]
      · rw [if_neg (mt (hagree I ρ).1 hρB), if_neg hρB, mul_zero]
    rw [Finset.sum_congr rfl hinner, ← Finset.sum_mul, ← Finset.sum_filter, hfilt]
  have hden_eq :
      (∑ τ : V → Bool, if (∀ z ∈ B, τ z = σ z) then SCProb.hcWeight G lam τ else 0) =
      SCClock.Zw G lam F * Wext := by
    rw [hsum_split]
    have hinner : ∀ I ∈ F.powerset,
        (∑ ρ ∈ Ext, if (∀ z ∈ B, comb I ρ z = σ z) then
            SCProb.hcWeight G lam (comb I ρ) else 0) =
        (if I ∈ indepSets G F then ∏ u ∈ I, lam u else 0) * Wext := by
      intro I hI
      rw [hWext_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ρ hρ => ?_
      by_cases hρB : ∀ z ∈ B, ρ z = σ z
      · rw [if_pos ((hagree I ρ).2 hρB), if_pos hρB, hwt_split (mem_powerset.1 hI) hρ hρB]
      · rw [if_neg (mt (hagree I ρ).1 hρB), if_neg hρB, mul_zero]
    rw [Finset.sum_congr rfl hinner, ← Finset.sum_mul]
    congr 1
    unfold SCClock.Zw
    rw [← Finset.sum_filter, hfilt]
  -- Cancel `Z_tot` and `W_ext`
  unfold SCCutsPre.condE SCCutsPre.muC SCProb.hcMu SCClock.hcOcc SCClock.hcE
  have hdiv1 :
      (∑ τ : V → Bool, if (∀ z ∈ B, τ z = σ z) then
          SCProb.hcWeight G lam τ / (∑ ρ, SCProb.hcWeight G lam ρ) * SCCutsPre.occB v τ else 0) =
      (∑ τ : V → Bool, if (∀ z ∈ B, τ z = σ z) then
          SCProb.hcWeight G lam τ * SCCutsPre.occB v τ else 0) /
        (∑ ρ, SCProb.hcWeight G lam ρ) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun τ _ => by split_ifs <;> ring
  have hdiv2 :
      (∑ τ : V → Bool, if (∀ z ∈ B, τ z = σ z) then
          SCProb.hcWeight G lam τ / (∑ ρ, SCProb.hcWeight G lam ρ) else 0) =
      (∑ τ : V → Bool, if (∀ z ∈ B, τ z = σ z) then SCProb.hcWeight G lam τ else 0) /
        (∑ ρ, SCProb.hcWeight G lam ρ) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun τ _ => by split_ifs <;> ring
  rw [← hlam_def, hdiv1, hdiv2, hnum_eq, hden_eq]
  have hZF : 0 < SCClock.Zw G lam F := SCClock.Zw_pos hlam_nonneg F
  field_simp

/-! ### Tree occupancy and angle recursion on `ballSub` -/

/-- Occupancy of the endpoint of `p` in `T ∩ ballSub G x s p`. -/
def subOcc (d : ℕ) (x : V) (s : ℕ) (T : Finset V) (p : List V) : ℝ :=
  SCClock.hcOcc G (fun _ => lamc d) (T ∩ ballSub G x s p) (p.getLastD x)

lemma subOcc_bounds {d : ℕ} (hd : 2 ≤ d) (x : V) (s : ℕ) (T : Finset V) (p : List V) :
    0 ≤ subOcc G d x s T p ∧ subOcc G d x s T p < 1 := by
  have hl := (lamc_pos hd).le
  set lam : V → ℝ := fun _ => lamc d
  set X := T ∩ ballSub G x s p
  set v := p.getLastD x
  have hZ : 0 < SCClock.Zw G lam X := SCClock.Zw_pos (fun _ => hl) X
  refine ⟨?_, ?_⟩
  · unfold subOcc SCClock.hcOcc SCClock.hcE
    refine div_nonneg (Finset.sum_nonneg fun I _ => mul_nonneg (prod_nonneg fun _ _ => hl) ?_) hZ.le
    unfold SCClock.occ; split_ifs <;> norm_num
  · by_cases hv : v ∈ X
    · unfold subOcc
      rw [SCClock.hcOcc_eq (fun _ => hl) hv]
      have hdel := SCClock.Zw_delete (G := G) lam hv
      have hZe : 0 < SCClock.Zw G lam (X.erase v) := SCClock.Zw_pos (fun _ => hl) _
      rw [div_lt_one hZ]; linarith
    · unfold subOcc
      rw [SCClock.hcOcc_of_notMem lam hv]
      exact zero_lt_one

lemma subOcc_of_notMem (d : ℕ) (x : V) (s : ℕ) (T : Finset V) (p : List V)
    (hv : p.getLastD x ∉ T) : subOcc G d x s T p = 0 :=
  SCClock.hcOcc_of_notMem _ (fun h => hv (mem_inter.1 h).1)

/-- Exact occupancy recursion on `ballSub` for any `T ⊆ ballU G x s` and `p ∈ pInt G x s`. -/
lemma subOcc_rec {d : ℕ} (hd : 2 ≤ d) {x : V} {s : ℕ} (hball : SCCutsPre.FullBall G d x s)
    {T : Finset V} {p : List V} (hp : p ∈ pInt G x s) (hvT : p.getLastD x ∈ T) :
    subOcc G d x s T p =
      SCRP.parOcc (lamc d) (fun w : ballCh G x p => subOcc G d x s T (p ++ [w.1])) := by
  set lam : V → ℝ := fun _ => lamc d
  have hl : ∀ z, 0 ≤ lam z := fun _ => (lamc_pos hd).le
  set v := p.getLastD x
  set X := T ∩ ballSub G x s p
  have hvX : v ∈ X := mem_inter.2 ⟨hvT, getLastD_mem_ballSub G hp⟩
  have hch_disj : ∀ w₁ ∈ ballCh G x p, ∀ w₂ ∈ ballCh G x p, w₁ ≠ w₂ →
      Disjoint (T ∩ ballSub G x s (p ++ [w₁])) (T ∩ ballSub G x s (p ++ [w₂])) :=
    fun _ _ _ _ hne => (ballSub_disj_nonadj G hball hne).1.mono inter_subset_right inter_subset_right
  have hch_no : ∀ w₁ ∈ ballCh G x p, ∀ w₂ ∈ ballCh G x p, w₁ ≠ w₂ →
      ∀ u ∈ T ∩ ballSub G x s (p ++ [w₁]), ∀ v' ∈ T ∩ ballSub G x s (p ++ [w₂]), ¬ G.Adj u v' :=
    fun _ _ _ _ hne u hu v' hv' =>
      (ballSub_disj_nonadj G hball hne).2 u (mem_inter.1 hu).2 v' (mem_inter.1 hv').2
  have hXerase : X.erase v = (ballCh G x p).biUnion (fun w => T ∩ ballSub G x s (p ++ [w])) := by
    have : X.erase v = T ∩ (ballSub G x s p).erase v := by
      ext u; simp [X, mem_erase, mem_inter]; tauto
    rw [this, ballSub_erase G hball hp, Finset.inter_biUnion]
  have hZe : SCClock.Zw G lam (X.erase v) =
      ∏ w ∈ ballCh G x p, SCClock.Zw G lam (T ∩ ballSub G x s (p ++ [w])) := by
    rw [hXerase]; exact Zw_biUnion_of_no_edges G lam _ _ hch_disj hch_no
  have hZd : SCClock.Zw G lam (delN G X v) =
      ∏ w ∈ ballCh G x p, SCClock.Zw G lam ((T ∩ ballSub G x s (p ++ [w])).erase w) := by
    rw [ballSub_delN G hball hp T]
    refine Zw_biUnion_of_no_edges G lam _ _
      (fun w₁ hw₁ w₂ hw₂ hne => (hch_disj w₁ hw₁ w₂ hw₂ hne).mono (erase_subset _ _) (erase_subset _ _))
      (fun w₁ hw₁ w₂ hw₂ hne u hu v' hv' =>
        hch_no w₁ hw₁ w₂ hw₂ hne u (mem_of_mem_erase hu) v' (mem_of_mem_erase hv'))
  have hone_sub : ∀ w ∈ ballCh G x p,
      1 - subOcc G d x s T (p ++ [w]) =
        SCClock.Zw G lam ((T ∩ ballSub G x s (p ++ [w])).erase w) /
          SCClock.Zw G lam (T ∩ ballSub G x s (p ++ [w])) := by
    intro w _
    set Xw := T ∩ ballSub G x s (p ++ [w])
    have hZw : 0 < SCClock.Zw G lam Xw := SCClock.Zw_pos hl Xw
    have hlast : (p ++ [w]).getLastD x = w := List.getLastD_concat
    unfold subOcc
    rw [hlast]
    by_cases hwX : w ∈ Xw
    · rw [SCClock.hcOcc_eq hl hwX]
      have hdel := SCClock.Zw_delete (G := G) lam hwX
      field_simp; linarith
    · rw [SCClock.hcOcc_of_notMem lam hwX, Finset.erase_eq_of_notMem hwX, div_self hZw.ne',
        sub_zero]
  have hprod : ∏ w : ballCh G x p, (1 - subOcc G d x s T (p ++ [w.1])) =
      SCClock.Zw G lam (delN G X v) / SCClock.Zw G lam (X.erase v) := by
    rw [Finset.prod_coe_sort (ballCh G x p) (fun w => 1 - subOcc G d x s T (p ++ [w])),
      Finset.prod_congr rfl hone_sub, Finset.prod_div_distrib, hZd, hZe]
  have hZe_pos : 0 < SCClock.Zw G lam (X.erase v) := SCClock.Zw_pos hl _
  have hZX_pos : 0 < SCClock.Zw G lam X := SCClock.Zw_pos hl _
  have hdel := SCClock.Zw_delete (G := G) lam hvX
  unfold SCRP.parOcc
  rw [hprod]
  unfold subOcc
  rw [SCClock.hcOcc_eq hl hvX]
  have hlamv : lam v = lamc d := rfl
  have hdenom : 1 + lamc d * (SCClock.Zw G lam (delN G X v) / SCClock.Zw G lam (X.erase v)) =
      SCClock.Zw G lam X / SCClock.Zw G lam (X.erase v) := by
    rw [hdel, hlamv]; field_simp
  rw [hdenom, hlamv]
  field_simp

lemma angY_subOcc_rec {d : ℕ} (hd : 2 ≤ d) {x : V} {s : ℕ} (hball : SCCutsPre.FullBall G d x s)
    {T : Finset V} {p : List V} (hp : p ∈ pInt G x s) (hvT : p.getLastD x ∈ T) :
    SCHeat.angY (subOcc G d x s T p) =
      SCRP.angA (lamc d) (fun w : ballCh G x p => SCHeat.angY (subOcc G d x s T (p ++ [w.1]))) := by
  symm
  refine angY_eq_of_tanh_sq (SCHeat.H12F.angA_nonneg _ _) ?_
  rw [SCRP.tanh_sq_angA (lamc_pos hd).le, subOcc_rec G hd hball hp hvT]
  congr 1
  funext w
  obtain ⟨h0, h1⟩ := subOcc_bounds G hd x s T (p ++ [w.1])
  exact tanh_sq_angY h0 h1

lemma angY_subOcc_mem_box {d : ℕ} (hd : 2 ≤ d) {x : V} {s : ℕ}
    (hball : SCCutsPre.FullBall G d x s) (T : Finset V) (p : List V) :
    0 ≤ SCHeat.angY (subOcc G d x s T p) ∧ SCHeat.angY (subOcc G d x s T p) ≤ am_A0 d := by
  obtain ⟨h0, -⟩ := subOcc_bounds G hd x s T p
  refine ⟨angY_nonneg h0, ?_⟩
  by_cases hp : p ∈ pInt G x s
  · by_cases hvT : p.getLastD x ∈ T
    · rw [angY_subOcc_rec G hd hball hp hvT]
      exact SCHeat.H12F.angA_le_A0 le_rfl _
    · rw [subOcc_of_notMem G d x s T p hvT, angY_zero]
      exact (cs_A0_pos hd).le
  · -- If `p ∉ pInt G x s`, either `p.getLastD x ∉ ballSub` (so `subOcc = 0`), or still `subOcc ≤ λ_c/(1+λ_c)`.
    have hle : subOcc G d x s T p ≤ lamc d / (1 + lamc d) := by
      set lam : V → ℝ := fun _ => lamc d
      have hl0 : 0 ≤ lamc d := (lamc_pos hd).le
      have hl : ∀ z, 0 ≤ lam z := fun _ => hl0
      set X := T ∩ ballSub G x s p
      set v := p.getLastD x
      by_cases hv : v ∈ X
      · unfold subOcc
        rw [SCClock.hcOcc_eq hl hv, SCClock.Zw_delete (G := G) lam hv]
        have hZe : 0 < SCClock.Zw G lam (X.erase v) := SCClock.Zw_pos hl _
        have hZd : 0 < SCClock.Zw G lam (delN G X v) := SCClock.Zw_pos hl _
        have hsub : delN G X v ⊆ X.erase v := filter_subset _ _
        have hZle : SCClock.Zw G lam (delN G X v) ≤ SCClock.Zw G lam (X.erase v) := by
          unfold SCClock.Zw
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun I hI => ?_)
            (fun I _ _ => prod_nonneg fun _ _ => hl0)
          obtain ⟨h1, h2⟩ := SCClock.mem_indepSets.1 hI
          exact SCClock.mem_indepSets.2 ⟨h1.trans hsub, h2⟩
        rw [div_le_div_iff₀ (by nlinarith) (by linarith)]
        nlinarith
      · unfold subOcc; rw [SCClock.hcOcc_of_notMem lam hv]
        exact div_nonneg hl0 (by linarith)
    have hl0 : 0 ≤ lamc d := (lamc_pos hd).le
    have hA0_eq : Real.tanh (am_A0 d) ^ 2 = lamc d / (1 + lamc d) := by
      rw [am_A0, Real.tanh_arsinh, div_pow, Real.sq_sqrt hl0, Real.sq_sqrt (by linarith)]
    have h1 : subOcc G d x s T p < 1 := (subOcc_bounds G hd x s T p).2
    have h2 : lamc d / (1 + lamc d) < 1 := by
      rw [div_lt_one (by linarith [lamc_pos hd])]; linarith
    have hA0_ang : am_A0 d = SCHeat.angY (lamc d / (1 + lamc d)) :=
      angY_eq_of_tanh_sq (cs_A0_pos hd).le hA0_eq
    rw [hA0_ang]
    unfold SCHeat.angY
    refine Real.artanh_le_artanh (by linarith [Real.sqrt_nonneg (subOcc G d x s T p)]) ?_
      (Real.sqrt_le_sqrt hle)
    calc Real.sqrt (lamc d / (1 + lamc d)) < Real.sqrt 1 :=
          Real.sqrt_lt_sqrt (div_nonneg hl0 (by linarith)) h2
      _ = 1 := Real.sqrt_one

end BallGeom

/-! ## Section 4: Message displacement recursion and comparison with `extDart` -/

section MsgDom

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Expected `Ψ`-displacement on the directed branch `p`. -/
def disp (d : ℕ) (K : ℝ) (x : V) (s : ℕ) (σ : V → Bool) (π : Finset V → ℝ) (p : List V) : ℝ :=
  ∑ S, π S * psiK K |SCHeat.angY (subOcc G d x s (freeSet G x s σ ∅) p) -
    SCHeat.angY (subOcc G d x s (freeSet G x s σ S) p)|

lemma disp_nonneg (d : ℕ) {K : ℝ} (hK : 0 ≤ K) (x : V) (s : ℕ) (σ : V → Bool)
    {H : V → ℝ} {π : Finset V → ℝ} (hπ : IsPinLaw H π) (p : List V) :
    0 ≤ disp G d K x s σ π p :=
  Finset.sum_nonneg fun S _ => mul_nonneg (hπ.1 S) (psiK_nonneg hK (abs_nonneg _))

lemma disp_eq_zero_of_len_gt (d : ℕ) (K : ℝ) (x : V) (s : ℕ) (σ : V → Bool) (π : Finset V → ℝ)
    {p : List V} (hlen : s < p.length) : disp G d K x s σ π p = 0 := by
  unfold disp
  refine Finset.sum_eq_zero fun S _ => ?_
  have hemp : ballSub G x s p = ∅ := ballSub_eq_empty_of_len_gt G hlen
  have h0 : ∀ T, subOcc G d x s T p = 0 := fun T => by
    unfold subOcc; rw [hemp, inter_empty]
    exact SCClock.hcOcc_of_notMem _ (notMem_empty _)
  rw [h0, h0, sub_self, abs_zero, psiK_zero, mul_zero]

/-- One-step nonlinear inequality for `disp p` on non-root interior paths `p ∈ pInt G x s`. -/
lemma disp_step {d : ℕ} (hd : 2 ≤ d) {b c K : ℝ} (hb : 2 < b) (hc : 0 < c) (hK : 0 < K)
    (hp16 : ∀ lam : ℝ, 0 ≤ lam → lam ≤ lamc d → ∀ y : Fin d → ℝ, (∀ i, 0 ≤ y i ∧ y i ≤ am_A0 d) →
      ∃ α : Fin d → ℝ, (∀ i, 0 ≤ α i) ∧ (d : ℝ) ^ (b - 1) * ∑ i, α i ^ b ≤ 1 ∧
        ∀ y' : Fin d → ℝ, (∀ i, 0 ≤ y' i ∧ y' i ≤ am_A0 d) →
          psiK K |SCRP.angA lam y - SCRP.angA lam y'| +
              c * psiK K |SCRP.angA lam y - SCRP.angA lam y'| ^ 3 ≤
            ∑ i, α i * psiK K |y i - y' i|)
    {x : V} {s : ℕ} (hball : SCCutsPre.FullBall G d x s)
    {H : V → ℝ} (hH : ∀ z, 0 ≤ H z ∧ H z ≤ 1)
    (σ : V → Bool) {π : Finset V → ℝ} (hπ : IsPinLaw H π)
    {p : List V} (hp : p ∈ pInt G x s) (hlen : 2 ≤ p.length) :
    let q := b / (b - 1)
    let Ddel := psiK K (am_A0 d) + c * psiK K (am_A0 d) ^ 3
    disp G d K x s σ π p + c * disp G d K x s σ π p ^ 3 ≤
      hEnv G Ddel H (p.getLastD x) +
        ((d : ℝ)⁻¹ * ∑ w ∈ ballCh G x p, disp G d K x s σ π (p ++ [w]) ^ q) ^ (1 / q) := by
  intro q Ddel
  set v := p.getLastD x with hv_def
  set F0 := freeSet G x s σ ∅ with hF0_def
  have hDdel0 : 0 ≤ Ddel := by
    have := psiK_nonneg hK.le (cs_A0_pos hd).le
    positivity
  have hh0 : 0 ≤ hEnv G Ddel H v :=
    mul_nonneg hDdel0 (Finset.sum_nonneg fun z _ => (hH z).1)
  have hq0 : 0 < q := div_pos (by linarith) (by linarith)
  have hN0 : 0 ≤ ((d : ℝ)⁻¹ * ∑ w ∈ ballCh G x p, disp G d K x s σ π (p ++ [w]) ^ q) ^ (1 / q) :=
    Real.rpow_nonneg (mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg d))
      (Finset.sum_nonneg fun w _ => Real.rpow_nonneg (disp_nonneg G d hK.le x s σ hπ _) q)) _
  -- Case 1: `v ∉ F0` (then `v ∉ freeSet S` for every `S`, so `disp p = 0`)
  by_cases hvF0 : v ∈ F0
  swap
  · have hzero : disp G d K x s σ π p = 0 := by
      unfold disp
      refine Finset.sum_eq_zero fun S _ => ?_
      have hvFS : v ∉ freeSet G x s σ S := fun h => hvF0 (freeSet_mono_empty G x s σ S h)
      rw [subOcc_of_notMem G d x s F0 p hvF0, subOcc_of_notMem G d x s _ p hvFS,
        sub_self, abs_zero, psiK_zero, mul_zero]
    rw [hzero]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      add_zero]
    linarith
  -- Case 2: `v ∈ F0`
  have hcard : (ballCh G x p).card = d := card_ballCh_eq_d G hball hp hlen
  let e : Fin d ≃ ballCh G x p := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hcard])).symm
  let y0 : Fin d → ℝ := fun i => SCHeat.angY (subOcc G d x s F0 (p ++ [(e i).1]))
  have hy0_box : ∀ i, 0 ≤ y0 i ∧ y0 i ≤ am_A0 d := fun i =>
    angY_subOcc_mem_box G hd hball F0 (p ++ [(e i).1])
  obtain ⟨α, hα0, hαnorm, hαineq⟩ := hp16 (lamc d) (lamc_pos hd).le le_rfl y0 hy0_box
  -- Equate `angA` over `ballCh` and over `Fin d`
  have hang_equiv : ∀ (T : Finset V), v ∈ T →
      SCHeat.angY (subOcc G d x s T p) =
        SCRP.angA (lamc d) (fun i : Fin d => SCHeat.angY (subOcc G d x s T (p ++ [(e i).1]))) := by
    intro T hvT
    rw [angY_subOcc_rec G hd hball hp hvT]
    unfold SCRP.angA
    congr 2
    exact (Equiv.prod_comp e (fun w : ballCh G x p =>
      (Real.cosh (SCHeat.angY (subOcc G d x s T (p ++ [w.1]))))⁻¹)).symm
  -- Pointwise inequality for each pin set `S`
  set Δ : Finset V → ℝ := fun S =>
    psiK K |SCHeat.angY (subOcc G d x s F0 p) - SCHeat.angY (subOcc G d x s (freeSet G x s σ S) p)|
    with hΔ_def
  have hΔ0 : ∀ S, 0 ≤ Δ S := fun S => psiK_nonneg hK.le (abs_nonneg _)
  have hpt : ∀ S : Finset V,
      Δ S + c * Δ S ^ 3 ≤
        Ddel * (∑ w ∈ nbClosed G v, if w ∈ S then (1 : ℝ) else 0) +
          ∑ i : Fin d, α i * psiK K |y0 i -
            SCHeat.angY (subOcc G d x s (freeSet G x s σ S) (p ++ [(e i).1]))| := by
    intro S
    have hsum1_nonneg : 0 ≤ Ddel * ∑ w ∈ nbClosed G v, if w ∈ S then (1 : ℝ) else 0 :=
      mul_nonneg hDdel0 (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)
    have hsum2_nonneg : 0 ≤ ∑ i : Fin d, α i * psiK K |y0 i -
        SCHeat.angY (subOcc G d x s (freeSet G x s σ S) (p ++ [(e i).1]))| :=
      Finset.sum_nonneg fun i _ => mul_nonneg (hα0 i) (psiK_nonneg hK.le (abs_nonneg _))
    by_cases hvFS : v ∈ freeSet G x s σ S
    · -- `v` not deleted by `S`: apply (P16)
      let y' : Fin d → ℝ := fun i =>
        SCHeat.angY (subOcc G d x s (freeSet G x s σ S) (p ++ [(e i).1]))
      have hy'_box : ∀ i, 0 ≤ y' i ∧ y' i ≤ am_A0 d := fun i =>
        angY_subOcc_mem_box G hd hball _ (p ++ [(e i).1])
      have h16S := hαineq y' hy'_box
      have hΔeq : Δ S = psiK K |SCRP.angA (lamc d) y0 - SCRP.angA (lamc d) y'| := by
        simp only [Δ, hang_equiv F0 hvF0, hang_equiv (freeSet G x s σ S) hvFS, y0, y']
      rw [hΔeq]
      linarith
    · -- `v` deleted by `S`: charge `Ddel` to some `w ∈ nbClosed G v ∩ S`
      have hΔle : Δ S ≤ psiK K (am_A0 d) := by
        refine psiK_mono hK.le ?_
        obtain ⟨h0a, hAa⟩ := angY_subOcc_mem_box G hd hball F0 p
        obtain ⟨h0b, hAb⟩ := angY_subOcc_mem_box G hd hball (freeSet G x s σ S) p
        rw [abs_le]; constructor <;> linarith
      have hcub_le : Δ S + c * Δ S ^ 3 ≤ Ddel := by
        have h3 : Δ S ^ 3 ≤ psiK K (am_A0 d) ^ 3 := pow_le_pow_left₀ (hΔ0 S) hΔle 3
        nlinarith [mul_le_mul_of_nonneg_left h3 hc.le]
      have hex_w : ∃ w ∈ nbClosed G v, w ∈ S := by
        obtain ⟨hvU, -, hvB⟩ := mem_filter.1 hvF0
        by_cases hvS : v ∈ S
        · exact ⟨v, mem_insert_self v _, hvS⟩
        · by_contra hnone; push Not at hnone
          apply hvFS
          refine mem_filter.2 ⟨hvU, hvS, fun z hz hadj => ?_⟩
          rcases mem_union.1 hz with hzB | hzS
          · exact hvB z (mem_union_left _ hzB) hadj
          · exact absurd hzS (hnone z (mem_insert_of_mem ((SimpleGraph.mem_neighborFinset _ _ _).2 hadj)))
      obtain ⟨w₀, hw₀nb, hw₀S⟩ := hex_w
      have hone_le : (1 : ℝ) ≤ ∑ w ∈ nbClosed G v, if w ∈ S then (1 : ℝ) else 0 := by
        calc (1 : ℝ) = if w₀ ∈ S then (1 : ℝ) else 0 := by rw [if_pos hw₀S]
          _ ≤ ∑ w ∈ nbClosed G v, if w ∈ S then (1 : ℝ) else 0 :=
              Finset.single_le_sum (f := fun w => if w ∈ S then (1 : ℝ) else 0)
                (fun _ _ => by split_ifs <;> norm_num) hw₀nb
      have : Ddel ≤ Ddel * ∑ w ∈ nbClosed G v, if w ∈ S then (1 : ℝ) else 0 := by
        nlinarith
      linarith
  -- Average over `π`, use Jensen on LHS and Hölder on RHS
  have hjensen := jensen_cube hπ.1 hπ.2.1 hΔ0
  have hdisp_eq : disp G d K x s σ π p = ∑ S, π S * Δ S := rfl
  have hLHS : disp G d K x s σ π p + c * disp G d K x s σ π p ^ 3 ≤
      ∑ S, π S * (Δ S + c * Δ S ^ 3) := by
    have hsplit : ∑ S, π S * (Δ S + c * Δ S ^ 3) =
        (∑ S, π S * Δ S) + c * (∑ S, π S * Δ S ^ 3) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun S _ => by ring
    rw [hsplit, hdisp_eq]
    nlinarith [mul_le_mul_of_nonneg_left hjensen hc.le]
  have havg : ∑ S, π S * (Δ S + c * Δ S ^ 3) ≤
      hEnv G Ddel H v + ∑ i : Fin d, α i * disp G d K x s σ π (p ++ [(e i).1]) := by
    calc ∑ S, π S * (Δ S + c * Δ S ^ 3)
        ≤ ∑ S, π S * (Ddel * (∑ w ∈ nbClosed G v, if w ∈ S then (1 : ℝ) else 0) +
            ∑ i : Fin d, α i * psiK K |y0 i -
              SCHeat.angY (subOcc G d x s (freeSet G x s σ S) (p ++ [(e i).1]))|) :=
          Finset.sum_le_sum fun S _ => mul_le_mul_of_nonneg_left (hpt S) (hπ.1 S)
      _ = Ddel * (∑ w ∈ nbClosed G v, ∑ S ∈ univ.filter (fun S => w ∈ S), π S) +
            ∑ i : Fin d, α i * disp G d K x s σ π (p ++ [(e i).1]) := by
          simp_rw [mul_add, Finset.sum_add_distrib]
          congr 1
          · rw [Finset.mul_sum]
            simp_rw [← mul_assoc, mul_comm _ Ddel, mul_assoc, ← Finset.mul_sum, Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun w _ => ?_
            rw [Finset.sum_filter]
            exact Finset.sum_congr rfl fun S _ => by split_ifs <;> ring
          · simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => ?_
            unfold disp
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun S _ => by simp only [y0]; ring
      _ ≤ hEnv G Ddel H v + ∑ i : Fin d, α i * disp G d K x s σ π (p ++ [(e i).1]) := by
          unfold hEnv
          have h1 := Finset.sum_le_sum fun w (_ : w ∈ nbClosed G v) => hπ.2.2 w
          nlinarith [mul_le_mul_of_nonneg_left h1 hDdel0]
  have hH : ∑ i : Fin d, α i * disp G d K x s σ π (p ++ [(e i).1]) ≤
      ((d : ℝ)⁻¹ * ∑ i : Fin d, disp G d K x s σ π (p ++ [(e i).1]) ^ q) ^ (1 / q) :=
    holder_step hd hb hα0 (fun i => disp_nonneg G d hK.le x s σ hπ _) hαnorm
  have hequiv_sum : ∑ i : Fin d, disp G d K x s σ π (p ++ [(e i).1]) ^ q =
      ∑ w ∈ ballCh G x p, disp G d K x s σ π (p ++ [w]) ^ q := by
    rw [← Finset.sum_coe_sort (ballCh G x p) (fun w => disp G d K x s σ π (p ++ [w]) ^ q)]
    exact Equiv.sum_comp e (fun w : ballCh G x p => disp G d K x s σ π (p ++ [w.1]) ^ q)
  rw [hequiv_sum] at hH
  linarith

/-- Induction on remaining tree height comparing `disp p` to `SCPositive.extUN`. -/
lemma disp_le_extUN {d : ℕ} (hd : 2 ≤ d) {b c K C : ℝ} (hb : 2 < b) (hc : 0 < c) (hK : 0 < K)
    (hCD : psiK K (am_A0 d) + c * psiK K (am_A0 d) ^ 3 ≤ C)
    (hp16 : ∀ lam : ℝ, 0 ≤ lam → lam ≤ lamc d → ∀ y : Fin d → ℝ, (∀ i, 0 ≤ y i ∧ y i ≤ am_A0 d) →
      ∃ α : Fin d → ℝ, (∀ i, 0 ≤ α i) ∧ (d : ℝ) ^ (b - 1) * ∑ i, α i ^ b ≤ 1 ∧
        ∀ y' : Fin d → ℝ, (∀ i, 0 ≤ y' i ∧ y' i ≤ am_A0 d) →
          psiK K |SCRP.angA lam y - SCRP.angA lam y'| +
              c * psiK K |SCRP.angA lam y - SCRP.angA lam y'| ^ 3 ≤
            ∑ i, α i * psiK K |y i - y' i|)
    {x : V} {s : ℕ} (hball : SCCutsPre.FullBall G d x s)
    {H : V → ℝ} (hH : ∀ z, 0 ≤ H z ∧ H z ≤ 1)
    (σ : V → Bool) {π : Finset V → ℝ} (hπ : IsPinLaw H π) :
    let q := b / (b - 1)
    let C₄ := ((d : ℝ) + 2) * C
    let bsrc : V → ℝ := fun z => ((d : ℝ) + 2)⁻¹ * ∑ v ∈ nbClosed G z, H v
    ∀ (m : ℕ) (p : List V), p ∈ Walks.pfrom G x → 2 ≤ p.length → p.length + m = s + 1 →
      disp G d K x s σ π p ≤ SCPositive.extUN G d q c C₄ bsrc m p.reverse := by
  intro q C₄ bsrc m
  have hC0 : 0 ≤ C := le_trans (by have := psiK_nonneg hK.le (cs_A0_pos hd).le; positivity) hCD
  have hC₄0 : 0 ≤ C₄ := by positivity
  have hb0 : ∀ z, 0 ≤ bsrc z := fun z =>
    mul_nonneg (inv_nonneg.2 (by positivity)) (Finset.sum_nonneg fun v _ => (hH v).1)
  have hq0 : 0 < q := div_pos (by linarith) (by linarith)
  have hd2 : ((d : ℝ) + 2) ≠ 0 := by positivity
  have hCb : ∀ z, C₄ * bsrc z = hEnv G C H z := fun z => by
    simp only [C₄, bsrc, hEnv]; field_simp
  induction m with
  | zero =>
    intro p _ _ hlen
    have hgt : s < p.length := by omega
    rw [disp_eq_zero_of_len_gt G d K x s σ π hgt]
    simp [SCPositive.extUN]
  | succ m ih =>
    intro p hpf hlen2 hlen
    have hp : p ∈ pInt G x s := mem_filter.2 ⟨hpf, by omega⟩
    have hpne : p ≠ [] := pfrom_ne_nil G hpf
    have hrev_ne : p.reverse ≠ [] := List.reverse_ne_nil_iff.2 hpne
    obtain ⟨v, hist, hrev⟩ : ∃ v hist, p.reverse = v :: hist := by
      cases hr : p.reverse with
      | nil => exact absurd hr hrev_ne
      | cons v hist => exact ⟨v, hist, rfl⟩
    have hv_eq : p.getLastD x = v := by
      rw [getLastD_eq_getLast hpne]
      have h1 : p.reverse.head? = some v := by rw [hrev]; rfl
      rw [List.head?_reverse, List.getLast?_eq_some_getLast hpne] at h1
      exact Option.some.inj h1
    have hch_eq : ballCh G x p = (G.neighborFinset v).filter (fun w => w ∉ v :: hist) := by
      ext w
      simp only [ballCh, hv_eq, mem_filter, SimpleGraph.mem_neighborFinset]
      have : w ∈ p ↔ w ∈ v :: hist := by rw [← hrev, List.mem_reverse]
      tauto
    have hstep := disp_step G hd hb hc hK hp16 hball hH σ hπ hp hlen2
    dsimp only at hstep
    have hDdel_le : hEnv G (psiK K (am_A0 d) + c * psiK K (am_A0 d) ^ 3) H (p.getLastD x) ≤
        C₄ * bsrc v := by
      rw [hv_eq, hCb v]
      unfold hEnv
      exact mul_le_mul_of_nonneg_right hCD (Finset.sum_nonneg fun z _ => (hH z).1)
    have hsum_le : ∑ w ∈ ballCh G x p, disp G d K x s σ π (p ++ [w]) ^ q ≤
        ∑ w ∈ (G.neighborFinset v).filter (fun w => w ∉ v :: hist),
          SCPositive.extUN G d q c C₄ bsrc m (w :: v :: hist) ^ q := by
      rw [← hch_eq]
      refine Finset.sum_le_sum fun w hw => ?_
      have hadj : G.Adj (p.getLastD x) w :=
        (SimpleGraph.mem_neighborFinset _ _ _).1 (mem_filter.1 hw).1
      have hwnot : w ∉ p := (mem_filter.1 hw).2
      have hpwf := pfrom_concat G hpf hwnot hadj
      have hpw_rev : (p ++ [w]).reverse = w :: v :: hist := by simp [hrev]
      have hih := ih (p ++ [w]) hpwf (by simp; omega) (by simp; omega)
      rw [hpw_rev] at hih
      exact Real.rpow_le_rpow (disp_nonneg G d hK.le x s σ hπ _) hih hq0.le
    set Y := C₄ * bsrc v + ((d : ℝ)⁻¹ *
      ∑ w ∈ (G.neighborFinset v).filter (fun w => w ∉ v :: hist),
        SCPositive.extUN G d q c C₄ bsrc m (w :: v :: hist) ^ q) ^ (1 / q) with hY_def
    have hY0 : 0 ≤ Y := SCPositive.extArg_nonneg d hC₄0 hb0 v _ _
      (fun w => SCPositive.extUN_nonneg G d q c C₄ bsrc m _)
    have hineq : disp G d K x s σ π p + c * disp G d K x s σ π p ^ 3 ≤ Y := by
      have hpow_le : ((d : ℝ)⁻¹ * ∑ w ∈ ballCh G x p, disp G d K x s σ π (p ++ [w]) ^ q) ^ (1 / q) ≤
          ((d : ℝ)⁻¹ * ∑ w ∈ (G.neighborFinset v).filter (fun w => w ∉ v :: hist),
            SCPositive.extUN G d q c C₄ bsrc m (w :: v :: hist) ^ q) ^ (1 / q) :=
        Real.rpow_le_rpow
          (mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg d))
            (Finset.sum_nonneg fun w _ => Real.rpow_nonneg (disp_nonneg G d hK.le x s σ hπ _) q))
          (mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.2 (Nat.cast_nonneg d)))
          (by positivity)
      rw [hY_def]
      exact hstep.trans (add_le_add hDdel_le hpow_le)
    have hext_eq : SCPositive.extUN G d q c C₄ bsrc (m + 1) p.reverse = SCPositive.cubInv c Y := by
      rw [hrev]; rfl
    rw [hext_eq]
    have hspec := SCPositive.cubInv_spec hc hY0
    have hcub0 : 0 ≤ SCPositive.cubInv c Y := SCPositive.cubInv_nonneg c Y
    by_contra hlt
    push Not at hlt
    have := SCPositive.cub_strictMono hc hcub0 hlt
    linarith

/-- For every neighbour `w ∼ x` on a full ball of radius `s ≥ 2`, `disp [x, w] ≤ extDart x w`. -/
lemma disp_root_nbr_le_extDart {d : ℕ} (hd : 2 ≤ d) {b c K C : ℝ} (hb : 2 < b) (hc : 0 < c)
    (hK : 0 < K) (hCD : psiK K (am_A0 d) + c * psiK K (am_A0 d) ^ 3 ≤ C)
    (hp16 : ∀ lam : ℝ, 0 ≤ lam → lam ≤ lamc d → ∀ y : Fin d → ℝ, (∀ i, 0 ≤ y i ∧ y i ≤ am_A0 d) →
      ∃ α : Fin d → ℝ, (∀ i, 0 ≤ α i) ∧ (d : ℝ) ^ (b - 1) * ∑ i, α i ^ b ≤ 1 ∧
        ∀ y' : Fin d → ℝ, (∀ i, 0 ≤ y' i ∧ y' i ≤ am_A0 d) →
          psiK K |SCRP.angA lam y - SCRP.angA lam y'| +
              c * psiK K |SCRP.angA lam y - SCRP.angA lam y'| ^ 3 ≤
            ∑ i, α i * psiK K |y i - y' i|)
    {x : V} {s : ℕ} (hs : 2 ≤ s) (hball : SCCutsPre.FullBall G d x s)
    {H : V → ℝ} (hH : ∀ z, 0 ≤ H z ∧ H z ≤ 1)
    {σ : V → Bool} {π : Finset V → ℝ} (hπ : IsPinLaw H π)
    {w : V} (hxw : G.Adj x w) :
    let q := b / (b - 1)
    let C₄ := ((d : ℝ) + 2) * C
    let bsrc : V → ℝ := fun z => ((d : ℝ) + 2)⁻¹ * ∑ v ∈ nbClosed G z, H v
    disp G d K x s σ π [x, w] ≤ SCPositive.extDart G d q c C₄ bsrc x w := by
  intro q C₄ bsrc
  have hC0 : 0 ≤ C := le_trans (by have := psiK_nonneg hK.le (cs_A0_pos hd).le; positivity) hCD
  have hC₄0 : 0 ≤ C₄ := by positivity
  have hb0 : ∀ z, 0 ≤ bsrc z := fun z =>
    mul_nonneg (inv_nonneg.2 (by positivity)) (Finset.sum_nonneg fun v _ => (hH v).1)
  have hq0 : 0 < q := div_pos (by linarith) (by linarith)
  have hpf : [x, w] ∈ Walks.pfrom G x :=
    pfrom_concat G (pfrom_nil_mem G x) (by simp [hxw.ne']) (by simpa using hxw)
  have h1 := disp_le_extUN G hd hb hc hK hCD hp16 hball hH σ hπ (s - 1) [x, w] hpf (by simp)
    (by simp; omega)
  have hcard : s + 1 ≤ Fintype.card V := fullBall_card_V G hd hball
  have hrev : ([x, w] : List V).reverse = [w, x] := rfl
  rw [hrev] at h1
  unfold SCPositive.extDart SCPositive.extU
  refine h1.trans (SCPositive.extUN_mono_fuel G d hc hq0 hC₄0 hb0 (s - 1) _ [w, x] ?_)
  simp only [List.length_cons, List.length_nil]
  omega

end MsgDom

/-! ## Section 5: Query bounds (`s = 1` and `s ≥ 2`) and main theorem -/

section Query

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

lemma sRow_mem_unit {d : ℕ} (hd : 2 ≤ d) {a x : V} (hax : G.Adj a x) :
    0 ≤ SCCutsPre.sRow (SCCutsPre.muC G d) a x ∧ SCCutsPre.sRow (SCCutsPre.muC G d) a x ≤ 1 := by
  set μ := SCCutsPre.muC G d
  have hμ : ∀ τ, 0 ≤ μ τ := SCPositive.hcMu_nonneg G (fun _ => (lamc_pos hd).le)
  have hμ1 : ∑ τ, μ τ = 1 := SCPositive.hcMu_sum_one G (fun _ => (lamc_pos hd).le)
  have hocc0 : ∀ (z : V) (τ : V → Bool), 0 ≤ SCCutsPre.occB z τ := fun _ _ => by
    unfold SCCutsPre.occB; split_ifs <;> norm_num
  have hocc1 : ∀ (z : V) (τ : V → Bool), SCCutsPre.occB z τ ≤ 1 := fun _ _ => by
    unfold SCCutsPre.occB; split_ifs <;> norm_num
  have h0pos : 0 < μ (fun _ => false) := by
    show 0 < SCProb.hcMu G (fun _ => lamc d) (fun _ => false)
    rw [SCProb.hcMu_pos_iff G (fun _ => lamc d) (fun _ => lamc_pos hd)]
    intro u hu; simp [SCProb.occSet] at hu
  have hlt : SCCutsPre.Ex μ (SCCutsPre.occB a) < 1 := by
    unfold SCCutsPre.Ex
    rw [← hμ1]
    refine Finset.sum_lt_sum (fun τ _ => by nlinarith [hμ τ, hocc1 a τ])
      ⟨fun _ => false, mem_univ _, by simp [SCCutsPre.occB]; exact h0pos⟩
  have hle : SCCutsPre.Ex μ (SCCutsPre.occB x) ≤ 1 - SCCutsPre.Ex μ (SCCutsPre.occB a) := by
    unfold SCCutsPre.Ex
    rw [← hμ1, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun τ _ => ?_
    rcases (hμ τ).lt_or_eq with hp | h0
    · have hI := (SCProb.hcMu_pos_iff G (fun _ => lamc d) (fun _ => lamc_pos hd) τ).1 hp
      have hnb : ¬ (τ a = true ∧ τ x = true) := fun ⟨ha, hx⟩ =>
        hI a (by simp [SCProb.occSet, ha]) x (by simp [SCProb.occSet, hx]) hax
      have : SCCutsPre.occB x τ ≤ 1 - SCCutsPre.occB a τ := by
        unfold SCCutsPre.occB
        by_cases ha : τ a = true <;> by_cases hx : τ x = true <;> simp_all
      nlinarith [hμ τ]
    · rw [← h0]; simp
  unfold SCCutsPre.sRow
  exact ⟨div_nonneg (Finset.sum_nonneg fun τ _ => mul_nonneg (hμ τ) (hocc0 x τ)) (by linarith),
    (div_le_one (by linarith)).2 hle⟩

lemma condE_const_of_pos {μ : (V → Bool) → ℝ} (hμ : ∀ τ, 0 ≤ μ τ) (B : Finset V) (c : ℝ)
    {σ : V → Bool} (hσ : 0 < μ σ) :
    SCCutsPre.condE μ B (fun _ => c) σ = c := by
  unfold SCCutsPre.condE
  have hden : 0 < ∑ τ, if (∀ z ∈ B, τ z = σ z) then μ τ else 0 := by
    refine lt_of_lt_of_le (by rw [if_pos fun _ _ => rfl]; exact hσ)
      (single_le_sum (fun τ _ => by split_ifs <;> [exact hμ τ; exact le_rfl]) (mem_univ σ))
  have hnum : (∑ τ, if (∀ z ∈ B, τ z = σ z) then μ τ * c else 0) =
      (∑ τ, if (∀ z ∈ B, τ z = σ z) then μ τ else 0) * c := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun τ _ => by split_ifs <;> ring
  rw [hnum, mul_div_cancel_left₀ _ hden.ne']

lemma condE_Yrow_sub_le {d : ℕ} (hd : 2 ≤ d) {a x : V} (hax : G.Adj a x) (s : ℕ) (S : Finset V)
    {σ : V → Bool} (hσ : 0 < SCCutsPre.muC G d σ) :
    |M0 G d a x s σ - M0pin G d a x s S σ| ≤
      |SCCutsPre.condE (SCCutsPre.muC G d) (SCLarge.sphere G x s) (SCCutsPre.occB x) σ -
        SCCutsPre.condE (SCCutsPre.muC G d) (SCLarge.sphere G x s ∪ S) (SCCutsPre.occB x) σ| +
      |SCCutsPre.condE (SCCutsPre.muC G d) (SCLarge.sphere G x s) (SCCutsPre.occB a) σ -
        SCCutsPre.condE (SCCutsPre.muC G d) (SCLarge.sphere G x s ∪ S) (SCCutsPre.occB a) σ| := by
  set μ := SCCutsPre.muC G d
  have hμ := SCPositive.hcMu_nonneg G (fun _ => (lamc_pos hd).le)
  set r := SCCutsPre.sRow μ a x
  obtain ⟨hr0, hr1⟩ := sRow_mem_unit G hd hax
  have hlin : ∀ B : Finset V, SCCutsPre.condE μ B (SCCutsPre.Yrow μ a x) σ =
      r - r * SCCutsPre.condE μ B (SCCutsPre.occB a) σ -
        SCCutsPre.condE μ B (SCCutsPre.occB x) σ := by
    intro B
    have hden : 0 < ∑ τ, if (∀ z ∈ B, τ z = σ z) then μ τ else 0 := by
      refine lt_of_lt_of_le (by rw [if_pos fun _ _ => rfl]; exact hσ)
        (single_le_sum (fun τ _ => by split_ifs <;> [exact hμ τ; exact le_rfl]) (mem_univ σ))
    unfold SCCutsPre.condE SCCutsPre.Yrow
    have hnum : (∑ τ, if (∀ z ∈ B, τ z = σ z) then
          μ τ * (r * (1 - SCCutsPre.occB a τ) - SCCutsPre.occB x τ) else 0) =
        r * (∑ τ, if (∀ z ∈ B, τ z = σ z) then μ τ else 0) -
        r * (∑ τ, if (∀ z ∈ B, τ z = σ z) then μ τ * SCCutsPre.occB a τ else 0) -
        (∑ τ, if (∀ z ∈ B, τ z = σ z) then μ τ * SCCutsPre.occB x τ else 0) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun τ _ => by split_ifs <;> ring
    rw [hnum]
    field_simp
  unfold M0 M0pin
  rw [hlin (SCLarge.sphere G x s), hlin (SCLarge.sphere G x s ∪ S)]
  have hrew :
      (r - r * SCCutsPre.condE μ (SCLarge.sphere G x s) (SCCutsPre.occB a) σ -
          SCCutsPre.condE μ (SCLarge.sphere G x s) (SCCutsPre.occB x) σ) -
      (r - r * SCCutsPre.condE μ (SCLarge.sphere G x s ∪ S) (SCCutsPre.occB a) σ -
          SCCutsPre.condE μ (SCLarge.sphere G x s ∪ S) (SCCutsPre.occB x) σ) =
      -(SCCutsPre.condE μ (SCLarge.sphere G x s) (SCCutsPre.occB x) σ -
          SCCutsPre.condE μ (SCLarge.sphere G x s ∪ S) (SCCutsPre.occB x) σ) -
      r * (SCCutsPre.condE μ (SCLarge.sphere G x s) (SCCutsPre.occB a) σ -
          SCCutsPre.condE μ (SCLarge.sphere G x s ∪ S) (SCCutsPre.occB a) σ) := by ring
  rw [hrew]
  calc |-(SCCutsPre.condE μ (SCLarge.sphere G x s) (SCCutsPre.occB x) σ -
            SCCutsPre.condE μ (SCLarge.sphere G x s ∪ S) (SCCutsPre.occB x) σ) -
        r * (SCCutsPre.condE μ (SCLarge.sphere G x s) (SCCutsPre.occB a) σ -
            SCCutsPre.condE μ (SCLarge.sphere G x s ∪ S) (SCCutsPre.occB a) σ)|
      ≤ |-(SCCutsPre.condE μ (SCLarge.sphere G x s) (SCCutsPre.occB x) σ -
            SCCutsPre.condE μ (SCLarge.sphere G x s ∪ S) (SCCutsPre.occB x) σ)| +
        |r * (SCCutsPre.condE μ (SCLarge.sphere G x s) (SCCutsPre.occB a) σ -
            SCCutsPre.condE μ (SCLarge.sphere G x s ∪ S) (SCCutsPre.occB a) σ)| := abs_sub _ _
    _ = |SCCutsPre.condE μ (SCLarge.sphere G x s) (SCCutsPre.occB x) σ -
            SCCutsPre.condE μ (SCLarge.sphere G x s ∪ S) (SCCutsPre.occB x) σ| +
        r * |SCCutsPre.condE μ (SCLarge.sphere G x s) (SCCutsPre.occB a) σ -
            SCCutsPre.condE μ (SCLarge.sphere G x s ∪ S) (SCCutsPre.occB a) σ| := by
        rw [abs_neg, abs_mul, abs_of_nonneg hr0]
    _ ≤ _ := by
        nlinarith [abs_nonneg (SCCutsPre.condE μ (SCLarge.sphere G x s) (SCCutsPre.occB a) σ -
            SCCutsPre.condE μ (SCLarge.sphere G x s ∪ S) (SCCutsPre.occB a) σ)]

lemma condE_occB_bounds {μ : (V → Bool) → ℝ} (hμ : ∀ τ, 0 ≤ μ τ) (B : Finset V) (z : V)
    (σ : V → Bool) :
    0 ≤ SCCutsPre.condE μ B (SCCutsPre.occB z) σ ∧ SCCutsPre.condE μ B (SCCutsPre.occB z) σ ≤ 1 := by
  unfold SCCutsPre.condE
  set N := ∑ τ, if (∀ w ∈ B, τ w = σ w) then μ τ * SCCutsPre.occB z τ else 0
  set D := ∑ τ, if (∀ w ∈ B, τ w = σ w) then μ τ else 0
  have hD : 0 ≤ D := Finset.sum_nonneg fun τ _ => by split_ifs <;> [exact hμ τ; exact le_rfl]
  have hN0 : 0 ≤ N := Finset.sum_nonneg fun τ _ => by
    split_ifs
    · refine mul_nonneg (hμ τ) ?_; unfold SCCutsPre.occB; split_ifs <;> norm_num
    · exact le_rfl
  have hND : N ≤ D := Finset.sum_le_sum fun τ _ => by
    split_ifs
    · have : SCCutsPre.occB z τ ≤ 1 := by unfold SCCutsPre.occB; split_ifs <;> norm_num
      nlinarith [hμ τ]
    · exact le_rfl
  refine ⟨div_nonneg hN0 hD, ?_⟩
  rcases hD.lt_or_eq with hDp | hD0
  · exact (div_le_one hDp).2 hND
  · rw [← hD0, div_zero]; norm_num

lemma condE_occB_of_mem {μ : (V → Bool) → ℝ} (hμ : ∀ τ, 0 ≤ μ τ) {B : Finset V} {z : V}
    (hz : z ∈ B) {σ : V → Bool} (hσ : 0 < μ σ) :
    SCCutsPre.condE μ B (SCCutsPre.occB z) σ = SCCutsPre.occB z σ := by
  have heq : SCCutsPre.condE μ B (SCCutsPre.occB z) σ =
      SCCutsPre.condE μ B (fun _ => SCCutsPre.occB z σ) σ := by
    unfold SCCutsPre.condE
    congr 1
    refine Finset.sum_congr rfl fun τ _ => ?_
    split_ifs with h
    · unfold SCCutsPre.occB; rw [h z hz]
    · rfl
  rw [heq, condE_const_of_pos hμ B _ hσ]

lemma nbClosed_subset_nb2 (x : V) : nbClosed G x ⊆ nb2 G x := fun z hz =>
  mem_biUnion.2 ⟨x, mem_insert_self x _, hz⟩

/-- Radius `s = 1` bound: `pinErr G d a x 1 σ π ≤ H x`. -/
lemma pinErr_one_le {d : ℕ} (hd : 2 ≤ d) {a x : V} (hax : G.Adj a x)
    (hball : SCCutsPre.FullBall G d x 1) {H : V → ℝ}
    {σ : V → Bool} (hσ : 0 < SCCutsPre.muC G d σ) {π : Finset V → ℝ} (hπ : IsPinLaw H π) :
    pinErr G d a x 1 σ π ≤ H x := by
  have hμ : ∀ τ, 0 ≤ SCCutsPre.muC G d τ := SCPositive.hcMu_nonneg G (fun _ => (lamc_pos hd).le)
  have ha_sph : a ∈ SCLarge.sphere G x 1 := by
    refine mem_image.2 ⟨[x, a], mem_filter.2 ⟨?_, rfl⟩, rfl⟩
    exact pfrom_concat G (pfrom_nil_mem G x) (by simp [hax.ne]) (by simpa using hax.symm)
  have hxU : x ∈ ballU G x 1 :=
    mem_image.2 ⟨[x], mem_filter.2 ⟨pfrom_nil_mem G x, by simp⟩, rfl⟩
  have hballU1 : ballU G x 1 = {x} := by
    ext u
    simp only [ballU, pInt, mem_image, mem_filter, mem_singleton]
    constructor
    · rintro ⟨p, ⟨hpf, hlen⟩, rfl⟩
      have hhd := (Walks.mem_pfrom.1 hpf).1
      cases p with
      | nil => simp at hhd
      | cons y t =>
        cases t with
        | nil => simp only [List.head?_cons, Option.some.injEq] at hhd; simp [hhd]
        | cons _ _ => simp at hlen
    · rintro rfl; exact ⟨[u], ⟨pfrom_nil_mem G u, by simp⟩, rfl⟩
  have hsph1 : SCLarge.sphere G x 1 = G.neighborFinset x := by
    ext w
    simp only [SCLarge.sphere, mem_image, mem_filter, SimpleGraph.mem_neighborFinset]
    constructor
    · rintro ⟨p, ⟨hpf, hlen⟩, rfl⟩
      obtain ⟨hhd, -, hch⟩ := Walks.mem_pfrom.1 hpf
      cases p with
      | nil => simp at hlen
      | cons y t =>
        cases t with
        | nil => simp at hlen
        | cons z r =>
          cases r with
          | nil =>
            simp only [List.head?_cons, Option.some.injEq] at hhd
            subst hhd
            exact (List.isChain_cons_cons.1 hch).1
          | cons _ _ => simp at hlen
    · intro hxw
      exact ⟨[x, w], ⟨pfrom_concat G (pfrom_nil_mem G x) (by simp [hxw.ne'])
        (by simpa using hxw), rfl⟩, rfl⟩
  have hpt : ∀ S : Finset V, |M0 G d a x 1 σ - M0pin G d a x 1 S σ| ≤
      if x ∈ S then (1 : ℝ) else 0 := by
    intro S
    have hsub := condE_Yrow_sub_le G hd hax 1 S hσ
    have ha0 : SCCutsPre.condE (SCCutsPre.muC G d) (SCLarge.sphere G x 1) (SCCutsPre.occB a) σ -
        SCCutsPre.condE (SCCutsPre.muC G d) (SCLarge.sphere G x 1 ∪ S) (SCCutsPre.occB a) σ = 0 := by
      rw [condE_occB_of_mem hμ ha_sph hσ, condE_occB_of_mem hμ (mem_union_left _ ha_sph) hσ,
        sub_self]
    rw [ha0, abs_zero, add_zero] at hsub
    refine hsub.trans ?_
    by_cases hxS : x ∈ S
    · rw [if_pos hxS]
      obtain ⟨h1, h2⟩ := condE_occB_bounds hμ (SCLarge.sphere G x 1) x σ
      obtain ⟨h3, h4⟩ := condE_occB_bounds hμ (SCLarge.sphere G x 1 ∪ S) x σ
      rw [abs_le]; constructor <;> linarith
    · rw [if_neg hxS]
      have h1 := condE_pin_eq_hcOcc G hd hball hσ ∅ hxU (notMem_empty x)
      rw [union_empty] at h1
      have h2 := condE_pin_eq_hcOcc G hd hball hσ S hxU hxS
      have hFeq : freeSet G x 1 σ ∅ = freeSet G x 1 σ S := by
        ext u
        simp only [freeSet, hballU1, hsph1, mem_filter, mem_singleton, union_empty, mem_union,
          notMem_empty]
        constructor
        · rintro ⟨rfl, -, h⟩
          refine ⟨rfl, hxS, fun z _ hadj => h z ((SimpleGraph.mem_neighborFinset _ _ _).2 hadj) hadj⟩
        · rintro ⟨rfl, -, h⟩
          exact ⟨rfl, not_false, fun z hz hadj => h z (Or.inl hz) hadj⟩
      rw [h1, h2, hFeq, sub_self, abs_zero]
  unfold pinErr
  calc ∑ S, π S * |M0 G d a x 1 σ - M0pin G d a x 1 S σ|
      ≤ ∑ S, π S * (if x ∈ S then (1 : ℝ) else 0) :=
        Finset.sum_le_sum fun S _ => mul_le_mul_of_nonneg_left (hpt S) (hπ.1 S)
    _ = ∑ S ∈ univ.filter (fun S => x ∈ S), π S := by
        rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun S _ => by split_ifs <;> ring
    _ ≤ H x := hπ.2.2 x

/-- Root occupancy difference under pinning `S`, controlled by `nbClosed x ∩ S` and child `Ψ`. -/
lemma pinErr_root_diff {d : ℕ} (hd : 2 ≤ d) {K : ℝ} (hK : 0 < K)
    {x : V} {s : ℕ} (hs : 2 ≤ s) (hball : SCCutsPre.FullBall G d x s)
    (σ : V → Bool) (S : Finset V) :
    |subOcc G d x s (freeSet G x s σ ∅) [x] - subOcc G d x s (freeSet G x s σ S) [x]| ≤
      (∑ w ∈ nbClosed G x, if w ∈ S then (1 : ℝ) else 0) +
        2 * K⁻¹ * ∑ w ∈ G.neighborFinset x,
          psiK K |SCHeat.angY (subOcc G d x s (freeSet G x s σ ∅) [x, w]) -
            SCHeat.angY (subOcc G d x s (freeSet G x s σ S) [x, w])| := by
  have hl0 := (lamc_pos hd).le
  set F0 := freeSet G x s σ ∅ with hF0_def
  have hx_in : [x] ∈ pInt G x s := mem_filter.2 ⟨pfrom_nil_mem G x, by simp; omega⟩
  have hxU : x ∈ ballU G x s := mem_image.2 ⟨[x], hx_in, rfl⟩
  have hlast : ([x] : List V).getLastD x = x := rfl
  have hch_nil : ballCh G x [x] = G.neighborFinset x := by
    ext w
    simp only [ballCh, hlast, mem_filter, SimpleGraph.mem_neighborFinset, List.mem_singleton]
    exact ⟨fun h => h.1, fun h => ⟨h, h.ne'⟩⟩
  have hsum1 : 0 ≤ ∑ w ∈ nbClosed G x, if w ∈ S then (1 : ℝ) else 0 :=
    Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
  have hsum2 : 0 ≤ 2 * K⁻¹ * ∑ w ∈ G.neighborFinset x,
      psiK K |SCHeat.angY (subOcc G d x s F0 [x, w]) -
        SCHeat.angY (subOcc G d x s (freeSet G x s σ S) [x, w])| :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => psiK_nonneg hK.le (abs_nonneg _))
  by_cases hxF0 : x ∈ F0
  swap
  · have hxFS : x ∉ freeSet G x s σ S := fun h => hxF0 (freeSet_mono_empty G x s σ S h)
    rw [subOcc_of_notMem G d x s F0 [x] hxF0, subOcc_of_notMem G d x s _ [x] hxFS,
      sub_self, abs_zero]
    linarith
  by_cases hxFS : x ∈ freeSet G x s σ S
  · obtain ⟨h0a, h1a⟩ := subOcc_bounds G hd x s F0 [x]
    obtain ⟨h0b, h1b⟩ := subOcc_bounds G hd x s (freeSet G x s σ S) [x]
    have h1 := abs_sub_le_two_angY h0a h1a h0b h1b
    rw [angY_subOcc_rec G hd hball hx_in hxF0, angY_subOcc_rec G hd hball hx_in hxFS] at h1
    have hlip := SCHeat.H12F.angA_lip hl0 le_rfl
      (fun w : ballCh G x [x] => SCHeat.angY (subOcc G d x s F0 ([x] ++ [w.1])))
      (fun w : ballCh G x [x] => SCHeat.angY (subOcc G d x s (freeSet G x s σ S) ([x] ++ [w.1])))
    have hbeta : Real.sqrt (lamc d / (1 + lamc d)) ≤ 1 :=
      Real.sqrt_le_one.2 ((div_le_one (by linarith [lamc_pos hd])).2 (by linarith))
    have hlip1 : |SCRP.angA (lamc d) (fun w : ballCh G x [x] =>
          SCHeat.angY (subOcc G d x s F0 ([x] ++ [w.1]))) -
        SCRP.angA (lamc d) (fun w : ballCh G x [x] =>
          SCHeat.angY (subOcc G d x s (freeSet G x s σ S) ([x] ++ [w.1])))| ≤
        ∑ w ∈ G.neighborFinset x, |SCHeat.angY (subOcc G d x s F0 [x, w]) -
          SCHeat.angY (subOcc G d x s (freeSet G x s σ S) [x, w])| := by
      refine hlip.trans ?_
      have hsum_nonneg : 0 ≤ ∑ w : ballCh G x [x],
          |SCHeat.angY (subOcc G d x s F0 ([x] ++ [w.1])) -
            SCHeat.angY (subOcc G d x s (freeSet G x s σ S) ([x] ++ [w.1]))| :=
        Finset.sum_nonneg fun _ _ => abs_nonneg _
      calc Real.sqrt (lamc d / (1 + lamc d)) * _ ≤ 1 * _ :=
            mul_le_mul_of_nonneg_right hbeta hsum_nonneg
        _ = ∑ w ∈ ballCh G x [x], |SCHeat.angY (subOcc G d x s F0 [x, w]) -
            SCHeat.angY (subOcc G d x s (freeSet G x s σ S) [x, w])| := by
            rw [one_mul]
            exact Finset.sum_coe_sort (ballCh G x [x]) (fun w =>
              |SCHeat.angY (subOcc G d x s F0 [x, w]) -
                SCHeat.angY (subOcc G d x s (freeSet G x s σ S) [x, w])|)
        _ = _ := by rw [hch_nil]
    have hpsi : ∑ w ∈ G.neighborFinset x, |SCHeat.angY (subOcc G d x s F0 [x, w]) -
          SCHeat.angY (subOcc G d x s (freeSet G x s σ S) [x, w])| ≤
        K⁻¹ * ∑ w ∈ G.neighborFinset x, psiK K |SCHeat.angY (subOcc G d x s F0 [x, w]) -
          SCHeat.angY (subOcc G d x s (freeSet G x s σ S) [x, w])| := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun w _ => ?_
      have h := mul_le_psiK hK.le (abs_nonneg (SCHeat.angY (subOcc G d x s F0 [x, w]) -
        SCHeat.angY (subOcc G d x s (freeSet G x s σ S) [x, w])))
      have := mul_le_mul_of_nonneg_left h (inv_nonneg.2 hK.le)
      rwa [inv_mul_cancel_left₀ hK.ne'] at this
    linarith
  · obtain ⟨h0a, h1a⟩ := subOcc_bounds G hd x s F0 [x]
    obtain ⟨h0b, h1b⟩ := subOcc_bounds G hd x s (freeSet G x s σ S) [x]
    have hle1 : |subOcc G d x s F0 [x] - subOcc G d x s (freeSet G x s σ S) [x]| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith
    have hex_w : ∃ w ∈ nbClosed G x, w ∈ S := by
      obtain ⟨-, -, hxB⟩ := mem_filter.1 hxF0
      by_cases hxS : x ∈ S
      · exact ⟨x, mem_insert_self x _, hxS⟩
      · by_contra hnone; push Not at hnone
        apply hxFS
        refine mem_filter.2 ⟨hxU, hxS, fun z hz hadj => ?_⟩
        rcases mem_union.1 hz with hzB | hzS
        · exact hxB z (mem_union_left _ hzB) hadj
        · exact absurd hzS (hnone z (mem_insert_of_mem ((SimpleGraph.mem_neighborFinset _ _ _).2 hadj)))
    obtain ⟨w₀, hw₀nb, hw₀S⟩ := hex_w
    have hone_le : (1 : ℝ) ≤ ∑ w ∈ nbClosed G x, if w ∈ S then (1 : ℝ) else 0 := by
      calc (1 : ℝ) = if w₀ ∈ S then (1 : ℝ) else 0 := by rw [if_pos hw₀S]
        _ ≤ ∑ w ∈ nbClosed G x, if w ∈ S then (1 : ℝ) else 0 :=
            Finset.single_le_sum (f := fun w => if w ∈ S then (1 : ℝ) else 0)
              (fun _ _ => by split_ifs <;> norm_num) hw₀nb
    linarith

/-- Radius `s ≥ 2` bound: `pinErr ≤ C * ∑_{nb2 x} (H + incMax u)`. -/
lemma pinErr_ge_two_le {d : ℕ} (hd : 2 ≤ d) {b c K C : ℝ} (hb : 2 < b) (hc : 0 < c) (hK : 0 < K)
    (hC4 : 4 ≤ C) (hCD : psiK K (am_A0 d) + c * psiK K (am_A0 d) ^ 3 ≤ C)
    (hCK : 6 * K⁻¹ ≤ C)
    (hp16 : ∀ lam : ℝ, 0 ≤ lam → lam ≤ lamc d → ∀ y : Fin d → ℝ, (∀ i, 0 ≤ y i ∧ y i ≤ am_A0 d) →
      ∃ α : Fin d → ℝ, (∀ i, 0 ≤ α i) ∧ (d : ℝ) ^ (b - 1) * ∑ i, α i ^ b ≤ 1 ∧
        ∀ y' : Fin d → ℝ, (∀ i, 0 ≤ y' i ∧ y' i ≤ am_A0 d) →
          psiK K |SCRP.angA lam y - SCRP.angA lam y'| +
              c * psiK K |SCRP.angA lam y - SCRP.angA lam y'| ^ 3 ≤
            ∑ i, α i * psiK K |y i - y' i|)
    {a x : V} {s : ℕ} (hax : G.Adj a x) (hs : 2 ≤ s) (hball : SCCutsPre.FullBall G d x s)
    {H : V → ℝ} (hH : ∀ z, 0 ≤ H z ∧ H z ≤ 1)
    {σ : V → Bool} (hσ : 0 < SCCutsPre.muC G d σ) {π : Finset V → ℝ} (hπ : IsPinLaw H π) :
    let q := b / (b - 1)
    let C₄ := ((d : ℝ) + 2) * C
    let bsrc : V → ℝ := fun z => ((d : ℝ) + 2)⁻¹ * ∑ v ∈ nbClosed G z, H v
    let u := SCPositive.extDart G d q c C₄ bsrc
    pinErr G d a x s σ π ≤ C * ∑ z ∈ nb2 G x, (H z + SCGen.incMax G u z) := by
  intro q C₄ bsrc u
  have hμ : ∀ τ, 0 ≤ SCCutsPre.muC G d τ := SCPositive.hcMu_nonneg G (fun _ => (lamc_pos hd).le)
  have hl0 := (lamc_pos hd).le
  set F0 := freeSet G x s σ ∅ with hF0_def
  have hx_in : [x] ∈ pInt G x s := mem_filter.2 ⟨pfrom_nil_mem G x, by simp; omega⟩
  have hxa_in : [x, a] ∈ pInt G x s :=
    mem_filter.2 ⟨pfrom_concat G (pfrom_nil_mem G x) (by simp [hax.ne])
      (by simpa using hax.symm), by simp [hs]⟩
  have hxU : x ∈ ballU G x s := mem_image.2 ⟨[x], hx_in, rfl⟩
  have haU : a ∈ ballU G x s := mem_image.2 ⟨[x, a], hxa_in, rfl⟩
  have hT_x : ∀ T : Finset V, T ⊆ ballU G x s →
      SCClock.hcOcc G (fun _ => lamc d) T x = subOcc G d x s T [x] := by
    intro T hTU
    unfold subOcc
    rw [ballSub_nil G (by omega), inter_eq_left.2 hTU]; rfl
  have hT_a : ∀ T : Finset V, T ⊆ ballU G x s →
      SCClock.hcOcc G (fun _ => lamc d) T a =
        (1 - subOcc G d x s T [x]) * subOcc G d x s T [x, a] := by
    intro T hTU
    obtain ⟨hAB, hdisj, hxB, haA, hcut⟩ := ballSub_child_cut G hs hax hball T hTU
    have h := hcOcc_child_cut G (fun _ => hl0) hdisj hxB haA hax.symm hcut
    rw [hAB, hT_x T hTU] at h
    exact h
  -- Pointwise bound on `|M0 - M0pin|` for every `S`
  have hpt : ∀ S : Finset V, |M0 G d a x s σ - M0pin G d a x s S σ| ≤
      (if x ∈ S then (1 : ℝ) else 0) + (if a ∈ S then (1 : ℝ) else 0) +
        2 * (∑ w ∈ nbClosed G x, if w ∈ S then (1 : ℝ) else 0) +
        6 * K⁻¹ * ∑ w ∈ G.neighborFinset x,
          psiK K |SCHeat.angY (subOcc G d x s F0 [x, w]) -
            SCHeat.angY (subOcc G d x s (freeSet G x s σ S) [x, w])| := by
    intro S
    have hsub := condE_Yrow_sub_le G hd hax s S hσ
    have hx_term : |SCCutsPre.condE (SCCutsPre.muC G d) (SCLarge.sphere G x s) (SCCutsPre.occB x) σ -
        SCCutsPre.condE (SCCutsPre.muC G d) (SCLarge.sphere G x s ∪ S) (SCCutsPre.occB x) σ| ≤
        (if x ∈ S then (1 : ℝ) else 0) +
          |subOcc G d x s F0 [x] - subOcc G d x s (freeSet G x s σ S) [x]| := by
      by_cases hxS : x ∈ S
      · rw [if_pos hxS]
        obtain ⟨h1, h2⟩ := condE_occB_bounds hμ (SCLarge.sphere G x s) x σ
        obtain ⟨h3, h4⟩ := condE_occB_bounds hμ (SCLarge.sphere G x s ∪ S) x σ
        have : |SCCutsPre.condE (SCCutsPre.muC G d) (SCLarge.sphere G x s) (SCCutsPre.occB x) σ -
            SCCutsPre.condE (SCCutsPre.muC G d) (SCLarge.sphere G x s ∪ S) (SCCutsPre.occB x) σ| ≤ 1 := by
          rw [abs_le]; constructor <;> linarith
        linarith [abs_nonneg (subOcc G d x s F0 [x] - subOcc G d x s (freeSet G x s σ S) [x])]
      · rw [if_neg hxS, zero_add]
        have h1 := condE_pin_eq_hcOcc G hd hball hσ ∅ hxU (notMem_empty x)
        rw [union_empty] at h1
        have h2 := condE_pin_eq_hcOcc G hd hball hσ S hxU hxS
        rw [h1, h2, hT_x F0 (freeSet_subset_ballU G x s σ ∅),
          hT_x _ (freeSet_subset_ballU G x s σ S)]
    have ha_term : |SCCutsPre.condE (SCCutsPre.muC G d) (SCLarge.sphere G x s) (SCCutsPre.occB a) σ -
        SCCutsPre.condE (SCCutsPre.muC G d) (SCLarge.sphere G x s ∪ S) (SCCutsPre.occB a) σ| ≤
        (if a ∈ S then (1 : ℝ) else 0) +
          |subOcc G d x s F0 [x] - subOcc G d x s (freeSet G x s σ S) [x]| +
          |subOcc G d x s F0 [x, a] - subOcc G d x s (freeSet G x s σ S) [x, a]| := by
      by_cases haS : a ∈ S
      · rw [if_pos haS]
        obtain ⟨h1, h2⟩ := condE_occB_bounds hμ (SCLarge.sphere G x s) a σ
        obtain ⟨h3, h4⟩ := condE_occB_bounds hμ (SCLarge.sphere G x s ∪ S) a σ
        have : |SCCutsPre.condE (SCCutsPre.muC G d) (SCLarge.sphere G x s) (SCCutsPre.occB a) σ -
            SCCutsPre.condE (SCCutsPre.muC G d) (SCLarge.sphere G x s ∪ S) (SCCutsPre.occB a) σ| ≤ 1 := by
          rw [abs_le]; constructor <;> linarith
        linarith [abs_nonneg (subOcc G d x s F0 [x] - subOcc G d x s (freeSet G x s σ S) [x]),
          abs_nonneg (subOcc G d x s F0 [x, a] - subOcc G d x s (freeSet G x s σ S) [x, a])]
      · rw [if_neg haS, zero_add]
        have h1 := condE_pin_eq_hcOcc G hd hball hσ ∅ haU (notMem_empty a)
        rw [union_empty] at h1
        have h2 := condE_pin_eq_hcOcc G hd hball hσ S haU haS
        rw [h1, h2, hT_a F0 (freeSet_subset_ballU G x s σ ∅),
          hT_a _ (freeSet_subset_ballU G x s σ S)]
        set p := subOcc G d x s F0 [x]
        set p' := subOcc G d x s (freeSet G x s σ S) [x]
        set m := subOcc G d x s F0 [x, a]
        set m' := subOcc G d x s (freeSet G x s σ S) [x, a]
        obtain ⟨hp0, hp1⟩ := subOcc_bounds G hd x s F0 [x]
        obtain ⟨hm0', hm1'⟩ := subOcc_bounds G hd x s (freeSet G x s σ S) [x, a]
        have hrew : (1 - p) * m - (1 - p') * m' = (1 - p) * (m - m') - (p - p') * m' := by ring
        rw [hrew]
        calc |(1 - p) * (m - m') - (p - p') * m'|
            ≤ |(1 - p) * (m - m')| + |(p - p') * m'| := abs_sub _ _
          _ = (1 - p) * |m - m'| + |p - p'| * m' := by
              rw [abs_mul, abs_mul, abs_of_nonneg (by linarith), abs_of_nonneg hm0']
          _ ≤ 1 * |m - m'| + |p - p'| * 1 := by
              nlinarith [abs_nonneg (m - m'), abs_nonneg (p - p')]
          _ = |p - p'| + |m - m'| := by ring
    have hma : |subOcc G d x s F0 [x, a] - subOcc G d x s (freeSet G x s σ S) [x, a]| ≤
        2 * K⁻¹ * ∑ w ∈ G.neighborFinset x,
          psiK K |SCHeat.angY (subOcc G d x s F0 [x, w]) -
            SCHeat.angY (subOcc G d x s (freeSet G x s σ S) [x, w])| := by
      obtain ⟨h0a, h1a⟩ := subOcc_bounds G hd x s F0 [x, a]
      obtain ⟨h0b, h1b⟩ := subOcc_bounds G hd x s (freeSet G x s σ S) [x, a]
      have h1 := abs_sub_le_two_angY h0a h1a h0b h1b
      have h2 := mul_le_psiK hK.le (abs_nonneg (SCHeat.angY (subOcc G d x s F0 [x, a]) -
        SCHeat.angY (subOcc G d x s (freeSet G x s σ S) [x, a])))
      have h3 : |SCHeat.angY (subOcc G d x s F0 [x, a]) -
          SCHeat.angY (subOcc G d x s (freeSet G x s σ S) [x, a])| ≤
          K⁻¹ * psiK K |SCHeat.angY (subOcc G d x s F0 [x, a]) -
            SCHeat.angY (subOcc G d x s (freeSet G x s σ S) [x, a])| := by
        have := mul_le_mul_of_nonneg_left h2 (inv_nonneg.2 hK.le)
        rwa [inv_mul_cancel_left₀ hK.ne'] at this
      have h4 : psiK K |SCHeat.angY (subOcc G d x s F0 [x, a]) -
            SCHeat.angY (subOcc G d x s (freeSet G x s σ S) [x, a])| ≤
          ∑ w ∈ G.neighborFinset x, psiK K |SCHeat.angY (subOcc G d x s F0 [x, w]) -
            SCHeat.angY (subOcc G d x s (freeSet G x s σ S) [x, w])| :=
        Finset.single_le_sum
          (f := fun w => psiK K |SCHeat.angY (subOcc G d x s F0 [x, w]) -
            SCHeat.angY (subOcc G d x s (freeSet G x s σ S) [x, w])|)
          (fun _ _ => psiK_nonneg hK.le (abs_nonneg _))
          ((SimpleGraph.mem_neighborFinset _ _ _).2 hax.symm)
      calc |subOcc G d x s F0 [x, a] - subOcc G d x s (freeSet G x s σ S) [x, a]|
          ≤ 2 * |SCHeat.angY (subOcc G d x s F0 [x, a]) -
              SCHeat.angY (subOcc G d x s (freeSet G x s σ S) [x, a])| := h1
        _ ≤ 2 * (K⁻¹ * psiK K |SCHeat.angY (subOcc G d x s F0 [x, a]) -
              SCHeat.angY (subOcc G d x s (freeSet G x s σ S) [x, a])|) :=
            mul_le_mul_of_nonneg_left h3 (by norm_num)
        _ = 2 * K⁻¹ * psiK K |SCHeat.angY (subOcc G d x s F0 [x, a]) -
              SCHeat.angY (subOcc G d x s (freeSet G x s σ S) [x, a])| := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h4 (by positivity)
    have hr := pinErr_root_diff G hd hK hs hball σ S
    rw [← hF0_def] at hr
    have hadd := hsub.trans (add_le_add hx_term ha_term)
    calc |M0 G d a x s σ - M0pin G d a x s S σ|
        ≤ ((if x ∈ S then (1 : ℝ) else 0) +
            |subOcc G d x s F0 [x] - subOcc G d x s (freeSet G x s σ S) [x]|) +
          ((if a ∈ S then (1 : ℝ) else 0) +
            |subOcc G d x s F0 [x] - subOcc G d x s (freeSet G x s σ S) [x]| +
            |subOcc G d x s F0 [x, a] - subOcc G d x s (freeSet G x s σ S) [x, a]|) := hadd
      _ = (if x ∈ S then (1 : ℝ) else 0) + (if a ∈ S then (1 : ℝ) else 0) +
            2 * |subOcc G d x s F0 [x] - subOcc G d x s (freeSet G x s σ S) [x]| +
            |subOcc G d x s F0 [x, a] - subOcc G d x s (freeSet G x s σ S) [x, a]| := by ring
      _ ≤ (if x ∈ S then (1 : ℝ) else 0) + (if a ∈ S then (1 : ℝ) else 0) +
            2 * ((∑ w ∈ nbClosed G x, if w ∈ S then (1 : ℝ) else 0) +
              2 * K⁻¹ * ∑ w ∈ G.neighborFinset x,
                psiK K |SCHeat.angY (subOcc G d x s F0 [x, w]) -
                  SCHeat.angY (subOcc G d x s (freeSet G x s σ S) [x, w])|) +
            2 * K⁻¹ * ∑ w ∈ G.neighborFinset x,
              psiK K |SCHeat.angY (subOcc G d x s F0 [x, w]) -
                SCHeat.angY (subOcc G d x s (freeSet G x s σ S) [x, w])| := by
            have h2r := mul_le_mul_of_nonneg_left hr (by norm_num : (0 : ℝ) ≤ 2)
            exact add_le_add (add_le_add le_rfl h2r) hma
      _ = _ := by ring
  -- Average over `π`
  have havg : pinErr G d a x s σ π ≤
      H x + H a + 2 * ∑ w ∈ nbClosed G x, H w +
        6 * K⁻¹ * ∑ w ∈ G.neighborFinset x, disp G d K x s σ π [x, w] := by
    unfold pinErr
    have hsum_ind : ∀ z : V, ∑ S, π S * (if z ∈ S then (1 : ℝ) else 0) ≤ H z := fun z => by
      have : ∑ S, π S * (if z ∈ S then (1 : ℝ) else 0) = ∑ S ∈ univ.filter (fun S => z ∈ S), π S := by
        rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun S _ => by split_ifs <;> ring
      rw [this]; exact hπ.2.2 z
    calc ∑ S, π S * |M0 G d a x s σ - M0pin G d a x s S σ|
        ≤ ∑ S, π S * ((if x ∈ S then (1 : ℝ) else 0) + (if a ∈ S then (1 : ℝ) else 0) +
            2 * (∑ w ∈ nbClosed G x, if w ∈ S then (1 : ℝ) else 0) +
            6 * K⁻¹ * ∑ w ∈ G.neighborFinset x,
              psiK K |SCHeat.angY (subOcc G d x s F0 [x, w]) -
                SCHeat.angY (subOcc G d x s (freeSet G x s σ S) [x, w])|) :=
          Finset.sum_le_sum fun S _ => mul_le_mul_of_nonneg_left (hpt S) (hπ.1 S)
      _ = (∑ S, π S * if x ∈ S then (1 : ℝ) else 0) +
          (∑ S, π S * if a ∈ S then (1 : ℝ) else 0) +
          2 * (∑ w ∈ nbClosed G x, ∑ S, π S * if w ∈ S then (1 : ℝ) else 0) +
          6 * K⁻¹ * ∑ w ∈ G.neighborFinset x, disp G d K x s σ π [x, w] := by
          simp_rw [mul_add, Finset.sum_add_distrib]
          congr 1
          · congr 1
            rw [Finset.mul_sum]
            simp_rw [← mul_assoc, mul_comm _ (2 : ℝ), mul_assoc, ← Finset.mul_sum, Finset.mul_sum]
            rw [Finset.sum_comm]
          · trans ∑ S, 6 * K⁻¹ * ∑ w ∈ G.neighborFinset x,
                π S * psiK K |SCHeat.angY (subOcc G d x s F0 [x, w]) -
                  SCHeat.angY (subOcc G d x s (freeSet G x s σ S) [x, w])|
            · refine Finset.sum_congr rfl fun S _ => ?_
              rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
              exact Finset.sum_congr rfl fun w _ => by ring
            · rw [← Finset.mul_sum, Finset.sum_comm]
              rfl
      _ ≤ _ := by
          have h3 := Finset.sum_le_sum fun w (_ : w ∈ nbClosed G x) => hsum_ind w
          linarith [hsum_ind x, hsum_ind a]
  -- Compare `disp [x, w] ≤ u x w ≤ incMax G u w` and lift to `nb2 G x`
  have hH_sum : H x + H a + 2 * ∑ w ∈ nbClosed G x, H w ≤ 4 * ∑ z ∈ nb2 G x, H z := by
    have hnb : ∑ w ∈ nbClosed G x, H w ≤ ∑ z ∈ nb2 G x, H z :=
      Finset.sum_le_sum_of_subset_of_nonneg (nbClosed_subset_nb2 G x) fun z _ _ => (hH z).1
    have hHx : H x ≤ ∑ z ∈ nb2 G x, H z :=
      Finset.single_le_sum (fun z _ => (hH z).1) (nbClosed_subset_nb2 G x (mem_insert_self x _))
    have hHa : H a ≤ ∑ z ∈ nb2 G x, H z :=
      Finset.single_le_sum (fun z _ => (hH z).1)
        (nbClosed_subset_nb2 G x (mem_insert_of_mem ((SimpleGraph.mem_neighborFinset _ _ _).2 hax.symm)))
    linarith
  have hu0 : ∀ y z, G.Adj y z → 0 ≤ u y z := fun y z _ => SCPositive.extDart_nonneg G d q c C₄ bsrc y z
  have hf0 : ∀ z, 0 ≤ SCGen.incMax G u z := fun z =>
    (SCGen.max_attain G u hu0 (SCGen.incMax G) (Or.inr rfl) z).1
  have hu_sum : ∑ w ∈ G.neighborFinset x, disp G d K x s σ π [x, w] ≤
      ∑ z ∈ nb2 G x, SCGen.incMax G u z := by
    calc ∑ w ∈ G.neighborFinset x, disp G d K x s σ π [x, w]
        ≤ ∑ w ∈ G.neighborFinset x, SCGen.incMax G u w := by
          refine Finset.sum_le_sum fun w hw => ?_
          have hxw : G.Adj x w := (SimpleGraph.mem_neighborFinset _ _ _).1 hw
          exact (disp_root_nbr_le_extDart G hd hb hc hK hCD hp16 hs hball hH hπ hxw).trans
            ((SCGen.max_attain G u hu0 (SCGen.incMax G) (Or.inr rfl) w).2.1 x hxw)
      _ ≤ ∑ z ∈ nb2 G x, SCGen.incMax G u z :=
          Finset.sum_le_sum_of_subset_of_nonneg
            ((subset_insert x _).trans (nbClosed_subset_nb2 G x)) fun z _ _ => hf0 z
  have hHsum0 : 0 ≤ ∑ z ∈ nb2 G x, H z := Finset.sum_nonneg fun z _ => (hH z).1
  have hfsum0 : 0 ≤ ∑ z ∈ nb2 G x, SCGen.incMax G u z := Finset.sum_nonneg fun z _ => hf0 z
  rw [Finset.sum_add_distrib, mul_add]
  nlinarith [mul_le_mul_of_nonneg_left hu_sum (by positivity : (0 : ℝ) ≤ 6 * K⁻¹),
    mul_le_mul_of_nonneg_right hC4 hHsum0, mul_le_mul_of_nonneg_right hCK hfsum0]

end Query

end P17MsgAux

/-- **[P17-MSG]**: proved from `[P16]` (`SCCutsSparseNodes.lean`, `cuts.md:195-205, 215`). -/
theorem p17_msg_proof {d : ℕ} (hd : 2 ≤ d) (h16 : P16Stmt d) : P17MsgStmt d := by
  obtain ⟨b, c, K, hb, hc, hK, hp16⟩ := h16
  set q : ℝ := b / (b - 1) with hq_def
  have hq1 : 1 < q := by rw [hq_def, one_lt_div (by linarith)]; linarith
  have hq2 : q < 2 := by rw [hq_def, div_lt_iff₀ (by linarith)]; linarith
  set Ddel : ℝ := psiK K (am_A0 d) + c * psiK K (am_A0 d) ^ 3 with hDdel_def
  set C : ℝ := max 4 (max Ddel (6 * K⁻¹)) with hC_def
  have hC4 : 4 ≤ C := le_max_left _ _
  have hCD : Ddel ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hCK : 6 * K⁻¹ ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  have hC0 : 0 ≤ C := by linarith
  set C₄ : ℝ := ((d : ℝ) + 2) * C with hC₄_def
  have hC₄0 : 0 ≤ C₄ := by positivity
  obtain ⟨U, hU0, hExtSup⟩ := SCPositive.ext_sup_proof hd q c C₄ hq1 hq2 hc hC₄0
  refine ⟨q, c, U, C, hq1, hq2, hc, hU0, hC0, ?_⟩
  intro V _ _ G _ hdeg H hH
  set bsrc : V → ℝ := fun z => ((d : ℝ) + 2)⁻¹ * ∑ v ∈ nbClosed G z, H v with hbsrc_def
  have hbsrc : ∀ z, 0 ≤ bsrc z ∧ bsrc z ≤ 1 := by
    intro z
    have hcard : (nbClosed G z).card ≤ d + 2 := by
      unfold nbClosed
      calc (insert z (G.neighborFinset z)).card ≤ (G.neighborFinset z).card + 1 := card_insert_le _ _
        _ = G.degree z + 1 := by rw [SimpleGraph.card_neighborFinset_eq_degree]
        _ ≤ d + 2 := by linarith [hdeg z]
    have hcardR : ((nbClosed G z).card : ℝ) ≤ (d : ℝ) + 2 := by exact_mod_cast hcard
    refine ⟨mul_nonneg (inv_nonneg.2 (by positivity)) (Finset.sum_nonneg fun v _ => (hH v).1), ?_⟩
    rw [hbsrc_def, inv_mul_le_iff₀ (by positivity), mul_one]
    calc ∑ v ∈ nbClosed G z, H v ≤ ∑ _v ∈ nbClosed G z, (1 : ℝ) :=
          Finset.sum_le_sum fun v _ => (hH v).2
      _ = ((nbClosed G z).card : ℝ) := by simp
      _ ≤ (d : ℝ) + 2 := hcardR
  obtain ⟨huBnd, huSup⟩ := hExtSup V G hdeg bsrc hbsrc
  set u := SCPositive.extDart G d q c C₄ bsrc with hu_def
  have hCb : (fun z => C₄ * bsrc z) = hEnv G C H := by
    funext z; simp only [C₄, bsrc, hEnv]; field_simp
  rw [hCb] at huSup
  refine ⟨u, huBnd, huSup, fun a x s hax hs1 hball => ?_⟩
  have hf0 : ∀ z, 0 ≤ SCGen.incMax G u z := fun z =>
    (SCGen.max_attain G u (fun y w h => (huBnd y w h).1) (SCGen.incMax G) (Or.inr rfl) z).1
  have hRHS0 : 0 ≤ C * ∑ z ∈ nb2 G x, (H z + SCGen.incMax G u z) :=
    mul_nonneg hC0 (Finset.sum_nonneg fun z _ => add_nonneg (hH z).1 (hf0 z))
  refine Real.sSup_le ?_ hRHS0
  rintro e ⟨σ, π, hσ, hπ, rfl⟩
  rcases eq_or_lt_of_le hs1 with rfl | hgt
  · have h1 := P17MsgAux.pinErr_one_le G hd hax hball hσ hπ
    have hHx : H x ≤ ∑ z ∈ nb2 G x, (H z + SCGen.incMax G u z) := by
      calc H x ≤ H x + SCGen.incMax G u x := by linarith [hf0 x]
        _ ≤ ∑ z ∈ nb2 G x, (H z + SCGen.incMax G u z) :=
            Finset.single_le_sum (fun z _ => add_nonneg (hH z).1 (hf0 z))
              (P17MsgAux.nbClosed_subset_nb2 G x (mem_insert_self x _))
    nlinarith [Finset.sum_nonneg fun z (_ : z ∈ nb2 G x) => add_nonneg (hH z).1 (hf0 z)]
  · exact P17MsgAux.pinErr_ge_two_le G hd hb hc hK hC4 hCD hCK hp16 hax (by omega) hball hH hσ hπ

/-- The proof has exactly the frozen type of the node. -/
example {d : ℕ} (hd : 2 ≤ d) (h16 : P16Stmt d) :
    P17MsgStmt d = type_of% (p17_msg_proof hd h16) := rfl

end CritFPTAS.SCCutsSparse.N
