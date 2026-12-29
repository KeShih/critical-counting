import CritFPTAS.ConcreteEU4Defs
import CritFPTAS.SCLevelsFinal
import CritFPTAS.SCB26Final
import CritFPTAS.ConcreteDN_bb_backbone
import CritFPTAS.SCProbDV

/-! # ConcreteEU4 node proof: `n9p_of_lvn9w` (`LVN9WStmt` + `SCLevels.N.win` + `kl_lift_jointLaw2` → `N9pIface`) -/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.ConcreteEU4.N

open Finset Real
open CritFPTAS.ConcreteEU4
open CritFPTAS.ConcreteD (StopsSrc bbOf bv sysOf apreY)

private lemma bv_occSet_n9 {V : Type} [Fintype V] [DecidableEq V] (σ : V → Bool) :
    bv (SCProb.occSet σ) = σ := by
  funext u; simp [bv, SCProb.occSet]

private lemma occSet_bv_n9 {V : Type} [Fintype V] [DecidableEq V] (I : Finset V) :
    SCProb.occSet (bv I) = I := by
  ext u; simp [bv, SCProb.occSet]

private lemma sum_finset_toList_range {α : Type*} [DecidableEq α] (s : Finset α) (f : α → ℝ) :
    ∑ y ∈ s, f y = ∑ j ∈ range s.card,
      if h : j < s.toList.length then f (s.toList[j]'h) else 0 := by
  symm
  refine Finset.sum_bij
    (fun j hj => s.toList[j]'(by rw [Finset.length_toList]; exact mem_range.1 hj)) ?_ ?_ ?_ ?_
  · intro j hj; exact Finset.mem_toList.1 (List.getElem_mem _)
  · intro j1 hj1 j2 hj2 heq
    exact (Finset.nodup_toList s).getElem_inj_iff.1 heq
  · intro y hy
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (Finset.mem_toList.2 hy)
    exact ⟨j, mem_range.2 (by rwa [← Finset.length_toList s]), rfl⟩
  · intro j hj
    have hlt : j < s.toList.length := by rw [Finset.length_toList]; exact mem_range.1 hj
    rw [dif_pos hlt]

private lemma capHi_ge_ceil_of_midC {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : ℕ → V) (N Cm Cp M Nst M1 : ℕ)
    (src : StopsSrc V d) (i : src.ι) (g r A0 : ℕ) (hM1 : 1 ≤ M1)
    (hmid : (sysOf G v N Cm Cp M Nst src).midC A0 M Nst M1 i g r) :
    ((⌈(1 / (M1 : ℝ)) * (r : ℝ) - 0⌉₊ : ℕ) : ℕ∞) ≤ SC.Phi.Geo3.capHi G v Cm (src.rows.pos i) := by
  set S := sysOf G v N Cm Cp M Nst src
  have hrho_le_H : (S.rho i : ℕ∞) ≤ S.H i := by
    unfold SCStops.Sys.rho Probe3LEVELS.rhoCap
    have hne : min (S.R i : ℕ∞) (min (S.H i) (S.F i)) ≠ ⊤ :=
      ne_top_of_le_ne_top (ENat.natCast_ne_top _) (min_le_left _ _)
    rw [ENat.natCast_toNat hne]
    exact (min_le_right _ _).trans (min_le_left _ _)
  have hceil_le : ⌈(1 / (M1 : ℝ)) * (r : ℝ) - 0⌉₊ ≤ S.rho i := by
    rw [sub_zero, Nat.ceil_le]
    have hM1' : (0 : ℝ) < (M1 : ℝ) := by exact_mod_cast (by omega : 0 < M1)
    have hrm : (r : ℝ) ≤ (M1 : ℝ) * (S.rho i : ℝ) := by exact_mod_cast hmid.2.2.2.1
    rw [one_div_mul_eq_div, div_le_iff₀ hM1']
    linarith
  exact le_trans (by exact_mod_cast hceil_le) hrho_le_H

/-- **Node 8 (`n9p_of_lvn9w`)**: discharges `SCStops.Sys.N9pIface` on `SCB26.jointLaw2` from
`SCLevels.LVN9WStmt`, `SCLevels.N.win`, `kl_lift_jointLaw2`, `StopRowsGeom`, and `JCard`. -/
theorem n9p_of_lvn9w_proof {d : ℕ} (hd : 2 ≤ d) : N9pOfLVN9WStmt d := by
  intro hN9w hKL K Cadm A0 CB m0 Cm M1 CJ ε₉ hA0 hCB hCm hM1 hCJ hε9pos hε9le
  obtain ⟨C0, hC0, hWin⟩ := SCLevels.N.win hd K Cadm A0 CB hA0 hCB
  have hct_lo : (1 : ℝ) / 4 ≤ 1 / 2 - 1 / (A0 : ℝ) := by
    have hA0' : (4 : ℝ) ≤ (A0 : ℝ) := by exact_mod_cast hA0
    have : 1 / (A0 : ℝ) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hA0'
    linarith
  have hct_hi : 1 / 2 - 1 / (A0 : ℝ) ≤ 1 / 2 := by
    have hA0' : (0 : ℝ) < (A0 : ℝ) := by exact_mod_cast (by omega : 0 < A0)
    have : 0 ≤ 1 / (A0 : ℝ) := by positivity
    linarith
  have hβ_pos : (0 : ℝ) < 1 / (M1 : ℝ) := by
    have : (0 : ℝ) < (M1 : ℝ) := by exact_mod_cast (by omega : 0 < M1)
    positivity
  have hβ_le : 1 / (M1 : ℝ) ≤ 1 := by
    have : (1 : ℝ) ≤ (M1 : ℝ) := by exact_mod_cast hM1
    exact div_le_one_of_le₀ this (by linarith)
  obtain ⟨Clv, hClv, hLV⟩ := hN9w (2 * K) (CB + 1) (3 * m0) Cm (1 / 2 - 1 / (A0 : ℝ)) C0 2 0
    hct_lo hct_hi hC0 (by norm_num) hCm le_rfl (1 / (M1 : ℝ)) hβ_pos hβ_le ε₉ hε9pos hε9le
  let W : ℝ := (d : ℝ) ^ (CB + 1)
  have hW1 : 1 ≤ W := by
    dsimp [W]
    exact one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ d))
  let C9 : ℝ := max (9 * Clv) (3 * (CJ + 1) * Clv * W ^ 2)
  have hC9_nn : 0 ≤ C9 := le_trans (by positivity) (le_max_left _ _)
  refine ⟨C9, hC9_nn, ?_⟩
  intro V _ _ t P w hw K2 X τ M Nst Cp src I c1 c2
  dsimp only
  intro hc1 hc2 hRowOK hMult hJIn hJCard r ν hν
  classical
  set S := sysOf P.GS (bbOf P w) t Cm Cp M Nst src
  -- Handle `r = 0`: `midC` requires `A0 * (1 + g) ≤ 0`, impossible since `4 ≤ A0`.
  by_cases hr0 : r = 0
  · subst hr0
    have hmid0 : ∀ i g, ¬ S.midC A0 M Nst M1 i g 0 := fun i g hm => by
      have h1 : 1 + g ≤ A0 * (1 + g) := Nat.le_mul_of_pos_left _ (by omega)
      have := hm.1; omega
    have hzero : ∀ i g, Probe3LEVELS.ind (S.midC A0 M Nst M1 i g 0) = 0 := fun i g => by
      unfold Probe3LEVELS.ind; rw [if_neg (hmid0 i g)]
    have hlhs0 : ∑ σ, ν σ * ∑ i ∈ I, ∑ g ∈ S.gaps i, Probe3LEVELS.ind (S.midC A0 M Nst M1 i g 0) *
        ∑ y ∈ src.J i g, (((d : ℝ)⁻¹) ^ g * S.dt y 0 σ) ^ 2 = 0 := by
      simp_rw [hzero, zero_mul, sum_const_zero, mul_zero, sum_const_zero]
    have hrhs1 : ∑ i ∈ I, ∑ g ∈ S.gaps i, Probe3LEVELS.ind (S.midC A0 M Nst M1 i g 0) *
        ∑ y ∈ src.J i g, (((d : ℝ)⁻¹) ^ g) ^ 2 = 0 := by
      simp_rw [hzero, zero_mul, sum_const_zero]
    have hJeq : S.J = src.J := rfl
    rw [hJeq, hlhs0, hrhs1, mul_zero, zero_add]
    have hprob := (SCB26.N.jointLaw2_facts hd V K2 P X τ).1
    have hkl0 : 0 ≤ SCProb.kl ν (SCB26.jointLaw2 K2 P X τ) :=
      SCProb.kl_nonneg_of_le ν _ hν.1 hprob.1 hν.2.2 (by rw [hprob.2, hν.2.1])
    positivity
  have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hr0
  obtain ⟨hbb, _⟩ := ConcreteD.N.bb_backbone_proof P w hw
  obtain ⟨νB, hνB, hkl_le, hexp_eq⟩ := hKL.1 K2 P X τ ν hν
  -- Lift the LHS expectation from `jointLaw2` to `muC P.GS d` via `kl_lift_jointLaw2`
  let fObs : (V → Bool) → ℝ := fun σ =>
    ∑ i ∈ I, ∑ g ∈ S.gaps i, Probe3LEVELS.ind (S.midC A0 M Nst M1 i g r) *
      ∑ y ∈ src.J i g, (((d : ℝ)⁻¹) ^ g * S.dt y r (∅, SCProb.occSet σ)) ^ 2
  have hfObs_loc : ∀ σ, fObs σ = fObs (ConcreteD4.restrictS4 P.S σ) := by
    intro σ
    refine sum_congr rfl fun i hi => sum_congr rfl fun g hg => ?_
    refine congrArg₂ (fun a b : ℝ => a * b) rfl ?_
    refine sum_congr rfl fun y hy => ?_
    have hJ := hJIn i hi g hg y hy
    have hdt : S.dt y r (∅, SCProb.occSet σ) =
        S.dt y r (∅, SCProb.occSet (ConcreteD4.restrictS4 P.S σ)) := by
      unfold SCStops.Sys.dt
      dsimp only [S, sysOf]
      rw [bv_occSet_n9, bv_occSet_n9, hJ.1]
      rw [hKL.2 P w src.rows i (hRowOK i hi) y.2 hJ.2.1 r σ,
          hKL.2 P w src.rows i (hRowOK i hi) y.2 hJ.2.1 (r + 1) σ]
    rw [hdt]
  have hlhs_lift : ∑ p, ν p * ∑ i ∈ I, ∑ g ∈ S.gaps i, Probe3LEVELS.ind (S.midC A0 M Nst M1 i g r) *
        ∑ y ∈ src.J i g, (((d : ℝ)⁻¹) ^ g * S.dt y r p) ^ 2 = ∑ σ, νB σ * fObs σ := by
    rw [← hexp_eq fObs hfObs_loc]
    refine sum_congr rfl fun p _ => congrArg (ν p * ·) ?_
    refine sum_congr rfl fun i _ => sum_congr rfl fun g _ => ?_
    refine congrArg₂ (fun a b : ℝ => a * b) rfl ?_
    refine sum_congr rfl fun y _ => ?_
    have hdt : S.dt y r p = S.dt y r (∅, SCProb.occSet (bv p.2)) := by
      simp [SCStops.Sys.dt, S, sysOf, occSet_bv_n9]
    rw [hdt]
  -- Parameterize `(g, j)` buckets: `g ∈ range (r + 1)`, `j ∈ range Jmax`
  let Jmax : ℕ := ⌊CJ * (1 + (r : ℝ))⌋₊ + 1
  have hJcard_le : ∀ i ∈ I, ∀ g ∈ S.gaps i, S.midC A0 M Nst M1 i g r →
      (src.J i g).card ≤ Jmax := by
    intro i _ g hg hm
    have hg_le : g ≤ r := by
      have h1 : 1 + g ≤ A0 * (1 + g) := Nat.le_mul_of_pos_left _ (by omega)
      have := hm.1; omega
    have h1 : ((src.J i g).card : ℝ) ≤ CJ * (1 + (r : ℝ)) := by
      calc ((src.J i g).card : ℝ) ≤ CJ * (1 + (g : ℝ)) := hJCard i g hg
        _ ≤ CJ * (1 + (r : ℝ)) := by gcongr
    have h2 : (src.J i g).card ≤ ⌊CJ * (1 + (r : ℝ))⌋₊ := Nat.le_floor h1
    omega
  have hg_lt : ∀ i g, S.midC A0 M Nst M1 i g r → g < r + 1 := fun i g hm => by
    have h1 : 1 + g ≤ A0 * (1 + g) := Nat.le_mul_of_pos_left _ (by omega)
    have := hm.1; omega
  -- Helper: pick the `j`-th member of `src.J i g` (or `[]` if out of range)
  let pickU : src.ι → ℕ → ℕ → SCLevels.Wd d := fun i g j =>
    if h : j < (src.J i g).toList.length then ((src.J i g).toList[j]'h).2 else []
  let Ibucket : ℕ → ℕ → Finset src.ι := fun g j =>
    I.filter fun i => g ∈ S.gaps i ∧ S.midC A0 M Nst M1 i g r ∧ j < (src.J i g).card
  -- Per-bucket bound from `LVN9WStmt` + `SCLevels.N.win`
  have hbucket : ∀ g ∈ range (r + 1), ∀ j ∈ range Jmax,
      ∑ σ, νB σ * ∑ i ∈ Ibucket g j,
          (((d : ℝ)⁻¹) ^ g * S.dt (i, pickU i g j) r (∅, SCProb.occSet σ)) ^ 2 ≤
        9 * Clv * Real.exp (-(c1 * r)) * ∑ i ∈ Ibucket g j, (((d : ℝ)⁻¹) ^ g) ^ 2 +
        3 * Clv * W ^ 2 * Real.exp (-(c2 * r)) * SCProb.kl νB (SCCutsPre.muC P.GS d) := by
    intro g _ j _
    let F' : SCLevels.LvRows V d src.ι :=
      { pos := src.rows.pos
        T := src.rows.T
        y := fun i => pickU i g j
        W := src.rows.W
        pm := src.rows.pm }
    have hpick_mem : ∀ i ∈ Ibucket g j, (i, pickU i g j) ∈ src.J i g := by
      intro i hi
      have hi' := (mem_filter.1 hi)
      have hlen : j < (src.J i g).toList.length := by rw [Finset.length_toList]; exact hi'.2.2.2
      have hmem : (src.J i g).toList[j]'hlen ∈ src.J i g :=
        Finset.mem_toList.1 (List.getElem_mem hlen)
      have hJ := hJIn i hi'.1 g hi'.2.1 ((src.J i g).toList[j]'hlen) hmem
      have hpair : (i, pickU i g j) = (src.J i g).toList[j]'hlen := by
        ext
        · exact hJ.1.symm
        · dsimp [pickU]; rw [dif_pos hlen]
      rw [hpair]; exact hmem
    have hRow' : ∀ i ∈ Ibucket g j, SCLevels.RowOK P.GS d (bbOf P w) t K Cadm CB g F' i := by
      intro i hi
      have hi' := mem_filter.1 hi
      have hbase := hRowOK i hi'.1
      have hJ := hJIn i hi'.1 g hi'.2.1 (i, pickU i g j) (hpick_mem i hi)
      exact ⟨hbase.pos_le, hbase.adj, hbase.fwd, hbase.wlo, hbase.whi, hbase.adm, hJ.2.1, hJ.2.2⟩
    let Jnp : Finset (src.ι × Fin 3) := (Ibucket g j) ×ˢ univ
    let wt : src.ι × Fin 3 → ℝ := fun _ => ((d : ℝ)⁻¹) ^ g
    have hNP : ∀ x ∈ Jnp, SCLevels.NPRowOK P.GS d (bbOf P w) t (2 * K) (CB + 1)
        (1 / 2 - 1 / (A0 : ℝ)) C0 2 g r (F'.toNP (bbOf P w) r) x := by
      intro x hx
      have hi : x.1 ∈ Ibucket g j := (mem_product.1 hx).1
      have hm := (mem_filter.1 hi).2.2.1
      exact hWin V P.GS P.GS_degree_le (bbOf P w) t hbb F' g r x.1 (hRow' x.1 hi) hm.1 hm.2.2.1 x.2
    have hH1 : ∀ x ∈ Jnp, ((⌈(1 / (M1 : ℝ)) * (r : ℝ) - 0⌉₊ : ℕ) : ℕ∞) ≤
        SC.Phi.Geo3.capHi P.GS (bbOf P w) Cm ((F'.toNP (bbOf P w) r).pos x) := by
      intro x hx
      have hi : x.1 ∈ Ibucket g j := (mem_product.1 hx).1
      exact capHi_ge_ceil_of_midC P.GS (bbOf P w) t Cm Cp M Nst M1 src x.1 g r A0 hM1
        (mem_filter.1 hi).2.2.1
    have hMult3 : ∀ p, (Jnp.filter fun x => (F'.toNP (bbOf P w) r).pos x = p).card ≤ 3 * m0 := by
      intro p
      have hsub : Jnp.filter (fun x => (F'.toNP (bbOf P w) r).pos x = p) ⊆
          (I.filter fun i => src.rows.pos i = p) ×ˢ (univ : Finset (Fin 3)) := by
        intro x hx
        have hx' := mem_filter.1 hx
        have hi := (mem_product.1 hx'.1).1
        exact mem_product.2 ⟨mem_filter.2 ⟨(mem_filter.1 hi).1, hx'.2⟩, mem_univ _⟩
      calc (Jnp.filter fun x => (F'.toNP (bbOf P w) r).pos x = p).card
          ≤ ((I.filter fun i => src.rows.pos i = p) ×ˢ (univ : Finset (Fin 3))).card := card_le_card hsub
        _ = (I.filter fun i => src.rows.pos i = p).card * 3 := by simp
        _ ≤ m0 * 3 := Nat.mul_le_mul_right 3 (hMult p)
        _ = 3 * m0 := Nat.mul_comm _ _
    have hWt_le : ∀ x ∈ Jnp, wt x ≤ W * (F'.toNP (bbOf P w) r).u x := by
      intro x hx
      have hi : x.1 ∈ Ibucket g j := (mem_product.1 hx).1
      have hylen : (F'.y x.1).length ≤ g + CB := (hRow' x.1 hi).ylen
      have hroute : ((F'.toNP (bbOf P w) r).yR x).length - 1 = (F'.y x.1).length + 1 := by
        simp [SCLevels.LvRows.toNP, SCLevels.LvRows.yR, SCCutsPre.route]
      have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
      have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 1 ≤ d)
      dsimp only [wt, W, SCLevels.NPRows.u]
      rw [hroute]
      have hpow_le : ((d : ℝ)⁻¹) ^ (g + CB + 1) ≤ ((d : ℝ)⁻¹) ^ ((F'.y x.1).length + 1) :=
        pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ hd1) (by omega)
      have heq : ((d : ℝ)⁻¹) ^ g = (d : ℝ) ^ (CB + 1) * ((d : ℝ)⁻¹) ^ (g + CB + 1) := by
        rw [show g + CB + 1 = (CB + 1) + g by omega, pow_add ((d : ℝ)⁻¹), ← mul_assoc,
          ← mul_pow, mul_inv_cancel₀ hdpos.ne', one_pow, one_mul]
      rw [heq]
      exact mul_le_mul_of_nonneg_left hpow_le (by positivity)
    have hlv := hLV V P.GS P.GS_degree_le (bbOf P w) t hbb (F'.toNP (bbOf P w) r) Jnp g r wt W
      hr1 hW1 hNP hH1 hMult3 (fun _ => by dsimp [wt]; positivity) hWt_le νB hνB.1 hνB.2.1 hνB.2.2
    -- Compare LHS of `hbucket` to `3 * LHS of hlv` via `SCLevels.chg3_sum` + `Probe3LEVELS.dlev_sq_le`
    have hpt_sq : ∀ σ, ∑ i ∈ Ibucket g j,
          (((d : ℝ)⁻¹) ^ g * S.dt (i, pickU i g j) r (∅, SCProb.occSet σ)) ^ 2 ≤
        3 * ∑ x ∈ Jnp, (wt x * SCLevels.nestS P.GS d ((F'.toNP (bbOf P w) r).a x)
          ((F'.toNP (bbOf P w) r).T₁ x) ((F'.toNP (bbOf P w) r).T₂ x) σ) ^ 2 := by
      intro σ
      rw [sum_product, mul_sum]
      refine sum_le_sum fun i _ => ?_
      have hdt_eq : S.dt (i, pickU i g j) r (∅, SCProb.occSet σ) =
          Probe3LEVELS.Dlev (SCLevels.rowS P.GS (bbOf P w) F' r) i σ := by
        unfold Probe3LEVELS.Dlev SCLevels.rowS
        dsimp only
        rw [SCLevels.chg3_sum]
        unfold SCStops.Sys.dt
        dsimp only [S, sysOf, F']
        rw [bv_occSet_n9]
        rfl
      have hsq_le : S.dt (i, pickU i g j) r (∅, SCProb.occSet σ) ^ 2 ≤
          3 * ∑ k : Fin 3, SCLevels.rowS P.GS (bbOf P w) F' r (i, k) σ ^ 2 := by
        rw [hdt_eq]; exact Probe3LEVELS.dlev_sq_le _ i σ
      have hsign_sq : ∀ k : Fin 3,
          SCLevels.rowS P.GS (bbOf P w) F' r (i, k) σ ^ 2 =
            SCLevels.nestS P.GS d ((F'.toNP (bbOf P w) r).a (i, k))
              ((F'.toNP (bbOf P w) r).T₁ (i, k)) ((F'.toNP (bbOf P w) r).T₂ (i, k)) σ ^ 2 := by
        intro k
        rw [SCLevels.rowS_eq, mul_pow]
        have hs : SCLevels.rowSign k ^ 2 = 1 := by
          unfold SCLevels.rowSign; split_ifs <;> norm_num
        rw [hs, one_mul]; rfl
      calc (((d : ℝ)⁻¹) ^ g * S.dt (i, pickU i g j) r (∅, SCProb.occSet σ)) ^ 2
          = (((d : ℝ)⁻¹) ^ g) ^ 2 * S.dt (i, pickU i g j) r (∅, SCProb.occSet σ) ^ 2 := mul_pow _ _ _
        _ ≤ (((d : ℝ)⁻¹) ^ g) ^ 2 * (3 * ∑ k : Fin 3, SCLevels.rowS P.GS (bbOf P w) F' r (i, k) σ ^ 2) :=
            mul_le_mul_of_nonneg_left hsq_le (sq_nonneg _)
        _ = 3 * ∑ k : Fin 3, (wt (i, k) * SCLevels.nestS P.GS d ((F'.toNP (bbOf P w) r).a (i, k))
              ((F'.toNP (bbOf P w) r).T₁ (i, k)) ((F'.toNP (bbOf P w) r).T₂ (i, k)) σ) ^ 2 := by
            dsimp only [wt]; simp_rw [hsign_sq, mul_pow, ← mul_sum]; ring
    have hwt_sum : ∑ x ∈ Jnp, wt x ^ 2 = 3 * ∑ i ∈ Ibucket g j, (((d : ℝ)⁻¹) ^ g) ^ 2 := by
      dsimp [Jnp, wt]
      rw [sum_product]
      simp_rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast; ring
    have hkl_nn : 0 ≤ SCProb.kl νB (SCCutsPre.muC P.GS d) := by
      have hprob := SCProb.hcMu_prob P.GS (fun _ => lamc d) (fun _ => (lamc_pos hd).le)
      exact SCProb.kl_nonneg_of_le νB _ hνB.1 hprob.1 hνB.2.2
        (by change ∑ σ, SCProb.hcMu P.GS _ σ ≤ _; rw [hprob.2, hνB.2.1])
    have hexp1 : Real.exp (-(SCLevels.c1N9 d (1 / 2 - 1 / (A0 : ℝ)) ε₉) * r) ≤ Real.exp (-(c1 * r)) :=
      Real.exp_le_exp.2 (by nlinarith)
    have hexp2 : Real.exp (-(SCLevels.c2N9 d (1 / 2 - 1 / (A0 : ℝ)) Cm (1 / (M1 : ℝ)) ε₉) * r) ≤
        Real.exp (-(c2 * r)) :=
      Real.exp_le_exp.2 (by nlinarith)
    calc ∑ σ, νB σ * ∑ i ∈ Ibucket g j,
            (((d : ℝ)⁻¹) ^ g * S.dt (i, pickU i g j) r (∅, SCProb.occSet σ)) ^ 2
        ≤ ∑ σ, νB σ * (3 * ∑ x ∈ Jnp, (wt x * SCLevels.nestS P.GS d ((F'.toNP (bbOf P w) r).a x)
            ((F'.toNP (bbOf P w) r).T₁ x) ((F'.toNP (bbOf P w) r).T₂ x) σ) ^ 2) :=
          sum_le_sum fun σ _ => mul_le_mul_of_nonneg_left (hpt_sq σ) (hνB.1 σ)
      _ = 3 * ∑ σ, νB σ * ∑ x ∈ Jnp, (wt x * SCLevels.nestS P.GS d ((F'.toNP (bbOf P w) r).a x)
            ((F'.toNP (bbOf P w) r).T₁ x) ((F'.toNP (bbOf P w) r).T₂ x) σ) ^ 2 := by
          rw [mul_sum]; refine sum_congr rfl fun σ _ => by ring
      _ ≤ 3 * (Clv * Real.exp (-(SCLevels.c1N9 d (1 / 2 - 1 / (A0 : ℝ)) ε₉) * r) * ∑ x ∈ Jnp, wt x ^ 2 +
            Clv * W ^ 2 * Real.exp (-(SCLevels.c2N9 d (1 / 2 - 1 / (A0 : ℝ)) Cm (1 / (M1 : ℝ)) ε₉) * r) *
              SCProb.kl νB (SCCutsPre.muC P.GS d)) :=
          mul_le_mul_of_nonneg_left hlv (by norm_num)
      _ ≤ 9 * Clv * Real.exp (-(c1 * r)) * ∑ i ∈ Ibucket g j, (((d : ℝ)⁻¹) ^ g) ^ 2 +
            3 * Clv * W ^ 2 * Real.exp (-(c2 * r)) * SCProb.kl νB (SCCutsPre.muC P.GS d) := by
          rw [hwt_sum]
          have hsum_nn : 0 ≤ ∑ i ∈ Ibucket g j, (((d : ℝ)⁻¹) ^ g) ^ 2 :=
            sum_nonneg fun _ _ => sq_nonneg _
          have h1 : 3 * (Clv * Real.exp (-(SCLevels.c1N9 d (1 / 2 - 1 / (A0 : ℝ)) ε₉) * r) *
                (3 * ∑ i ∈ Ibucket g j, (((d : ℝ)⁻¹) ^ g) ^ 2)) ≤
              9 * Clv * Real.exp (-(c1 * r)) * ∑ i ∈ Ibucket g j, (((d : ℝ)⁻¹) ^ g) ^ 2 := by
            have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hexp1 hsum_nn) hClv
            linarith
          have h2 : 3 * (Clv * W ^ 2 *
                Real.exp (-(SCLevels.c2N9 d (1 / 2 - 1 / (A0 : ℝ)) Cm (1 / (M1 : ℝ)) ε₉) * r) *
                SCProb.kl νB (SCCutsPre.muC P.GS d)) ≤
              3 * Clv * W ^ 2 * Real.exp (-(c2 * r)) * SCProb.kl νB (SCCutsPre.muC P.GS d) := by
            have := mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hexp2 hkl_nn) (mul_nonneg hClv (sq_nonneg W))
            linarith
          linarith
  -- Reindex `∑ σ, νB σ * fObs σ` and `∑ i ∈ I, ...` by `(g, j)` buckets
  have hreindex : ∀ (Fval : src.ι → ℕ → (src.ι × SCLevels.Wd d) → ℝ),
      ∑ i ∈ I, ∑ g ∈ S.gaps i, Probe3LEVELS.ind (S.midC A0 M Nst M1 i g r) *
          ∑ y ∈ src.J i g, Fval i g y =
      ∑ g ∈ range (r + 1), ∑ j ∈ range Jmax, ∑ i ∈ Ibucket g j, Fval i g (i, pickU i g j) := by
    intro Fval
    have hinner : ∀ i ∈ I,
        ∑ g ∈ S.gaps i, Probe3LEVELS.ind (S.midC A0 M Nst M1 i g r) * ∑ y ∈ src.J i g, Fval i g y =
        ∑ g ∈ range (r + 1), ∑ j ∈ range Jmax,
          if g ∈ S.gaps i ∧ S.midC A0 M Nst M1 i g r ∧ j < (src.J i g).card
          then Fval i g (i, pickU i g j) else 0 := by
      intro i hi
      have h1 : ∑ g ∈ S.gaps i, Probe3LEVELS.ind (S.midC A0 M Nst M1 i g r) * ∑ y ∈ src.J i g, Fval i g y =
          ∑ g ∈ range (r + 1), if g ∈ S.gaps i ∧ S.midC A0 M Nst M1 i g r
            then ∑ y ∈ src.J i g, Fval i g y else 0 := by
        rw [← Finset.sum_filter]
        have hsub : (S.gaps i).filter (fun g => S.midC A0 M Nst M1 i g r) =
            (range (r + 1)).filter (fun g => g ∈ S.gaps i ∧ S.midC A0 M Nst M1 i g r) := by
          ext g; simp only [mem_filter, mem_range]
          exact ⟨fun ⟨hg, hm⟩ => ⟨hg_lt i g hm, hg, hm⟩, fun ⟨_, hg, hm⟩ => ⟨hg, hm⟩⟩
        rw [← hsub, Finset.sum_filter]
        refine sum_congr rfl fun g _ => ?_
        unfold Probe3LEVELS.ind; split_ifs <;> simp
      rw [h1]
      refine sum_congr rfl fun g _ => ?_
      by_cases hgm : g ∈ S.gaps i ∧ S.midC A0 M Nst M1 i g r
      · rw [if_pos hgm]
        have hcle : (src.J i g).card ≤ Jmax := hJcard_le i hi g hgm.1 hgm.2
        have hsplit : ∑ j ∈ range Jmax,
            (if g ∈ S.gaps i ∧ S.midC A0 M Nst M1 i g r ∧ j < (src.J i g).card
             then Fval i g (i, pickU i g j) else 0) =
            ∑ j ∈ range (src.J i g).card, Fval i g (i, pickU i g j) := by
          rw [← Finset.sum_filter]
          have hfeq : (range Jmax).filter
              (fun j => g ∈ S.gaps i ∧ S.midC A0 M Nst M1 i g r ∧ j < (src.J i g).card) =
              range (src.J i g).card := by
            ext j; simp only [mem_filter, mem_range, hgm.1, hgm.2, true_and]
            exact ⟨fun h => h.2, fun h => ⟨lt_of_lt_of_le h hcle, h⟩⟩
          rw [hfeq]
        rw [hsplit, sum_finset_toList_range]
        refine sum_congr rfl fun j hj => ?_
        have hjlt : j < (src.J i g).toList.length := by rw [Finset.length_toList]; exact mem_range.1 hj
        rw [dif_pos hjlt]
        have hmem : (src.J i g).toList[j]'hjlt ∈ src.J i g :=
          Finset.mem_toList.1 (List.getElem_mem hjlt)
        have hJ := hJIn i hi g hgm.1 ((src.J i g).toList[j]'hjlt) hmem
        have hpair : (i, pickU i g j) = (src.J i g).toList[j]'hjlt := by
          ext
          · exact hJ.1.symm
          · dsimp [pickU]; rw [dif_pos hjlt]
        rw [hpair]
      · rw [if_neg hgm]
        symm
        refine sum_eq_zero fun j _ => if_neg (fun h => hgm ⟨h.1, h.2.1⟩)
    rw [sum_congr rfl hinner, sum_comm]
    refine sum_congr rfl fun g _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_filter]
  -- Combine all `(g, j)` buckets
  have hsum_lhs : ∑ σ, νB σ * fObs σ =
      ∑ g ∈ range (r + 1), ∑ j ∈ range Jmax, ∑ σ, νB σ * ∑ i ∈ Ibucket g j,
        (((d : ℝ)⁻¹) ^ g * S.dt (i, pickU i g j) r (∅, SCProb.occSet σ)) ^ 2 := by
    have hf : ∀ σ, fObs σ = ∑ g ∈ range (r + 1), ∑ j ∈ range Jmax, ∑ i ∈ Ibucket g j,
        (((d : ℝ)⁻¹) ^ g * S.dt (i, pickU i g j) r (∅, SCProb.occSet σ)) ^ 2 := fun σ =>
      hreindex (fun _ g y => (((d : ℝ)⁻¹) ^ g * S.dt y r (∅, SCProb.occSet σ)) ^ 2)
    simp_rw [hf, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun g _ => ?_
    rw [sum_comm]
  have hsum_rhs_wt : ∑ g ∈ range (r + 1), ∑ j ∈ range Jmax, ∑ i ∈ Ibucket g j,
        (((d : ℝ)⁻¹) ^ g) ^ 2 =
      ∑ i ∈ I, ∑ g ∈ S.gaps i, Probe3LEVELS.ind (S.midC A0 M Nst M1 i g r) *
        ∑ y ∈ src.J i g, (((d : ℝ)⁻¹) ^ g) ^ 2 :=
    (hreindex (fun _ g _ => (((d : ℝ)⁻¹) ^ g) ^ 2)).symm
  have hJmax_le : (Jmax : ℝ) ≤ (CJ + 1) * (1 + (r : ℝ)) := by
    dsimp [Jmax]
    have hfl : (⌊CJ * (1 + (r : ℝ))⌋₊ : ℝ) ≤ CJ * (1 + (r : ℝ)) := Nat.floor_le (by positivity)
    push_cast
    nlinarith
  have hkl_nn_B : 0 ≤ SCProb.kl νB (SCCutsPre.muC P.GS d) := by
    have hprob := SCProb.hcMu_prob P.GS (fun _ => lamc d) (fun _ => (lamc_pos hd).le)
    exact SCProb.kl_nonneg_of_le νB _ hνB.1 hprob.1 hνB.2.2
      (by change ∑ σ, SCProb.hcMu P.GS _ σ ≤ _; rw [hprob.2, hνB.2.1])
  have hJeq : S.J = src.J := rfl
  rw [hJeq, hlhs_lift, hsum_lhs]
  calc ∑ g ∈ range (r + 1), ∑ j ∈ range Jmax, ∑ σ, νB σ * ∑ i ∈ Ibucket g j,
          (((d : ℝ)⁻¹) ^ g * S.dt (i, pickU i g j) r (∅, SCProb.occSet σ)) ^ 2
      ≤ ∑ g ∈ range (r + 1), ∑ j ∈ range Jmax,
          (9 * Clv * Real.exp (-(c1 * r)) * ∑ i ∈ Ibucket g j, (((d : ℝ)⁻¹) ^ g) ^ 2 +
            3 * Clv * W ^ 2 * Real.exp (-(c2 * r)) * SCProb.kl νB (SCCutsPre.muC P.GS d)) :=
        sum_le_sum fun g hg => sum_le_sum fun j hj => hbucket g hg j hj
    _ = 9 * Clv * Real.exp (-(c1 * r)) *
          (∑ g ∈ range (r + 1), ∑ j ∈ range Jmax, ∑ i ∈ Ibucket g j, (((d : ℝ)⁻¹) ^ g) ^ 2) +
        ((r + 1 : ℕ) : ℝ) * (Jmax : ℝ) *
          (3 * Clv * W ^ 2 * Real.exp (-(c2 * r)) * SCProb.kl νB (SCCutsPre.muC P.GS d)) := by
        simp_rw [sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul]
        ring
    _ ≤ C9 * Real.exp (-(c1 * r)) *
          (∑ i ∈ I, ∑ g ∈ S.gaps i, Probe3LEVELS.ind (S.midC A0 M Nst M1 i g r) *
            ∑ y ∈ src.J i g, (((d : ℝ)⁻¹) ^ g) ^ 2) +
        C9 * (1 + (r : ℝ)) ^ 2 * Real.exp (-(c2 * r)) * SCProb.kl ν (SCB26.jointLaw2 K2 P X τ) := by
        rw [hsum_rhs_wt]
        have hwt_nn : 0 ≤ ∑ i ∈ I, ∑ g ∈ S.gaps i, Probe3LEVELS.ind (S.midC A0 M Nst M1 i g r) *
            ∑ y ∈ src.J i g, (((d : ℝ)⁻¹) ^ g) ^ 2 :=
          sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_nonneg
            (by unfold Probe3LEVELS.ind; split_ifs <;> norm_num) (sum_nonneg fun _ _ => sq_nonneg _)
        have h1 : 9 * Clv * Real.exp (-(c1 * r)) *
              (∑ i ∈ I, ∑ g ∈ S.gaps i, Probe3LEVELS.ind (S.midC A0 M Nst M1 i g r) *
                ∑ y ∈ src.J i g, (((d : ℝ)⁻¹) ^ g) ^ 2) ≤
            C9 * Real.exp (-(c1 * r)) *
              (∑ i ∈ I, ∑ g ∈ S.gaps i, Probe3LEVELS.ind (S.midC A0 M Nst M1 i g r) *
                ∑ y ∈ src.J i g, (((d : ℝ)⁻¹) ^ g) ^ 2) := by
          have : 9 * Clv ≤ C9 := le_max_left _ _
          gcongr
        have h2 : ((r + 1 : ℕ) : ℝ) * (Jmax : ℝ) *
              (3 * Clv * W ^ 2 * Real.exp (-(c2 * r)) * SCProb.kl νB (SCCutsPre.muC P.GS d)) ≤
            C9 * (1 + (r : ℝ)) ^ 2 * Real.exp (-(c2 * r)) *
              SCProb.kl ν (SCB26.jointLaw2 K2 P X τ) := by
          have hC9_2 : 3 * (CJ + 1) * Clv * W ^ 2 ≤ C9 := le_max_right _ _
          have hr_eq : ((r + 1 : ℕ) : ℝ) = 1 + (r : ℝ) := by push_cast; ring
          have hfac : ((r + 1 : ℕ) : ℝ) * (Jmax : ℝ) * (3 * Clv * W ^ 2) ≤
              C9 * (1 + (r : ℝ)) ^ 2 := by
            rw [hr_eq]
            calc (1 + (r : ℝ)) * (Jmax : ℝ) * (3 * Clv * W ^ 2)
                ≤ (1 + (r : ℝ)) * ((CJ + 1) * (1 + (r : ℝ))) * (3 * Clv * W ^ 2) := by
                  gcongr
              _ = (3 * (CJ + 1) * Clv * W ^ 2) * (1 + (r : ℝ)) ^ 2 := by ring
              _ ≤ C9 * (1 + (r : ℝ)) ^ 2 := by gcongr
          calc ((r + 1 : ℕ) : ℝ) * (Jmax : ℝ) *
                (3 * Clv * W ^ 2 * Real.exp (-(c2 * r)) * SCProb.kl νB (SCCutsPre.muC P.GS d))
              = (((r + 1 : ℕ) : ℝ) * (Jmax : ℝ) * (3 * Clv * W ^ 2)) *
                  Real.exp (-(c2 * r)) * SCProb.kl νB (SCCutsPre.muC P.GS d) := by ring
            _ ≤ C9 * (1 + (r : ℝ)) ^ 2 * Real.exp (-(c2 * r)) *
                  SCProb.kl ν (SCB26.jointLaw2 K2 P X τ) := by
                gcongr
        linarith

end CritFPTAS.ConcreteEU4.N
