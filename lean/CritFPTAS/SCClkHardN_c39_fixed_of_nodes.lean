import CritFPTAS.SCClkHardLib
import CritFPTAS.snclockFinal

/-!
# CLOCKS-HARD node `c39_fixed_of_nodes` (proof; obligation `scclkhard`, round 1)

Proves the frozen glue statement `SCClkHard.c39_fixed_of_nodes` (`SCClkHardNodes.lean:79`),
providing both `CritFPTAS.SCClkHard.N.c39_fixed_of_nodes` and `CritFPTAS.SCClkHard.c39_fixed_of_nodes_proof`.
Source: `proof/clocks.md:539`.

Reused: `SCClkHard.L.pairwiseDisjoint_nbH`, `SCClkHard.L.nbH_subset_hardB`,
`SCClkHard.L.hardExp_valid`, `SCClkHard.sepRoots_subset`, `SCClock.ClockData.sum_blockLaw_mul_prod`,
`SCClock.ClockData.blockLaw_ne_zero`, `SCClock.ClockData.sum_recordProb`,
`SCClock.ClockData.recordProb_nonneg`, `SCClock.ClockData.restrictB_valid`,
`SCClock.ClockData.annSet_recRestrict`, `Finset.sum_le_sum_of_subset_of_nonneg`.
-/

set_option linter.unusedSectionVars false

noncomputable section

namespace CritFPTAS
namespace SCClkHard
namespace N

open Finset SCScores

/-- `f̂_i` depends on the announced set only through `B_i` (`proof/clocks.md:530`). -/
theorem c39_fixed_of_nodes_fHat_inter {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
    (P : DirectedProblem V d) (l : List V) (u : V → ℝ) (pK : ℝ) (i : V) (A : Finset V) :
    fHat P l u pK i (A ∩ SCClkRows.nbH P l i) = fHat P l u pK i A := by
  unfold fHat
  congr 2
  refine Finset.prod_congr rfl fun v hv => ?_
  simp [Finset.mem_inter, hv]

/-- `f̂_i` on a restricted record equals `f̂_i` on the full record (`proof/clocks.md:530`). -/
theorem c39_fixed_of_nodes_fHat_recRestrict {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
    (P : DirectedProblem V d) (l : List V) (u : V → ℝ) (pK : ℝ) (i : V) (r : List (Finset V)) :
    fHat P l u pK i (SCClock.annSet (SCClock.recRestrict (SCClkRows.nbH P l i) r)) =
      fHat P l u pK i (SCClock.annSet r) := by
  rw [SCClock.ClockData.annSet_recRestrict, c39_fixed_of_nodes_fHat_inter]

/-- The block law `π` sums to `1` over `M.recs K` (`proof/clocks.md:539`). -/
theorem c39_fixed_of_nodes_sum_blockLaw {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
    (P : DirectedProblem V d) (l : List V) (u : V → ℝ) (ε : ℝ)
    (hM : (hardExp P l u ε).Valid) (K : ℕ) :
    ∑ r ∈ (hardExp P l u ε).recs K,
      (hardExp P l u ε).blockLaw (sepRoots P l) (SCClkRows.nbH P l) r = 1 := by
  set M := hardExp P l u ε
  set J := sepRoots P l
  set Bs := SCClkRows.nbH P l
  have h := SCClock.ClockData.sum_blockLaw_mul_prod hM J Bs (L.pairwiseDisjoint_nbH P l) rfl K
    (fun _ _ => (1 : ℝ))
  simp only [prod_const_one, mul_one] at h
  rw [h]
  exact prod_eq_one fun i _ =>
    SCClock.ClockData.sum_recordProb (SCClock.ClockData.restrictB_valid hM (Bs i)) K

/-- Block marginal mean of `f̂_i` equals `z_i(u)` via `MeanPiStmt` (`proof/clocks.md:530`). -/
theorem c39_fixed_of_nodes_block_mean {d : ℕ} (hmean : MeanPiStmt d)
    {V : Type} [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (l : List V) (u : V → ℝ)
    (hu : u ∈ cube (SCForest.exX P l)) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hM : (hardExp P l u ε).Valid) {K : ℕ} (hK : 0 < K) {i : V} (hi : i ∈ sepRoots P l) :
    ∑ s ∈ ((hardExp P l u ε).restrictB (SCClkRows.nbH P l i)).recs K,
        ((hardExp P l u ε).restrictB (SCClkRows.nbH P l i)).recordProb s *
          fHat P l u (1 - (1 - ε) ^ K) i (SCClock.annSet s) =
      maZ (SCForest.exX P l) (labCoef P l) u i := by
  set M := hardExp P l u ε
  set J := sepRoots P l
  set Bs := SCClkRows.nbH P l
  set pK := 1 - (1 - ε) ^ K
  set g : V → List (Finset V) → ℝ := fun j s =>
    if j = i then fHat P l u pK i (SCClock.annSet s) else 1
  have h := SCClock.ClockData.sum_blockLaw_mul_prod hM J Bs (L.pairwiseDisjoint_nbH P l) rfl K g
  have hrhs : ∏ j ∈ J, ∑ s ∈ (M.restrictB (Bs j)).recs K,
        (M.restrictB (Bs j)).recordProb s * g j s =
      ∑ s ∈ (M.restrictB (Bs i)).recs K,
        (M.restrictB (Bs i)).recordProb s * fHat P l u pK i (SCClock.annSet s) := by
    rw [Finset.prod_eq_single i]
    · simp only [g, if_true]
    · intro j _ hji
      simp only [g, if_neg hji, mul_one]
      exact SCClock.ClockData.sum_recordProb (SCClock.ClockData.restrictB_valid hM (Bs j)) K
    · intro hi'; exact absurd hi hi'
  have hlhs : ∑ r ∈ M.recs K, M.blockLaw J Bs r * ∏ j ∈ J, g j (SCClock.recRestrict (Bs j) r) =
      ∑ r ∈ M.recs K, M.blockLaw J Bs r * fHat P l u pK i (SCClock.annSet r) := by
    refine Finset.sum_congr rfl fun r _ => ?_
    congr 1
    rw [Finset.prod_eq_single i]
    · simp only [g, if_true]
      exact c39_fixed_of_nodes_fHat_recRestrict P l u pK i r
    · intro j _ hji
      simp only [g, if_neg hji]
    · intro hi'; exact absurd hi hi'
  rw [← hrhs, ← h, hlhs]
  exact hmean V P l u hu ε hε0 hε1 K hK i hi

/-- **c39_fixed_of_nodes** (frozen `C39FixedStmt` from the six fixed-grid nodes; `proof/clocks.md:539`). -/
theorem c39_fixed_of_nodes {d : ℕ} (hd : 2 ≤ d) (h36 : C36Stmt d) (hub : UnbiasedStmt d)
    (hmean : MeanPiStmt d) (hfb : FHatBoundStmt d) (hten : TensorStmt)
    (hhol : HolderRenyiStmt) : C39FixedStmt d := by
  intro c₀ hc₀ α hα0 _hα1
  set m : ℕ := Nat.ceil ((1 + c₀) / (2 * c₀)) + 1
  set b : ℕ := 2 * m
  have hb_even : Even b := ⟨m, by omega⟩
  have hb_ge2 : 2 ≤ b := by omega
  have hb_half : b / 2 = m := by omega
  have hb_cast : (b : ℝ) = 2 * (m : ℝ) := by simp [b]
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hb_pos : (0 : ℝ) < (b : ℝ) := by positivity
  have hb_le : (1 + c₀) / c₀ ≤ (b : ℝ) := by
    have hceil : (1 + c₀) / (2 * c₀) ≤ (Nat.ceil ((1 + c₀) / (2 * c₀)) : ℝ) := Nat.le_ceil _
    have h2 : (1 + c₀) / c₀ = 2 * ((1 + c₀) / (2 * c₀)) := by field_simp
    have hmb : (b : ℝ) = 2 * ((Nat.ceil ((1 + c₀) / (2 * c₀)) : ℝ) + 1) := by
      simp only [b, m]; push_cast; ring
    linarith
  set pα : ℝ := 1 - Real.exp (-α)
  have hpα0 : 0 < pα := by
    have : Real.exp (-α) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    linarith
  have hpα1 : pα ≤ 1 := by linarith [Real.exp_pos (-α)]
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  set Kf : ℝ := 1 / ((d : ℝ) - 1) + lamc d * ((d : ℝ) / ((d : ℝ) - 1)) * (1 + 1 / pα) ^ (d + 2)
  have hKf0 : 0 ≤ Kf := by
    have hlam := (lamc_pos hd).le
    positivity
  obtain ⟨θ₀, hθ₀, Hten⟩ := hten b Kf hb_even hb_ge2 hKf0
  refine ⟨θ₀, hθ₀, fun θ hθ0 hθle V _ _ P l u hu K hK => ?_⟩
  set ε : ℝ := SCClkRows.epsJ α K
  have hKR : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hε0 : 0 < ε := by
    show 0 < 1 - Real.exp (-(α / K))
    have : Real.exp (-(α / K)) < 1 := Real.exp_lt_one_iff.mpr (by
      have : 0 < α / K := div_pos hα0 hKR
      linarith)
    linarith
  have hε1 : ε < 1 := by
    show 1 - Real.exp (-(α / K)) < 1
    linarith [Real.exp_pos (-(α / K))]
  have hpK_eq : 1 - (1 - ε) ^ K = pα := by
    have h1ε : 1 - ε = Real.exp (-(α / K)) := by
      show 1 - (1 - Real.exp (-(α / K))) = _
      ring
    rw [h1ε, ← Real.exp_nat_mul]
    have hmul : (K : ℝ) * -(α / (K : ℝ)) = -α := by
      field_simp [hKR.ne']
    rw [hmul]
  set M := hardExp P l u ε
  set J := sepRoots P l
  set Bs := SCClkRows.nbH P l
  have hMv : M.Valid := L.hardExp_valid hd P l hu hε0.le hε1.le
  set R : Finset (List (Finset V)) := M.recs K
  set ν : List (Finset V) → ℝ := M.recordProb
  set π : List (Finset V) → ℝ := M.blockLaw J Bs
  set Rs : V → Finset (List (Finset V)) := fun i => (M.restrictB (Bs i)).recs K
  set πs : V → List (Finset V) → ℝ := fun i => (M.restrictB (Bs i)).recordProb
  set proj : V → List (Finset V) → List (Finset V) := fun i r => SCClock.recRestrict (Bs i) r
  set φ : V → List (Finset V) → ℝ := fun i s => fHat P l u pα i (SCClock.annSet s)
  have hν0 : ∀ r ∈ R, 0 ≤ ν r := fun r _ => SCClock.ClockData.recordProb_nonneg hMv r
  have hπs0 : ∀ i ∈ J, ∀ s ∈ Rs i, 0 ≤ πs i s := fun i _ s _ =>
    SCClock.ClockData.recordProb_nonneg (SCClock.ClockData.restrictB_valid hMv (Bs i)) s
  have hπ0 : ∀ r ∈ R, 0 ≤ π r := fun r _ =>
    Finset.prod_nonneg fun i _ =>
      SCClock.ClockData.recordProb_nonneg (SCClock.ClockData.restrictB_valid hMv (Bs i)) _
  have hπs_sum : ∀ i ∈ J, ∑ s ∈ Rs i, πs i s = 1 := fun i _ =>
    SCClock.ClockData.sum_recordProb (SCClock.ClockData.restrictB_valid hMv (Bs i)) K
  have hπ_sum : ∑ r ∈ R, π r = 1 := c39_fixed_of_nodes_sum_blockLaw P l u ε hMv K
  have habs : ∀ r ∈ R, π r = 0 → ν r = 0 := fun r hr hπr =>
    by_contra fun hνr =>
      SCClock.ClockData.blockLaw_ne_zero hMv J Bs (fun i hi => L.nbH_subset_hardB hi) hr hνr hπr
  have hrenyi0 : 0 ≤ renyiSum M J Bs c₀ K := by
    unfold renyiSum
    refine Finset.sum_nonneg fun r hr => ?_
    split_ifs
    · exact le_rfl
    · exact mul_nonneg (Real.rpow_nonneg (hν0 r hr) _) (Real.rpow_nonneg (hπ0 r hr) _)
  set S : ℝ := hardSum P l θ u
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun D _ => mul_nonneg (pow_nonneg hθ0.le _) (sq_nonneg _)
  rcases eq_or_lt_of_le hS0 with hSzero | hSpos
  · rw [← hSzero]
    exact mul_nonneg (Real.rpow_nonneg hrenyi0 _) (Real.exp_pos _).le
  · set a : Finset V → ℝ := fun D => Real.sqrt θ ^ D.card * hcT P l D u
    set Q : List (Finset V) → ℝ := fun r =>
      ∑ D ∈ J.powerset, a D * Real.sqrt θ ^ D.card * ∏ i ∈ D, φ i (proj i r)
    have ha_sq : ∑ D ∈ J.powerset, a D ^ 2 = S := by
      unfold S hardSum
      refine Finset.sum_congr rfl fun D _ => ?_
      simp only [a, mul_pow]
      rw [← pow_mul, mul_comm D.card 2, pow_mul, Real.sq_sqrt hθ0.le]
    have hνQ : ∑ r ∈ R, ν r * Q r = S := by
      have hswap : ∑ r ∈ R, ν r * Q r =
          ∑ D ∈ J.powerset, a D * Real.sqrt θ ^ D.card *
            ∑ r ∈ R, ν r * ∏ i ∈ D, φ i (proj i r) := by
        simp_rw [Q, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun D _ => ?_
        refine Finset.sum_congr rfl fun r _ => by ring
      rw [hswap]
      unfold S hardSum
      refine Finset.sum_congr rfl fun D hD => ?_
      have hDsub : D ⊆ J := Finset.mem_powerset.mp hD
      have hprod : ∀ r ∈ R, ∏ i ∈ D, φ i (proj i r) =
          ∏ i ∈ D, fHat P l u (1 - (1 - ε) ^ K) i (SCClock.annSet r) := fun r _ =>
        Finset.prod_congr rfl fun i _ => by
          rw [hpK_eq]
          exact c39_fixed_of_nodes_fHat_recRestrict P l u pα i r
      have hexp : ∑ r ∈ R, ν r * ∏ i ∈ D, φ i (proj i r) = hcT P l D u := by
        rw [Finset.sum_congr rfl fun r hr => by rw [hprod r hr]]
        rw [hub V P l u hu ε hε0 hε1 K hK D hDsub]
        exact (h36 V P l u hu D hDsub).symm
      rw [hexp]
      calc a D * Real.sqrt θ ^ D.card * hcT P l D u
          = (Real.sqrt θ ^ 2) ^ D.card * hcT P l D u ^ 2 := by
            simp only [a]; rw [← pow_mul, mul_comm 2 D.card, pow_mul]; ring
        _ = θ ^ D.card * hcT P l D u ^ 2 := by rw [Real.sq_sqrt hθ0.le]
    have hHol := hhol R ν π Q c₀ b hc₀ hb_le hb_even hν0 hπ0 hπ_sum habs
    rw [hνQ] at hHol
    have hfac : ∀ g : V → List (Finset V) → ℝ,
        ∑ r ∈ R, π r * ∏ i ∈ J, g i (proj i r) = ∏ i ∈ J, ∑ s ∈ Rs i, πs i s * g i s :=
      fun g => SCClock.ClockData.sum_blockLaw_mul_prod hMv J Bs (L.pairwiseDisjoint_nbH P l) rfl K g
    have hφ_bd : ∀ i ∈ J, ∀ s ∈ Rs i, |φ i s| ≤ Kf := fun i hi s _ =>
      hfb V P l u hu pα hpα0 hpα1 i (sepRoots_subset P l hi) (SCClock.annSet s)
    have hTen := Hten θ hθ0 hθle R π J Rs πs proj φ hπ0 hπs0 hπs_sum hfac hφ_bd a
    rw [ha_sq] at hTen
    have hQb_nonneg : 0 ≤ ∑ r ∈ R, π r * Q r ^ b :=
      Finset.sum_nonneg fun r hr => mul_nonneg (hπ0 r hr) (hb_even.pow_nonneg (Q r))
    set E : ℝ := Real.exp (2 * θ * ∑ i ∈ J, (∑ s ∈ Rs i, πs i s * φ i s) ^ 2) * S
    have hE0 : 0 ≤ E := mul_nonneg (Real.exp_pos _).le hS0
    have hTen_rpow : (∑ r ∈ R, π r * Q r ^ b) ^ (2 / (b : ℝ)) ≤ E := by
      have h1 := Real.rpow_le_rpow hQb_nonneg hTen (by positivity : (0 : ℝ) ≤ 2 / (b : ℝ))
      refine h1.trans_eq ?_
      rw [hb_half, ← Real.rpow_natCast E m, ← Real.rpow_mul hE0]
      have hexp1 : (m : ℝ) * (2 / (b : ℝ)) = 1 := by
        rw [hb_cast]
        field_simp [hm_pos.ne']
      rw [hexp1, Real.rpow_one]
    have hmean_sum : ∑ i ∈ J, (∑ s ∈ Rs i, πs i s * φ i s) ^ 2 ≤ hcZsq P l u := by
      have hterm : ∀ i ∈ J, ∑ s ∈ Rs i, πs i s * φ i s = maZ (SCForest.exX P l) (labCoef P l) u i := by
        intro i hi
        have hm := c39_fixed_of_nodes_block_mean hmean P l u hu hε0 hε1 hMv hK hi
        simpa only [Rs, πs, φ, hpK_eq] using hm
      rw [Finset.sum_congr rfl fun i hi => by rw [hterm i hi]]
      exact Finset.sum_le_sum_of_subset_of_nonneg (sepRoots_subset P l) (fun _ _ _ => sq_nonneg _)
    have hE_le : E ≤ Real.exp (2 * θ * hcZsq P l u) * S := by
      refine mul_le_mul_of_nonneg_right ?_ hS0
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hmean_sum (by linarith))
    have hSsq : S * S ≤
        (renyiSum M J Bs c₀ K ^ (2 / (1 + c₀)) * Real.exp (2 * θ * hcZsq P l u)) * S := by
      calc S * S = S ^ 2 := (sq S).symm
        _ ≤ renyiSum M J Bs c₀ K ^ (2 / (1 + c₀)) *
              (∑ r ∈ R, π r * Q r ^ b) ^ (2 / (b : ℝ)) := hHol
        _ ≤ renyiSum M J Bs c₀ K ^ (2 / (1 + c₀)) * (Real.exp (2 * θ * hcZsq P l u) * S) :=
            mul_le_mul_of_nonneg_left (hTen_rpow.trans hE_le) (Real.rpow_nonneg hrenyi0 _)
        _ = (renyiSum M J Bs c₀ K ^ (2 / (1 + c₀)) * Real.exp (2 * θ * hcZsq P l u)) * S := by ring
    exact le_of_mul_le_mul_right hSsq hSpos

end N

/-- **c39_fixed_of_nodes_proof** (frozen `C39FixedStmt` in the skeleton namespace; `proof/clocks.md:539`). -/
theorem c39_fixed_of_nodes_proof {d : ℕ} (hd : 2 ≤ d) (h36 : C36Stmt d) (hub : UnbiasedStmt d)
    (hmean : MeanPiStmt d) (hfb : FHatBoundStmt d) (hten : TensorStmt)
    (hhol : HolderRenyiStmt) : C39FixedStmt d :=
  N.c39_fixed_of_nodes hd h36 hub hmean hfb hten hhol

end SCClkHard
end CritFPTAS
