import CritFPTAS.SCWordsCat
import CritFPTAS.SCWordsN_w4_pb_in
import CritFPTAS.SCWordsN_w4_pb_far
import CritFPTAS.SCWordsN_w4_pb_adj
import CritFPTAS.SCWordsN_w4_blk_cover

/-!
# SC-WORDS node proof: W4-LIP (`w4_lip`)

Frozen statement: `CritFPTAS/SCWordsNodes.lean:308`; source: `proof/words.md:43`.
Reused: `CritFPTAS.SCAn.Poisson.{poisson_inv, poissonOp_apply, hc_conn, hcWt_pos, mem_indepSets_iff}`,
`CritFPTAS.SC.Words.Cat.{catLam_pos, mem_blk_self, blkIdx, blkSites, blkAgree, catPB, w4Solve,
LipLe, MeanZero}`, `CritFPTAS.SC.Words.{w4_pb_in_proof, w4_pb_far_proof, w4_pb_adj_proof,
w4_blk_cover_proof}`.
-/

namespace CritFPTAS.SC.Words

open Finset

/-- `w4Solve` inverts the block Poisson operator on mean-zero functions (`proof/words.md:43`). -/
private theorem w4_inv_aux {d : ℕ} (hd : 2 ≤ d) {L : ℕ} (hL : 1 ≤ L) (m : ℕ)
    (D : Finset (ℕ × ℕ)) (W : Cat.CatΩ d m D → ℝ) (hW : Cat.MeanZero d m D W) :
    SCAn.Poisson.poissonOp (Cat.catWt d m D) (Cat.blkAgree d m D L) (Cat.blkIdx m L)
      (Cat.w4Solve d m D L W) = W := by
  have hμ : ∀ I, 0 < Cat.catWt d m D I := fun I =>
    SCAn.Poisson.hcWt_pos (Cat.catGraph d m) (fun v _ => Cat.catLam_pos hd v) I
  have hs : ∀ a ∈ Cat.blkIdx m L, Equivalence (Cat.blkAgree d m D L a) := fun a _ =>
    ⟨fun _ => rfl, fun h => h.symm, fun h1 h2 => h1.trans h2⟩
  have hconn : ∀ x y : Cat.CatΩ d m D, Relation.ReflTransGen
      (fun x y => ∃ a ∈ Cat.blkIdx m L, Cat.blkAgree d m D L a x y) x y := by
    intro x y
    refine Relation.ReflTransGen.mono (fun I J hIJ' => ?_) _ _
      (SCAn.Poisson.hc_conn (Cat.catGraph d m) (Cat.catFree d m D) x y)
    obtain ⟨v, hv, hIJ⟩ := hIJ'
    have hvS : v ∈ Cat.catSites d m := (mem_sdiff.mp hv).1
    obtain ⟨ha, hvB⟩ := Cat.mem_blk_self hL hvS
    refine ⟨v.1, ha, ?_⟩
    unfold Cat.blkAgree
    unfold SCAn.Poisson.hcAgree at hIJ
    ext z
    simp only [mem_sdiff]
    constructor
    · rintro ⟨hz, hzB⟩
      have hzv : z ≠ v := fun h => hzB (h ▸ hvB)
      have h1 : z ∈ I.1.erase v := mem_erase.mpr ⟨hzv, hz⟩
      rw [hIJ] at h1
      exact ⟨(mem_erase.mp h1).2, hzB⟩
    · rintro ⟨hz, hzB⟩
      have hzv : z ≠ v := fun h => hzB (h ▸ hvB)
      have h1 : z ∈ J.1.erase v := mem_erase.mpr ⟨hzv, hz⟩
      rw [← hIJ] at h1
      exact ⟨(mem_erase.mp h1).2, hzB⟩
  exact (SCAn.Poisson.poisson_inv (𝕜 := ℝ) hμ hs hconn W hW).1

/-- Uniform average of the block updates `Q = N⁻¹ Σ_B P_B` (`proof/words.md:43`). -/
private noncomputable def blkAvg (d m : ℕ) (D : Finset (ℕ × ℕ)) (L : ℕ) :
    (Cat.CatΩ d m D → ℝ) →ₗ[ℝ] (Cat.CatΩ d m D → ℝ) :=
  (((Cat.blkIdx m L).card : ℝ)⁻¹) • ∑ a ∈ Cat.blkIdx m L, Cat.catPB d m D L a

private theorem blkAvg_apply (d m : ℕ) (D : Finset (ℕ × ℕ)) (L : ℕ)
    (f : Cat.CatΩ d m D → ℝ) (I : Cat.CatΩ d m D) :
    blkAvg d m D L f I =
      ((Cat.blkIdx m L).card : ℝ)⁻¹ * ∑ a ∈ Cat.blkIdx m L, Cat.catPB d m D L a f I := by
  simp [blkAvg, LinearMap.smul_apply, LinearMap.sum_apply, smul_eq_mul]

/-- The Poisson equation `T h = W` rewritten as `h = N⁻¹ W + Q h`. -/
private theorem w4Solve_eq_add_blkAvg {d m L : ℕ} (hd : 2 ≤ d) (hL : 1 ≤ L) (hm : 0 < m)
    (D : Finset (ℕ × ℕ)) (W : Cat.CatΩ d m D → ℝ) (hW : Cat.MeanZero d m D W) :
    Cat.w4Solve d m D L W =
      (((Cat.blkIdx m L).card : ℝ)⁻¹) • W + blkAvg d m D L (Cat.w4Solve d m D L W) := by
  set h := Cat.w4Solve d m D L W
  set N := (Cat.blkIdx m L).card
  have hN_eq : N = m + L - 1 := by simp [N, Cat.blkIdx]
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hinv := w4_inv_aux hd hL m D W hW
  funext I
  have hI := congrFun hinv I
  rw [SCAn.Poisson.poissonOp_apply] at hI
  change ∑ a ∈ Cat.blkIdx m L, (h I - Cat.catPB d m D L a h I) = W I at hI
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul] at hI
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, blkAvg_apply]
  have hNne : (N : ℝ) ≠ 0 := hN_pos.ne'
  change h I = (N : ℝ)⁻¹ * W I + (N : ℝ)⁻¹ * ∑ a ∈ Cat.blkIdx m L, Cat.catPB d m D L a h I
  field_simp [hNne]
  linarith

/-- Finite telescoping expansion of `h = w + Q h`. -/
private theorem iterate_telescope {V : Type*} [AddCommGroup V] [Module ℝ V]
    (Q : V →ₗ[ℝ] V) (h w : V) (heq : h = w + Q h) :
    ∀ k : ℕ, h = (∑ n ∈ range k, (Q ^ n) w) + (Q ^ k) h := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, pow_succ]
    change h = (∑ n ∈ range k, (Q ^ n) w) + (Q ^ k) w + (Q ^ k) (Q h)
    rw [add_assoc, ← map_add, ← heq]
    exact ih

/-- Every function on `CatΩ` has one-flip bound `2 ‖f‖`. -/
private theorem lipLe_two_norm {d m : ℕ} {D : Finset (ℕ × ℕ)} (f : Cat.CatΩ d m D → ℝ) :
    Cat.LipLe f (2 * ‖f‖) := by
  intro I J _
  have hI : |f I| ≤ ‖f‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm f I
  have hJ : |f J| ≤ ‖f‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm f J
  calc |f I - f J| ≤ |f I| + |f J| := abs_sub _ _
    _ ≤ ‖f‖ + ‖f‖ := add_le_add hI hJ
    _ = 2 * ‖f‖ := by ring

/-- One-step Lipschitz contraction of the averaged block update `Q` (`proof/words.md:43`). -/
private theorem lipLe_blkAvg {d m L : ℕ} {D : Finset (ℕ × ℕ)} (hd : 2 ≤ d) (hL : 1 ≤ L)
    (hm : 0 < m) {Cd : ℝ} (hCd : 0 ≤ Cd)
    (hadj : ∀ (f : Cat.CatΩ d m D → ℝ) (K : ℝ), Cat.LipLe f K →
      ∀ (a : ℕ) (I J : Cat.CatΩ d m D) (z : ℕ × ℕ), I.1 \ J.1 ∪ J.1 \ I.1 = {z} →
        z ∉ Cat.blkSites d m L a →
          |Cat.catPB d m D L a f I - Cat.catPB d m D L a f J| ≤ (1 + Cd) * K)
    {f : Cat.CatΩ d m D → ℝ} {K : ℝ} (hf : Cat.LipLe f K) :
    Cat.LipLe (blkAvg d m D L f)
      ((1 - ((L : ℝ) - 2 * Cd) / ((Cat.blkIdx m L).card : ℝ)) * K) := by
  set A := Cat.blkIdx m L
  set N := A.card
  have hN_eq : N = m + L - 1 := by simp [N, A, Cat.blkIdx]
  have hLN : L ≤ N := by omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hNne : (N : ℝ) ≠ 0 := hN_pos.ne'
  set r : ℝ := 1 - ((L : ℝ) - 2 * Cd) / (N : ℝ)
  have hr0 : 0 ≤ r := by
    have hLNr : (L : ℝ) ≤ (N : ℝ) := by exact_mod_cast hLN
    have : r = ((N : ℝ) - (L : ℝ) + 2 * Cd) / (N : ℝ) := by
      simp only [r]; field_simp [hNne]; ring
    rw [this]
    exact div_nonneg (by linarith) hN_pos.le
  intro I J hcard
  have hK0 : 0 ≤ K := by
    have h0 := hf I I (by simp)
    simpa using h0
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcard with h0 | h1
  · have hempty : I.1 \ J.1 ∪ J.1 \ I.1 = ∅ := card_eq_zero.mp h0
    have hIJ : I = J := Subtype.ext <| by
      ext x
      have hx : x ∉ I.1 \ J.1 ∪ J.1 \ I.1 := by rw [hempty]; simp
      simp only [mem_union, mem_sdiff, not_or, not_and, not_not] at hx
      exact ⟨hx.1, hx.2⟩
    subst hIJ
    simp [mul_nonneg hr0 hK0]
  · obtain ⟨z, hz_eq⟩ := card_eq_one.mp h1
    have hz_mem : z ∈ I.1 \ J.1 ∪ J.1 \ I.1 := hz_eq ▸ mem_singleton_self z
    have hz_site : z ∈ Cat.catSites d m := by
      rcases mem_union.mp hz_mem with h | h
      · exact (mem_sdiff.mp (((SCAn.Poisson.mem_indepSets_iff _).1 I.2).1 (mem_sdiff.mp h).1)).1
      · exact (mem_sdiff.mp (((SCAn.Poisson.mem_indepSets_iff _).1 J.2).1 (mem_sdiff.mp h).1)).1
    obtain ⟨hcov_in, hcov_adj⟩ := w4_blk_cover_proof (d := d) (m := m) hL hz_site
    have hterm : ∀ a ∈ A,
        |Cat.catPB d m D L a f I - Cat.catPB d m D L a f J| ≤
          (if z ∈ Cat.blkSites d m L a then (0 : ℝ) else K) +
          (if z ∉ Cat.blkSites d m L a ∧
              ∃ b ∈ Cat.blkSites d m L a, (Cat.catGraph d m).Adj z b
            then Cd * K else 0) := by
      intro a _
      by_cases hzin : z ∈ Cat.blkSites d m L a
      · rw [if_pos hzin, if_neg (fun h => h.1 hzin), add_zero]
        rw [w4_pb_in_proof L a f I J z hz_eq hzin, sub_self, abs_zero]
      · rw [if_neg hzin]
        by_cases hadj_ex : ∃ b ∈ Cat.blkSites d m L a, (Cat.catGraph d m).Adj z b
        · rw [if_pos ⟨hzin, hadj_ex⟩]
          have := hadj f K hf a I J z hz_eq hzin
          linarith
        · rw [if_neg (fun h => hadj_ex h.2), add_zero]
          exact w4_pb_far_proof hd L a f hf I J z hz_eq hzin
            (fun b hb h => hadj_ex ⟨b, hb, h⟩)
    have hsum1 : ∑ a ∈ A, (if z ∈ Cat.blkSites d m L a then (0 : ℝ) else K) =
        ((N : ℝ) - (L : ℝ)) * K := by
      have hconv : ∑ a ∈ A, (if z ∈ Cat.blkSites d m L a then (0 : ℝ) else K) =
          ∑ a ∈ A, (K - if z ∈ Cat.blkSites d m L a then K else 0) :=
        sum_congr rfl fun a _ => by by_cases h : z ∈ Cat.blkSites d m L a <;> simp [h]
      rw [hconv, sum_sub_distrib, sum_const, nsmul_eq_mul, ← sum_filter, sum_const, nsmul_eq_mul,
        hcov_in]
      ring
    have hsum2 : ∑ a ∈ A, (if z ∉ Cat.blkSites d m L a ∧
          ∃ b ∈ Cat.blkSites d m L a, (Cat.catGraph d m).Adj z b
          then Cd * K else 0) ≤ 2 * (Cd * K) := by
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      have h2 : ((A.filter (fun a => z ∉ Cat.blkSites d m L a ∧
          ∃ b ∈ Cat.blkSites d m L a, (Cat.catGraph d m).Adj z b)).card : ℝ) ≤ 2 := by
        exact_mod_cast hcov_adj
      exact mul_le_mul_of_nonneg_right h2 (mul_nonneg hCd hK0)
    have hdiff : blkAvg d m D L f I - blkAvg d m D L f J =
        (N : ℝ)⁻¹ * ∑ a ∈ A, (Cat.catPB d m D L a f I - Cat.catPB d m D L a f J) := by
      rw [blkAvg_apply, blkAvg_apply, ← mul_sub, ← sum_sub_distrib]
    rw [hdiff, abs_mul, abs_of_nonneg (inv_nonneg.mpr hN_pos.le)]
    calc (N : ℝ)⁻¹ * |∑ a ∈ A, (Cat.catPB d m D L a f I - Cat.catPB d m D L a f J)|
        ≤ (N : ℝ)⁻¹ * ∑ a ∈ A, |Cat.catPB d m D L a f I - Cat.catPB d m D L a f J| :=
          mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hN_pos.le)
      _ ≤ (N : ℝ)⁻¹ * ∑ a ∈ A,
            ((if z ∈ Cat.blkSites d m L a then (0 : ℝ) else K) +
              (if z ∉ Cat.blkSites d m L a ∧
                  ∃ b ∈ Cat.blkSites d m L a, (Cat.catGraph d m).Adj z b
                then Cd * K else 0)) :=
          mul_le_mul_of_nonneg_left (sum_le_sum hterm) (inv_nonneg.mpr hN_pos.le)
      _ = (N : ℝ)⁻¹ * (((N : ℝ) - (L : ℝ)) * K +
            ∑ a ∈ A, (if z ∉ Cat.blkSites d m L a ∧
                ∃ b ∈ Cat.blkSites d m L a, (Cat.catGraph d m).Adj z b
              then Cd * K else 0)) := by
          rw [sum_add_distrib, hsum1]
      _ ≤ (N : ℝ)⁻¹ * (((N : ℝ) - (L : ℝ)) * K + 2 * (Cd * K)) := by
          exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hsum2) (inv_nonneg.mpr hN_pos.le)
      _ = r * K := by
          simp only [r]; field_simp [hNne]; ring

/-- Iterated Lipschitz contraction for `Q ^ n`. -/
private theorem lipLe_pow {d m : ℕ} {D : Finset (ℕ × ℕ)}
    (Q : (Cat.CatΩ d m D → ℝ) →ₗ[ℝ] (Cat.CatΩ d m D → ℝ)) {r : ℝ}
    (hstep : ∀ g K, Cat.LipLe g K → Cat.LipLe (Q g) (r * K))
    {f : Cat.CatΩ d m D → ℝ} {K : ℝ} (hf : Cat.LipLe f K) :
    ∀ n : ℕ, Cat.LipLe ((Q ^ n) f) (r ^ n * K) := by
  intro n
  induction n with
  | zero => simpa using hf
  | succ n ih =>
    rw [pow_succ', pow_succ', mul_assoc]
    exact hstep _ _ ih

/-- Partial geometric sum bound `Σ_{n < k} r^n ≤ 1 / (1 - r)` for `0 ≤ r < 1`. -/
private theorem geom_sum_le_one_div {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (k : ℕ) :
    ∑ n ∈ range k, r ^ n ≤ 1 / (1 - r) := by
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  have hid : (∑ n ∈ range k, r ^ n) * (1 - r) = 1 - r ^ k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ, add_mul, ih, pow_succ]
      ring
  rw [le_div_iff₀ h1r, hid]
  linarith [pow_nonneg hr0 k]

/-- **W4-LIP** (`CritFPTAS/SCWordsNodes.lean:308`, `proof/words.md:43`). -/
theorem w4_lip_proof {d : ℕ} (hd : 2 ≤ d) :
    ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L → ∀ (m : ℕ) (D : Finset (ℕ × ℕ))
      (W : Cat.CatΩ d m D → ℝ), Cat.MeanZero d m D W → Cat.LipLe (Cat.w4Solve d m D L W) (2 * ‖W‖) := by
  obtain ⟨Cd, hCd, hadj⟩ := w4_pb_adj_proof hd
  refine ⟨Nat.ceil (2 * Cd) + 1, Nat.le_add_left 1 _, ?_⟩
  intro L hL m D W hW
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · intro I J _
    have hempty : Cat.catSites d 0 = ∅ := by simp [Cat.catSites]
    have hI : I.1 = ∅ := subset_empty.mp <| by
      have h := ((SCAn.Poisson.mem_indepSets_iff _).1 I.2).1
      simpa [Cat.catFree, hempty] using h
    have hJ : J.1 = ∅ := subset_empty.mp <| by
      have h := ((SCAn.Poisson.mem_indepSets_iff _).1 J.2).1
      simpa [Cat.catFree, hempty] using h
    have hIJ : I = J := Subtype.ext (hI.trans hJ.symm)
    subst hIJ
    simp [mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (norm_nonneg W)]
  · have hL1 : 1 ≤ L := by omega
    have hκ : 1 ≤ (L : ℝ) - 2 * Cd := by
      have hceil : 2 * Cd ≤ (Nat.ceil (2 * Cd) : ℝ) := Nat.le_ceil (2 * Cd)
      have hLr : (Nat.ceil (2 * Cd) + 1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
      linarith
    set Q := blkAvg d m D L
    set N := (Cat.blkIdx m L).card
    have hN_eq : N = m + L - 1 := by simp [N, Cat.blkIdx]
    have hLN : L ≤ N := by omega
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hNne : (N : ℝ) ≠ 0 := hN_pos.ne'
    set r : ℝ := 1 - ((L : ℝ) - 2 * Cd) / (N : ℝ)
    have hr0 : 0 ≤ r := by
      have hLNr : (L : ℝ) ≤ (N : ℝ) := by exact_mod_cast hLN
      have : r = ((N : ℝ) - (L : ℝ) + 2 * Cd) / (N : ℝ) := by
        simp only [r]; field_simp [hNne]; ring
      rw [this]
      exact div_nonneg (by linarith) hN_pos.le
    have hr1 : r < 1 := by
      have hpos : 0 < ((L : ℝ) - 2 * Cd) / (N : ℝ) := div_pos (by linarith) hN_pos
      simp only [r]; linarith
    set h := Cat.w4Solve d m D L W
    have heq : h = ((N : ℝ)⁻¹) • W + Q h := w4Solve_eq_add_blkAvg hd hL1 hm D W hW
    have hstep : ∀ g K, Cat.LipLe g K → Cat.LipLe (Q g) (r * K) := fun g K hg =>
      lipLe_blkAvg hd hL1 hm hCd
        (fun f' K' hf' a I J z hIJ hz => hadj m D L a f' K' hf' I J z hIJ hz) hg
    have hWn : ∀ n : ℕ, Cat.LipLe ((Q ^ n) W) (r ^ n * (2 * ‖W‖)) :=
      lipLe_pow Q hstep (lipLe_two_norm W)
    have hhn : ∀ n : ℕ, Cat.LipLe ((Q ^ n) h) (r ^ n * (2 * ‖h‖)) :=
      lipLe_pow Q hstep (lipLe_two_norm h)
    intro I J hcard
    have hbound : ∀ k : ℕ, |h I - h J| ≤ 2 * ‖W‖ + r ^ k * (2 * ‖h‖) := by
      intro k
      have htel := iterate_telescope Q h (((N : ℝ)⁻¹) • W) heq k
      have hI := congrFun htel I
      have hJ := congrFun htel J
      simp only [Pi.add_apply, Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul] at hI hJ
      have hdiff : h I - h J =
          (N : ℝ)⁻¹ * (∑ n ∈ range k, ((Q ^ n) W I - (Q ^ n) W J)) +
            ((Q ^ k) h I - (Q ^ k) h J) := by
        rw [hI, hJ, sum_sub_distrib, ← mul_sum, ← mul_sum]
        ring
      have hgeom : (N : ℝ)⁻¹ * (∑ n ∈ range k, r ^ n * (2 * ‖W‖)) ≤ 2 * ‖W‖ := by
        rw [← sum_mul]
        have hsum_le := geom_sum_le_one_div hr0 hr1 k
        have hW0 : 0 ≤ 2 * ‖W‖ := mul_nonneg (by norm_num) (norm_nonneg W)
        have h1r : 1 - r = ((L : ℝ) - 2 * Cd) / (N : ℝ) := by simp only [r]; ring
        calc (N : ℝ)⁻¹ * ((∑ n ∈ range k, r ^ n) * (2 * ‖W‖))
            ≤ (N : ℝ)⁻¹ * ((1 / (1 - r)) * (2 * ‖W‖)) := by
              exact mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right hsum_le hW0) (inv_nonneg.mpr hN_pos.le)
          _ = (2 * ‖W‖) / ((L : ℝ) - 2 * Cd) := by
              rw [h1r]; field_simp [hNne, (by linarith : (L : ℝ) - 2 * Cd ≠ 0)]
          _ ≤ 2 * ‖W‖ := div_le_self hW0 hκ
      calc |h I - h J|
          = |(N : ℝ)⁻¹ * (∑ n ∈ range k, ((Q ^ n) W I - (Q ^ n) W J)) +
              ((Q ^ k) h I - (Q ^ k) h J)| := by rw [hdiff]
        _ ≤ |(N : ℝ)⁻¹ * (∑ n ∈ range k, ((Q ^ n) W I - (Q ^ n) W J))| +
              |(Q ^ k) h I - (Q ^ k) h J| := abs_add_le _ _
        _ ≤ (N : ℝ)⁻¹ * (∑ n ∈ range k, |(Q ^ n) W I - (Q ^ n) W J|) +
              r ^ k * (2 * ‖h‖) := by
            rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hN_pos.le)]
            exact add_le_add
              (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hN_pos.le))
              (hhn k I J hcard)
        _ ≤ (N : ℝ)⁻¹ * (∑ n ∈ range k, r ^ n * (2 * ‖W‖)) + r ^ k * (2 * ‖h‖) := by
            refine add_le_add ?_ le_rfl
            exact mul_le_mul_of_nonneg_left
              (sum_le_sum fun n _ => hWn n I J hcard) (inv_nonneg.mpr hN_pos.le)
        _ ≤ 2 * ‖W‖ + r ^ k * (2 * ‖h‖) := add_le_add hgeom le_rfl
    by_contra hlt
    replace hlt : 2 * ‖W‖ < |h I - h J| := lt_of_not_ge hlt
    set δ : ℝ := |h I - h J| - 2 * ‖W‖
    have hδ : 0 < δ := sub_pos.mpr hlt
    have hden : 0 < 2 * ‖h‖ + 1 := by linarith [norm_nonneg h]
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (div_pos hδ hden) hr1
    have h1 : r ^ k * (2 * ‖h‖ + 1) < δ := (lt_div_iff₀ hden).mp hk
    have h2 : r ^ k * (2 * ‖h‖) ≤ r ^ k * (2 * ‖h‖ + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg hr0 k)
    linarith [hbound k]

end CritFPTAS.SC.Words
